"""Build the articles and the self-contained LaTeX source archive."""
import argparse
from hashlib import sha256
from io import BytesIO
import os
from pathlib import Path
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory
from zipfile import ZipFile, ZipInfo

from pypdf import PdfReader

SOURCE = Path(__file__).resolve().parent
ROOT = SOURCE.parent
OUTPUT = ROOT / "output/pdf"
ARCHIVE = ROOT / "output/latex/tlca12-sources.zip"
LOCAL = "https://github.com/mhenglein/TLCA-12-typability-hierarchy/blob/"
PENG = "https://github.com/Galuisss/fomega-typability-lean/"
EXTERNAL = (PENG, "https://hexagonmath.org/pdf/2612.01358v1",
            "https://www.uni-ulm.de/fileadmin/website_uni_ulm/",
            "https://tlca.di.unito.it/opltlca/opltlcasu19.html")
ENGINE = "Tectonic 0.17.0"
BAD_LOG = re.compile(
    r"Overfull \\[vh]box|Missing character:|^!|(?:LaTeX|Package \S+|Font) Warning:|"
    r"^Warning--|^I couldn't|^Repeated entry|^Underfull \\hbox \(badness 10000\)", re.M)


def package(sources):
    """Stable entries, timestamps and permissions, independent of the host."""
    conventional = [SOURCE / name for name in ("tlca12.sty", "references.bib", "BUILD.txt")]
    stream = BytesIO()
    with ZipFile(stream, "w") as archive:
        for path in sorted(sources + conventional):
            entry = ZipInfo(path.name)
            entry.create_system = 3
            entry.external_attr = 0o100644 << 16
            archive.writestr(entry, path.read_bytes())
    return stream.getvalue()


def check_link(url):
    if url.startswith(EXTERNAL) or url in {
        "https://link.springer.com/article/10.1007/BF02253318",
        "https://doi.org/10.1016/j.jcss.2016.10.004",
        "https://www.ci2ma.udec.cl/pdf/pre-publicaciones2/2014/pp14-10.pdf",
        "https://doi.org/10.4230/LIPIcs.ICALP.2016.127",
        "https://doi.org/10.1017/S144678870900010X",
        "https://arxiv.org/abs/2502.11630",
        "https://doi.org/10.46298/fi.16091",
        "https://doi.org/10.1109/LICS52264.2021.9470520",
        "https://doi.org/10.1016/j.jsc.2003.03.002",
        "https://doi.org/10.4230/LIPIcs.RTA.2013.271",
    }:
        return
    if not url.startswith(LOCAL):
        raise ValueError(f"Unexpected reference {url}")
    rev, _, suffix = url.removeprefix(LOCAL).partition("/")
    path, _, anchor = suffix.partition("#")
    target = ROOT / path
    if not re.fullmatch("[0-9a-f]{40}", rev) or not target.is_file():
        raise ValueError(f"Missing target or revision in {url}")
    if anchor:
        number = int(anchor.removeprefix("L"))
        lines = target.read_text().splitlines()
        if not 1 <= number <= len(lines) or not re.match(r"(theorem|def|abbrev) ", lines[number-1]):
            raise ValueError(f"Check moved declaration in {url}")


def verify(source, pdf):
    tex = source.read_text()
    for token in (r"\documentclass[11pt,a4paper]{article}", r"\maketitle",
                  r"\begin{abstract}", r"\section{", r"\verification{",
                  r"\bibliography{references}"):
        if token not in tex:
            raise ValueError(f"Missing {token} in {source.name}")
    reader = PdfReader(pdf, strict=True)
    if not reader.pages:
        raise ValueError(f"Empty document {source.name}")
    actual = set()
    for i, page in enumerate(reader.pages, 1):
        box = page.mediabox
        if abs(float(box.width) - 595.28) > 1 or abs(float(box.height) - 841.89) > 1:
            raise ValueError(f"Expected A4 in {source.name} p. {i}")
        text = page.extract_text().strip()
        if "\ufffd" in text or "??" in text or len(text) < 10:
            raise ValueError(f"Check text in {source.name} p. {i}")
        for ref in page.get("/Annots", []):
            action = ref.get_object().get("/A")
            if action and "/URI" in action:
                actual.add(action["/URI"])
    # A long link can wrap across lines. Internal links have no URI.
    authored = tex + "\n" + source.with_suffix(".bbl").read_text()
    expected = {u.replace(r"\#", "#") for u in re.findall(r"\\href\{([^}]+)\}", authored)}
    if expected != actual or not any(u.startswith(LOCAL) for u in actual):
        raise ValueError(f"Check links in {source.name}: {expected ^ actual}")
    for url in actual:
        check_link(url)
    return len(reader.pages), len(actual)


def build(payload, cached):
    env = dict(os.environ, SOURCE_DATE_EPOCH="1797120000")
    cmd = ["tectonic", "--untrusted", "-Z", "deterministic-mode",
           "--keep-logs", "--keep-intermediates"]
    if cached:
        cmd.append("--only-cached")
    results = {}
    with TemporaryDirectory() as folder:
        work = Path(folder)
        # The inputs to the compiler are exactly the distributed source files.
        with ZipFile(BytesIO(payload)) as archive:
            archive.extractall(work)
        for source in sorted(work.glob("*.tex")):
            subprocess.run(cmd + [source.name], cwd=work, env=env, check=True, timeout=300)
            for ext in (".log", ".blg"):
                log = source.with_suffix(ext).read_text(errors="replace")
                issue = BAD_LOG.search(log)
                if issue:
                    raise ValueError(f"{source.name}: {log[issue.start():issue.start()+250]}")
            pdf = source.with_suffix(".pdf")
            pages, links = verify(source, pdf)
            data = pdf.read_bytes()
            results[OUTPUT / pdf.name] = data
            print(f"PASS {pdf.name} {pages} pages, {links} URLs, SHA-256 {sha256(data).hexdigest()}",
                  flush=True)
    return results


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--check", action="store_true", help="Compare all PDF and ZIP bytes without writing")
    cli.add_argument("--only-cached", action="store_true", help="Use cached Tectonic resources only")
    args = cli.parse_args()
    if subprocess.check_output(["tectonic", "--version"], text=True, timeout=15).strip() != ENGINE:
        raise SystemExit("Use " + ENGINE)
    sources = sorted(SOURCE.glob("*.tex"))
    if not sources or {p.stem for p in OUTPUT.glob("*.pdf")} - {p.stem for p in sources}:
        raise SystemExit("Each published paper needs a matching LaTeX source")
    package_bytes = package(sources)
    files = build(package_bytes, args.only_cached)
    files[ARCHIVE] = package_bytes
    for path, data in files.items():
        if args.check:
            if not path.is_file() or path.read_bytes() != data:
                raise SystemExit(f"{path.name} differs. Rebuild with python3 paper/build.py")
        else:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(data)
    print(f"PASS {ARCHIVE.name} SHA-256 {sha256(package_bytes).hexdigest()}")


if __name__ == "__main__":
    main()
