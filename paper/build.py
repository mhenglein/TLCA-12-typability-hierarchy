"""Typeset all editable LaTeX papers, then check their pages and proof links."""
import argparse
from hashlib import sha256
from io import BytesIO
import os
from pathlib import Path
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory
from zipfile import ZipFile

from pypdf import PdfReader

SOURCE = Path(__file__).resolve().parent
ROOT = SOURCE.parent
OUTPUT = ROOT / "output/pdf"
LOCAL = "https://github.com/mhenglein/TLCA-12-typability-hierarchy/blob/"
PENG = "https://github.com/Galuisss/fomega-typability-lean/blob/2225cccf2680b0c17fd527a4fefc0938a7318b00/"
PAPER = "https://hexagonmath.org/pdf/2612.01358v1"
MESSNER = "https://www.uni-ulm.de/fileadmin/website_uni_ulm/iui/Ulmer_Informatik_Berichte/1997/UIB_1997-01.pdf"
TLCA = "https://tlca.di.unito.it/opltlca/opltlcasu19.html"
FONT_URL = "https://github.com/dejavu-fonts/dejavu-fonts/releases/download/version_2_37/dejavu-fonts-ttf-2.37.zip"
FONT_HASH = "7576310b219e04159d35ff61dd4a4ec4cdba4f35c00e002a136f00e96a908b0a"
ENGINE = "Tectonic 0.17.0"


def fonts(archive, dest):
    data = archive.read_bytes() if archive else subprocess.check_output(
        ["curl", "--proto", "=https", "-fsSL", "--retry", "3", "--max-time", "90", FONT_URL],
        timeout=180)
    if sha256(data).hexdigest() != FONT_HASH:
        raise ValueError("Unexpected font archive")
    dest.mkdir()
    with ZipFile(BytesIO(data)) as z:
        for family, slant in [("Sans", "Oblique"), ("Serif", "Italic")]:
            for suffix in ["", "-Bold", "-" + slant, "-Bold" + slant]:
                name = f"DejaVu{family}{suffix}.ttf"
                (dest / name).write_bytes(z.read("dejavu-fonts-ttf-2.37/ttf/" + name))


def check_link(url):
    if not url.startswith(LOCAL):
        if not url.startswith((PENG, PAPER, TLCA, MESSNER)):
            raise ValueError(f"Unexpected reference {url}")
        return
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
    text = source.read_text()
    pages = text.split(r"\paperpage{")[1:]
    reader = PdfReader(pdf, strict=True)
    count = int(re.search(r"\\paperinfo\{[^}]+\}\{[^}]+\}\{(\d+)\}", text)[1])
    if len(reader.pages) != count or len(pages) != count:
        raise ValueError(f"Expected {count} pages in {source.name}")
    links = 0
    for i, (page, tex) in enumerate(zip(reader.pages, pages, strict=True), 1):
        title = tex.split("}{", 1)[1].split("}", 1)[0]
        extracted = " ".join(page.extract_text().split())
        # Text extraction can insert a space at a kerned pair such as “Tw”.
        if ("".join(title.split()) not in "".join(extracted.split()) or "\ufffd" in extracted or len(extracted) < 800
                or not extracted.endswith(f"{i} / {count}")):
            raise ValueError(f"Page text failed for {source.name} p. {i}")
        expected = [u.replace(r"\#", "#") for u in re.findall(r"\\href\{([^}]+)\}", tex)]
        if r"\pengref" in tex:
            expected.append(PAPER)
        actual = [ref.get_object()["/A"]["/URI"] for ref in page["/Annots"]]
        if not expected or expected != actual:
            raise ValueError(f"Check links in {source.name} p. {i}")
        for url in actual:
            check_link(url)
        links += len(actual)
    return count, links


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--check", action="store_true", help="Require the committed PDF bytes without writing")
    cli.add_argument("--fonts", type=Path, help="Use a local copy of the pinned DejaVu 2.37 zip")
    cli.add_argument("--only-cached", action="store_true", help="Use cached Tectonic resources only")
    args = cli.parse_args()
    if subprocess.check_output(["tectonic", "--version"], text=True, timeout=15).strip() != ENGINE:
        raise SystemExit("Use " + ENGINE)
    sources = sorted(SOURCE.glob("*.tex"))
    if not sources or {p.stem for p in OUTPUT.glob("*.pdf")} - {p.stem for p in sources}:
        raise SystemExit("Each published paper needs a matching LaTeX source")
    with TemporaryDirectory() as folder:
        work = Path(folder)
        fonts(args.fonts, work / "fonts")
        shutil.copyfile(SOURCE / "tlca12.sty", work / "tlca12.sty")
        env = dict(os.environ, SOURCE_DATE_EPOCH="1797120000")
        cmd = ["tectonic", "--untrusted", "-Z", "deterministic-mode", "--keep-logs"]
        if args.only_cached:
            cmd.append("--only-cached")
        for source in sources:
            shutil.copyfile(source, work / source.name)
            subprocess.run(cmd + [source.name], cwd=work, env=env, check=True, timeout=240)
            log = (work / source.with_suffix(".log").name).read_text(errors="replace")
            if re.search(r"Overfull \\[vh]box|Missing character:|^!", log, re.M):
                raise ValueError(f"Check layout, fonts and compilation of {source.name}")
            pdf = work / source.with_suffix(".pdf").name
            pages, links = verify(source, pdf)
            data = pdf.read_bytes()
            if args.check and (OUTPUT / pdf.name).read_bytes() != data:
                raise SystemExit(f"{pdf.name} differs. Rebuild with python3 paper/build.py")
            print(f"PASS {pdf.name} {pages} pages, {links} links, SHA-256 {sha256(data).hexdigest()}",
                  flush=True)
        if not args.check:
            OUTPUT.mkdir(parents=True, exist_ok=True)
            for pdf in sorted(work.glob("*.pdf")):
                shutil.copyfile(pdf, OUTPUT / pdf.name)


if __name__ == "__main__":
    main()
