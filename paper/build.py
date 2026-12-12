"""Typeset the companion from this file, then verify the PDF and source references."""
import argparse
from hashlib import sha256
from io import BytesIO
import os
from pathlib import Path
import re
import subprocess
from zipfile import ZipFile

from pypdf import PdfReader
from reportlab.lib.colors import HexColor
from reportlab.lib.pagesizes import A4
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfgen import canvas

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "output/pdf/why-higher-order-types-can-disappear.pdf"
LOCAL = "https://github.com/mhenglein/TLCA-12-typability-hierarchy/blob/00bd39483dcdba6522c4307a14220b9e670f825d/"
PENG = "https://github.com/Galuisss/fomega-typability-lean/blob/2225cccf2680b0c17fd527a4fefc0938a7318b00/"
PAPER = "https://hexagonmath.org/pdf/2612.01358v1"
TLCA = "https://tlca.di.unito.it/opltlca/opltlcasu19.html"
FONT_URL = "https://github.com/dejavu-fonts/dejavu-fonts/releases/download/version_2_37/dejavu-fonts-ttf-2.37.zip"
FONT_HASH = "7576310b219e04159d35ff61dd4a4ec4cdba4f35c00e002a136f00e96a908b0a"
W, H = A4
L, R = 49, W - 49
INK, SEA, GREY, FAINT, TINT = map(HexColor, ["#172943", "#006960", "#40576A", "#BFCFD3", "#EEF6F4"])
TITLE = "Why higher-order types can disappear"


def fonts(archive):
    data = archive.read_bytes() if archive else subprocess.check_output(
        ["curl", "--proto", "=https", "-fsSL", "--retry", "3", FONT_URL])
    if sha256(data).hexdigest() != FONT_HASH:
        raise ValueError("Unexpected font archive")
    with ZipFile(BytesIO(data)) as z:
        for short, name in [("Sans", "Sans"), ("Bold", "Sans-Bold"),
                            ("Text", "Serif"), ("Title", "Serif-Bold")]:
            font = BytesIO(z.read("dejavu-fonts-ttf-2.37/ttf/DejaVu" + name + ".ttf"))
            pdfmetrics.registerFont(TTFont(short, font))


def source(file, name):
    """Link to a unique named definition and detect line drift on rebuild."""
    lines = (ROOT / file).read_text().splitlines()
    pattern = re.compile(r"(?:theorem|def|abbrev) " + re.escape(name) + r"(?=$|\s)")
    hits = [i for i, line in enumerate(lines, 1) if pattern.match(line)]
    if len(hits) != 1:
        raise ValueError(f"Cannot locate {name} in {file}")
    return LOCAL + file + "#L" + str(hits[0])


def bridge(unit, name):
    return source("bridge/TLCA12" + ("/" + unit if unit else "") + ".lean", name)


def earlier(unit, name):
    return source("formal/FrontierResearch/Lowering/" + unit + ".lean", name)


def width(t, font, size):
    return pdfmetrics.stringWidth(t, font, size)


class Page:
    def __init__(self, pdf, number, topic, title, links):
        self.pdf, self.number, self.links = pdf, number, links
        self.put(L, 39, "TLCA   /   12     •     COMPANION", "Bold", 9, SEA)
        self.put(R, 39, topic.upper(), "Bold", 9, GREY, "right")
        self.rule(51)
        self.put(L, 87, title, "Title", 22.2)
        self.y = 111

    def rule(self, y):
        self.pdf.setStrokeColor(FAINT)
        self.pdf.setLineWidth(0.65)
        self.pdf.line(L, H-y, R, H-y)

    def put(self, x, y, text, font, size, color=INK, align="left", url=None):
        missing = [c for c in text if ord(c) not in pdfmetrics.getFont(font).face.charWidths]
        if missing:
            raise ValueError(f"Missing {font} glyphs {missing}")
        w = width(text, font, size)
        x -= {"left": 0, "center": w/2, "right": w}[align]
        if x < L-.1 or x+w > R+.1 or y > H-20:
            raise ValueError(f"Outside text area {x:.1f} to {x+w:.1f} at {y}: {text}")
        self.pdf.setFont(font, size)
        self.pdf.setFillColor(color)
        self.pdf.drawString(x, H-y, text)
        if url:
            self.pdf.linkURL(url, (x-1, H-y-3, x+w+1, H-y+size), thickness=0)
            self.links.append(url)

    def para(self, body, *, lead=False):
        font, size, line = ("Sans", 12.25, 17.4) if lead else ("Text", 11.2, 16.2)
        row = ""
        for word in body.split():
            added = (row + " " + word).strip()
            if width(added, font, size) > R-L:
                self.put(L, self.y, row, font, size)
                self.y += line
                row = word
            else:
                row = added
        self.put(L, self.y, row, font, size)
        self.y += line + 8

    def heading(self, title):
        self.y += 4
        self.put(L, self.y, title, "Bold", 12.2, SEA)
        self.y += 20

    def math(self, *lines, highlight=False):
        if highlight:
            self.pdf.setFillColor(TINT)
            self.pdf.rect(L, H-self.y-20*len(lines)+2, R-L, 20*len(lines)+16, fill=1, stroke=0)
            self.y += 4
        for line in lines:
            self.put(W/2, self.y, line, "Sans", 13.2, SEA if highlight else INK, "center")
            self.y += 20
        self.y += 14 if highlight else 6

    def finish(self, rows):
        print(f"Page {self.number} ends at {self.y:.0f} pt")
        if self.y > 741:
            raise ValueError("Text too close to source notes")
        self.rule(744)
        for i, (kind, refs) in enumerate(rows):
            y, x = 763 + i*17, L + 64
            self.put(L, y, kind, "Bold", 8.7, GREY)
            for label, target in refs:
                self.put(x, y, label, "Sans", 9.15, SEA, url=target)
                x += width(label, "Sans", 9.15) + 16
        self.put(L, 811, "12 December 2026     /     Companion to Xuyang Peng (2026)", "Sans", 8.6, GREY)
        self.put(R, 811, f"{self.number}   /   4", "Bold", 9, INK, "right")
        self.pdf.showPage()


def compose():
    stream, links = BytesIO(), []
    pdf = canvas.Canvas(stream, pagesize=A4, invariant=1, pageCompression=0, lang="en")
    pdf.setCreator("TLCA 12 · paper/build.py")
    pdf.setTitle(TITLE)
    pdf.setAuthor("TLCA 12 typability hierarchy project")
    pdf.setSubject("A companion to Xuyang Peng, Collapse and Separation in the System Fω Typability Hierarchy")

    p = Page(pdf, 1, "The question", TITLE, links)
    p.para("If a program can be typed using operators that take other operators as "
           "inputs, can we type it using only operators on types? Xuyang Peng proved that it can. The key "
           "is to give each shared variable one type that all its callers can use.", lead=True)
    p.heading("What has to stay the same?")
    p.para("Paweł Urzyczyn’s 1993 question concerns pure terms M built from variables, "
           "application and λ-abstraction. Types live in the derivation. No annotation "
           "appears in M. System F (F₀) quantifies over types. F₁ also permits operators "
           "taking any finite number of types. Fω allows operators of every finite order.")
    p.math("For every M,     M is typable in Fω    ⇔    M is typable in F₁.", highlight=True)
    p.para("Typable means there exist well-formed assumptions and a result type. Even "
           "for an open M, the positions of free variables stay fixed. Their types and "
           "the result may change. Every application stays in place, including those "
           "that could reduce. The reverse implication just reuses the F₁ rules in Fω.")
    p.heading("The choice belongs inside the arrow")
    p.para("Suppose two uses of the identity need A → A and B → B. A fresh binary "
           "operator c can choose either type. But c (A → A) (B → B) hides the arrow "
           "until c is chosen. How could we type the abstraction with c still unknown?")
    p.math("I = λx. x                 I  :  ∀c. (c A B) → (c A B)", highlight=True)
    p.para("Give x type c A B. Returning x works before anyone chooses c. At one use, "
           "take c = λX Y. X. At the other, take c = λX Y. Y. Each choice affects both "
           "ends of the arrow together. The two uses agree on a declaration without "
           "agreeing on a choice.")
    p.para("For the identity alone, ∀X. X → X would also work. Peng shows how to keep "
           "the same freedom when callers supply different higher-order constructors. "
           "His target needs just one free ground type and binary operator variables, "
           "instantiated by variables or either projection.")
    p.heading("What this companion checks")
    p.para("The two examples that follow grew out of our own attempt to solve "
           "Problem 12. Xuyang Peng got there first. We use these examples to explain "
           "his result, then show what changes when the input and output types must "
           "agree. The links below each page lead to the corresponding Lean proofs.")
    p.finish([("Sources", [("Urzyczyn · TLCA 12", TLCA), ("Peng · Theorem 1.1", PAPER + "#page=1"),
                           ("Peng · §6.2", PAPER + "#page=11")]),
              ("Lean", [("projections", bridge("Paper", "projections")), ("lower", bridge("", "lower")),
                        ("typable_iff", bridge("", "typable_iff")), ("toBinary", bridge("Saturated", "toBinary"))])])

    p = Page(pdf, 2, "One binder, two uses", "What the two calls share", links)
    p.para("Here is a complete program. The outer application supplies e once. "
           "Inside the body, k receives the same e twice, at different types.", lead=True)
    p.math("(λe k. k e e) (λf x. f x)", highlight=True)
    p.para("Arrows group to the right and applications to the left. Give k the type "
           "R(U) → R(V) → U, using the following abbreviations.")
    p.math("U = ∀A. A → A       V = U → U       F(X) = U → V → X       R(X) = F(X) → F(X)")
    p.heading("How an order-two choice disappears")
    p.para("In Fω let H take a unary type operator to a type. The supplier λf x. f x "
           "works at ∀H. ∀X. G(H,X) → G(H,X), where")
    p.math("G(H,X) = H(λZ. Z) → H(λZ. Z → Z) → H(λZ. X).")
    p.para("Indeed, give f type G(H,X) and x its first input type. Then f x has the "
           "remaining function type. Both calls take H = λP. P U. The three parts "
           "reduce to U, V and X, respectively. Each call can still choose its own X.")
    p.math("e  :  ∀X. R(X)          e at X = U  :  R(U)          e at X = V  :  R(V)", highlight=True)
    p.para("Use the leftmost declaration for the one λe binder. The same supplier "
           "has this type by taking f at F(X) and x at U. The two variable lookups "
           "start there, then specialize separately. Now k e e has type U, so both "
           "systems type the whole program at (R(U) → R(V) → U) → U.")
    p.heading("What if the calls disagree on H too?")
    p.para("Peng calls a description of what a caller needs a test. For an application, "
           "the input value and the test of the result determine a test of the input. "
           "This makes the type delivered by the argument match the function’s domain.")
    p.para("At a universal type, join the two chosen constructors along a fresh binary "
           "choice c. The body type now varies with c. Join its tests along that very "
           "same c. Each projection recovers both the constructor and its test. Repeating "
           "this operation combines the demands on each variable into one declaration.")
    p.para("The order matters. First combine what the uses ask for. Then the proof "
           "for the supplier produces a typing for that combined test, with the arrow "
           "still visible. Simply putting two finished derivations side by side would "
           "leave the binder without a type.")
    p.finish([("Examples", [("Fω and F₁ · whole_program", earlier("FiniteMixedClients", "whole_program")),
                            ("F₁ · client", bridge("Paper", "client"))]),
              ("Peng", [("Lemma 5.2", PAPER + "#page=10"), ("Context · good_join", PENG + "FomegaCollapse/Context.lean#L523"),
                        ("Interp.ap", PENG + "FomegaCollapse/App.lean#L128"),
                        ("extract", PENG + "FomegaCollapse/Extract.lean#L32")])])

    p = Page(pdf, 3, "The last argument", "Why the last identity matters", links)
    p.para("A typing can work until the very last argument. When it fails, the "
           "mistake may lie several applications earlier. Consider this closed term.", lead=True)
    p.math("v v I I             where     v = λr s t. t K I (λg. g r s) K", highlight=True)
    p.para("Let I = λx. x and K = λa b. a. Give K the type W = ∀A B. A → B → A. "
           "Then I can have type D = W → W. Write ⊥ = ∀Z. Z. No closed term "
           "has type ⊥ in the empty F₁ context.")
    p.heading("A valid choice that gets stuck")
    p.para("Take r of type X, s of type D and t of type ⊥. For each next argument "
           "of type L, instantiate ⊥ at L → ⊥. The application again has type ⊥. "
           "Even the pair λg. g r s has a type, Q = (X → D → D) → D.")
    p.math("v  :  T = ∀X. X → D → ⊥ → ⊥           v v  :  D → ⊥ → ⊥           v v I  :  ⊥ → ⊥")
    p.para("The first v takes X = T, so it accepts the second v. The first I fits D. "
           "The second I would need type ⊥. This particular derivation stops here.")
    p.heading("Change the choice at the start")
    p.para("Give t type D instead. Then t K has type W. Instantiate W at D and Q, "
           "giving D → Q → D. Feed it I and the pair to get D. The final K gives W. "
           "The very same v therefore also has this F₁ typing.")
    p.math("v  :  B = ∀X. X → D → D → W              v v  :  D → D → W              v v I I  :  W", highlight=True)
    p.para("Choose X = B for the first v. Both identities now fit. We typed the "
           "original application without reducing it or changing a single argument.")
    p.heading("How much can one last argument hide?")
    p.para("Range over all closed normal v = λr s t. m using each of r, s and t once, "
           "with B in Fω and T in F₁, both in empty contexts. Asking for some F₁ "
           "typing of every v v I I is equivalent to #12. Indeed, B supplies the Fω "
           "typing of the whole term, so collapse applies. The example above has the "
           "extra property that B itself works in F₁.")
    p.para("For the converse, a separate reduction shows it suffices to type p K in F₁ "
           "for every closed normal p of Fω type D that uses all its binders. Replace "
           "the inner I of v by p. Its type D supplies B in Fω as above. Normality "
           "gives p some F₁ type, enough for T. The assumed typing of v v I I now "
           "survives reduction to K p (λg. g v I) K and then to p K.")
    p.finish([("Example", [("stuck prefix", earlier("LiveLast", "boundary")),
                           ("no closed ⊥", earlier("Inhabitation", "no_closed_bottom")), ("repaired", bridge("Last", "repaired")), ("finalIdentity", bridge("Last", "finalIdentity"))]),
              ("General", [("exact class", earlier("LiveLast", "Test")), ("collapse_iff", earlier("LiveLast", "collapse_iff")),
                           ("witness", earlier("LiveLast", "witness")), ("p K tests", earlier("FixedOperator", "collapse_iff_applications")),
                           ("last", bridge("Consequences", "last"))])])

    p = Page(pdf, 4, "The boundary", "What a type can still tell us", links)
    p.para("Suppose we ask for just one extra fact. Can the input and the output "
           "of a function have the same type? Now the order of type operators matters.", lead=True)
    p.heading("Peng’s first separation above order one")
    p.para("Write N = λf x. f (f x) for Church two, and K = λa b. a as before. "
           "Peng’s Theorem 1.2 gives this closed term in normal form.")
    p.math("M₁ = λz f k. k (z N) (z (λx. f (f x))) (f K)", highlight=True)
    p.para("At order two, M₁ has type A → A for some A. In F₁ it still has a type. "
           "Yet there is no B at all for which M₁ has type B → B in F₁, even allowing "
           "free type operators. The equality of the two ends is what we lose.")
    p.para("Why? Equal ends let the output play the role of z again. The two calls "
           "supply a starting value N and a step that squares a function. The call f K "
           "exposes the growth as a run of initial lambdas. Peng shows that their count "
           "grows doubly exponentially, while the available type heights at order one "
           "grow at most exponentially. Section 8 proves these bounds.")
    p.heading("How the Lean proofs fit together")
    p.para("For collapse, encodeTyping translates all six local rules into Peng’s "
           "syntax, where constructors carry their kinds. Peng interprets the derivation "
           "and extracts a binary typing. lowerRanked reads it at order one. Reading "
           "back the term restores every index. The local theorem lower also checks the "
           "number of assumptions, so an empty term context remains empty.")
    p.para("For separation, encode_m₁ checks the witness by definition. We read "
           "Peng’s positive typing back into Fω. In the other direction we encode a "
           "hypothetical F₁ typing at order one. Reading constructors is injective, "
           "so the two endpoints still agree. Peng’s exclusion now applies.")
    p.para("Thus two questions with different answers use the same program. Some "
           "typing survives every time. A typing that lets us feed the result straight "
           "back as input can require higher order.")
    p.heading("Check it")
    p.para("With Lean 4.36.0 and Python 3.11 or later, run python3 bridge/check.py "
           "--theorem for collapse alone. Use --consequences instead for both results "
           "and the examples. Lean and Nanoda check the same export.")
    p.finish([("Peng", [("Collapse and Separation in the System Fω Typability Hierarchy (2026)", PAPER + "#page=2"),
                        ("Lean", PENG + "FomegaCollapse.lean#L41")]),
              ("Local", [("encodeTyping", bridge("Source", "encodeTyping")), ("lowerRanked", bridge("Target", "lowerRanked")),
                         ("collapse", bridge("", "collapse")), ("witness", bridge("Boundary", "encode_m₁")),
                         ("Fω", bridge("Boundary", "m₁_omega_endo")), ("F₁", bridge("Boundary", "m₁_f1_closed")),
                         ("exclusion", bridge("Boundary", "m₁_no_f1_endo")), ("checker", LOCAL + "bridge/check.py")])])


    pdf.save()
    return stream.getvalue(), links


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--check", action="store_true", help="Compare to the committed PDF without writing")
    cli.add_argument("--fonts", type=Path, help="Use a local copy of the pinned DejaVu 2.37 zip")
    args = cli.parse_args()
    os.environ["SOURCE_DATE_EPOCH"] = "1797033600"  # 2026-12-12, UTC
    fonts(args.fonts)
    data, links = compose()
    reader = PdfReader(BytesIO(data), strict=True)
    if len(reader.pages) != 4:
        raise ValueError("Expected exactly four pages")
    actual = []
    for page, key in zip(reader.pages, [TITLE, "k e e", "v v I I", "M₁"], strict=True):
        text = page.extract_text()
        if key not in text or "\ufffd" in text or len(text) < 900:
            raise ValueError(f"Text check failed for {key}")
        for ref in page["/Annots"]:
            obj = ref.get_object()
            uri = obj["/A"]["/URI"]
            if not uri.startswith((LOCAL, PENG, PAPER, TLCA)):
                raise ValueError(f"Unexpected link {uri}")
            actual.append(uri)
    if actual != links or len(links) < 16:
        raise ValueError("Missing or reordered PDF references")
    if args.check:
        if data != OUT.read_bytes():
            raise SystemExit("PDF differs. Rebuild with python3 paper/build.py")
    else:
        OUT.parent.mkdir(parents=True, exist_ok=True)
        OUT.write_bytes(data)
    print(f"PASS  4 pages, {len(links)} links, SHA-256 {sha256(data).hexdigest()}")


if __name__ == "__main__":
    main()
