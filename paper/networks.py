"""Build the network paper with the companion's pinned fonts and layout helpers."""
import argparse
from hashlib import sha256
from io import BytesIO
import os
from pathlib import Path

from pypdf import PdfReader
from reportlab.pdfgen import canvas
from build import A4, GREY, H, INK, L, PAPER, PENG, Page, R, ROOT, SEA, TINT, fonts, width

TITLE = "When types feed back"
OUT = ROOT / "output/pdf/when-types-feed-back.pdf"
BASE = ("https://github.com/mhenglein/TLCA-12-typability-hierarchy/blob/"
        "560c9f138e68dd90079830b69a12899e384b79db/bridge/TLCA12/")


class Sheet(Page):
    pages = 4

    def __init__(self, pdf, page, topic, title, links):
        self.pdf, self.number, self.links = pdf, page, links
        self.put(L, 39, "TLCA   /   12     •     RESEARCH NOTE", "Bold", 9, SEA)
        self.put(R, 39, topic.upper(), "Bold", 9, GREY, "right")
        self.rule(51)
        self.put(L, 87, title, "Title", 22.2)
        self.y = 114

    def refs(self, items):
        print(f"Page {self.number} ends at {self.y:.0f} pt")
        if self.y > 744:
            raise ValueError("Text too close to references")
        self.rule(747)
        self.put(L, 766, "PROOFS", "Bold", 8.7, GREY)
        x = L + 59
        for title, uri in items:
            self.put(x, 766, title, "Sans", 9.1, SEA, url=uri)
            x += width(title, "Sans", 9.1) + 14
        self.put(L, 783, "PENG", "Bold", 8.7, GREY)
        self.put(L + 59, 783, "Collapse and Separation in the System Fω Typability Hierarchy (2026)",
                 "Sans", 9.1, SEA, url=PAPER)
        self.put(L, 811, "13 December 2026     /     TLCA 12 typability hierarchy project", "Sans", 8.6, GREY)
        self.put(R, 811, f"{self.number}   /   {self.pages}", "Bold", 9, INK, "right")
        self.pdf.showPage()

    def spectrum(self):
        top = self.y - 5
        for i, cells in enumerate([
                ("Available edges", "Normal bodies", "Arbitrary bodies"),
                ("No vertices", "{0}", "{0}"),
                ("Vertices, no edges", "{0}", "{0, 1}"),
                ("An edge, no cycle", "{0, 1}", "{0, 1}"),
                ("A directed cycle", "0, 1, 2, …", "0, 1, 2, …")]):
            y = top + i*24
            if i in (0, 4):
                self.pdf.setFillColor(TINT)
                self.pdf.rect(L, H-y-7, R-L, 24, stroke=0, fill=1)
            for x, label in zip((L+10, L+213, L+353), cells):
                self.put(x, y, label, "Bold" if i == 0 else "Sans", 10.5, SEA if i == 0 else INK)
            if i in (1, 2):
                self.rule(y + 7)
        self.y = top + 125


def src(unit):
    return BASE + "Network" + unit + ".lean"


def compose():
    stream, links = BytesIO(), []
    pdf = canvas.Canvas(stream, pagesize=A4, invariant=1, pageCompression=0, lang="en")
    pdf.setTitle(TITLE)
    pdf.setAuthor("TLCA 12 typability hierarchy project")
    pdf.setSubject("The exact constructor orders of finite systems of Curry typings")
    pdf.setCreator("TLCA 12 · paper/networks.py")
    p = Sheet(pdf, 1, "Constructor order and type sharing", TITLE, links)
    p.para("When a system is typable, ten clients can share one declared type at order one if no cycle occurs. "
           "If even one path leads back to the producer, choosing the programs on that path "
           "can force any finite order.", lead=True)
    p.para("We use Curry typing. F₀ is System F, Fᵢ allows constructors up to order i, "
           "and Fω allows all finite orders. The terms carry no type annotations.")
    p.heading("One unknown type per vertex")
    p.para("Fix a finite directed graph. Vertex v has an ordered list of inputs u₁, …, uₖ. "
           "The edge u → v makes u available to v. Inputs may repeat or go unused. Give "
           "each vertex a pure λ-term Mᵥ with these local slots. A solution assigns one "
           "proper type A(v) per vertex, in one common kind context, so that simultaneously")
    p.math("x₁ : A(u₁), …, xₖ : A(uₖ)   ⊢   Mᵥ : A(v).")
    p.para("Every use starts from the shared declaration and may instantiate it independently. "
           "All types can change when the order changes. Every term, slot and connection stays fixed. "
           "A cycle constrains types. It gives no operational rule for recursion.")
    p.heading("Theorem 1. All possible least orders")
    p.para("Fix the graph and vary its terms. Among systems solvable in Fω, the following "
           "sets give exactly the least finite orders that occur. Normal means β-normal "
           "before connecting the terms. Every vertex in the table has a definition.")
    p.spectrum()
    p.para("Thus every solvable system descends to F₁ exactly when the graph is acyclic. "
           "The same criterion holds at each fixed order above one. It still holds if "
           "we allow vertices without definitions as extra choices for the labelling.")
    p.heading("Relation to the original problem")
    p.para("Xuyang Peng proved collapse for one unrestricted judgment and strictness for "
           "equal endpoints (Theorems 1.1 and 1.2). We use both results as inputs. The "
           "classification concerns a whole set of judgments sharing type unknowns.")
    p.refs([("Normal and arbitrary spectra", src("Spectrum")), ("Universal criterion", src("")),
            ("Peng, Theorems 1.1–1.2", PAPER+"#page=1")])

    p = Sheet(pdf, 2, "Upper bound", "One binding for every client", links)
    p.para("Suppose u supplies both v and w, and z uses v, w and v again. "
           "Place the definitions in dependency order. Write let x = N in P for "
           "(λx.P) N, keeping the application intact.")
    p.math("let u = U in let v = V[u] in let w = W[u] in",
           "let z = Z[v,w,v] in λx.x", highlight=True)
    p.para("Brackets name local slots, with capture avoided. Both copies of v refer to "
           "the same binder. No use of V is inlined. The final identity just finishes "
           "the term, so even a definition used by no client remains in the proof.")
    p.heading("Lemma 2. Exact compilation at each order")
    p.para("In any acyclic graph, a labelling has a solution in Fᵢ exactly when its compiled "
           "closed term has some Fᵢ type. Here i is any finite constructor order. Replace "
           "a vertex with no definition by a plain abstraction over the remaining term.")
    p.para("Proof. A nonempty finite acyclic graph has a vertex with no incoming edge. "
           "Otherwise following predecessors eventually repeats a vertex. Remove such "
           "vertices in turn to obtain the order. From a solution, rename each local slot "
           "to the corresponding earlier binder. Abstraction and application type each "
           "let, from the inside out. The same construction also works in Fω.")
    p.para("Conversely, invert a typing of (λx.P) N at any result. Application inversion "
           "gives λx.P : A → B and N : A in the current context for some A,B. The final "
           "result need not be B. Abstraction inversion gives P : B with x : A. "
           "Record A and continue inside P, keeping every earlier declaration.")
    p.para("These inversions allow quantifier rules and constructor β-conversion. To forget "
           "a generalization above the application, substitute a closed constructor of its "
           "kind, built from constant functions ending in ∀X.X. For a bare abstraction "
           "open its leading quantifiers the same way. For a specified arrow use "
           "generation at that arrow, by substitution and injectivity of arrows under conversion.")
    p.para("Restrict each definition to its own slots. Each variable occurrence still has "
           "its original lookup, even if two positions shared a binder. This proves the lemma.")
    p.heading("Corollary")
    p.para("Apply Peng’s collapse once to the compiled term. Decode that derivation to "
           "obtain an F₁ solution with a single available free ground type variable.")
    p.refs([("Topological order", src("Graph")), ("Compilation and recovery", src("Let")),
            ("Inversion", PENG+"FomegaCollapse/RankInversion.lean")])

    p = Sheet(pdf, 3, "Lower bound", "A path back to the input", links)
    p.para("Suppose a vertex s reads u and a path runs from s back to u. "
           "At s put the body b of λx.b, with x reading u. Each remaining vertex on a "
           "simple return path returns its predecessor. For example, use three vertices.")
    p.math("C ⊢ b : A             A ⊢ x : B             B ⊢ x : C", highlight=True)
    p.para("Each left side declares the single free slot x at the displayed type. "
           "The middle judgment allows B to be an instance of A. Equating the three "
           "types would discard valid solutions.")
    p.heading("Lemma 3. An exact reduction for any abstraction")
    p.para("Take b with at most x free. With the routing fixed, the system "
           "has an Fᵢ solution exactly when λx.b has type T → T for some T in Fᵢ. "
           "This holds at all finite orders with the same terms.")
    p.para("Proof. From an endomorphism typing, assign T around the cycle. Use the "
           "ordinary identity at type T → T elsewhere. Ignore unused inputs by weakening. "
           "In the implementation a tree of extra copies may branch off the cycle. "
           "Assign T to those copies too.")
    p.para("Conversely, remove unused assumptions. If Γ ⊢ b : A and x : A ⊢ x : B, "
           "substitution gives Γ ⊢ b : B with exactly the same b. Apply this step along "
           "the path. The example gives C ⊢ b : C. A loop needs no step. In general "
           "abstraction closes the resulting judgment at the type of u. No order increases.")
    p.para("To choose the copies, take the vertices reachable from s. Each other reachable "
           "vertex reads a predecessor one step closer to s. Following parents from u "
           "terminates at s. All unreachable vertices use the identity.")
    p.heading("Every positive order occurs")
    p.para("Peng’s Theorem 1.2 gives a closed normal λx.b for each r ≥ 0 whose least "
           "endomorphism order is r + 1. For r = 1, put D = λf x.f (f x) and K = λx y.x. "
           "His abstraction is")
    p.math("λz f k. k (z D) (z (λx. f (f x))) (f K).")
    p.para("Placing just its body at s gives a labelling of least order two. The same "
           "construction works at every positive order. All bodies stay normal because "
           "the transformation only renames variables. The graph may have chords or "
           "other cycles, since a slot only grants permission to use its input.")
    p.refs([("Transport and reduction", src("Cycle")), ("All orders", src("")),
            ("Peng’s witnesses", PENG+"FomegaCollapse/Hierarchy.lean")])

    p = Sheet(pdf, 4, "The bottom two orders", "Why one edge matters", links)
    p.para("A normal definition in isolation has a System F type. Two such definitions "
           "can already need F₁ if the result type of one must serve as the input "
           "declaration of the other.", lead=True)
    p.heading("Lemma 4. Split a known first jump")
    p.math("u = D                        v = x D K     (x reads u)", highlight=True)
    p.para("Both terms are normal. A System F solution would give D : T and x : T ⊢ x D K : B. "
           "Substitution would type D D K, contrary to Urzyczyn’s first separation "
           "(see Peng, Example 2.1 and Proposition B.1).")
    p.para("For the positive direction take Peng’s binary typing of D D K. Application "
           "inversion gives D D : P → Q and K : P. Factor the inner call while keeping "
           "its result. At its application rule replace the first D by x at the same "
           "type T. Instantiations above the rule carry over unchanged.")
    p.para("At a generalization over c, generalize the closed producer to ∀c.T. In "
           "the client, instantiate x at the fresh c to recover T, then generalize "
           "the result. This induction gives D : U and x : U ⊢ x D : P → Q. Apply "
           "to K. Place D at all other vertices and ignore extra slots. This works "
           "on any edge between distinct vertices. Page 3 handles a loop.")
    p.heading("Completing the table")
    p.para("Constant identity bodies always give order zero. With no edges every "
           "solvable normal body is closed. Type its bound variables at ∀X.X. A variable "
           "at the head of an application can instantiate to accept all its arguments "
           "and return any chosen type. Induction on normal forms gives independent "
           "System F typings in the empty kind context.")
    p.para("With arbitrary bodies and at least one vertex, D D K at every vertex "
           "forces order one. The empty graph is vacuous. Any finite Fω solution has "
           "a finite maximum order over all declarations and derivations. This proves Theorem 1.")
    p.heading("Scope")
    p.para("Order counts constructor kinds, with ord(*) = 0 and ord(j → k) = max(ord(j) + 1, "
           "ord(k)). The systems use Curry assignment and constructor β-conversion. "
           "The theorem leaves fixed annotations and several producers for one type open.")
    p.refs([("Factorization and spectra", src("Spectrum")), ("Concrete checks", src("Checks")),
            ("Peng, Example 2.1", PAPER+"#page=4")])
    pdf.save()
    return stream.getvalue(), links


def render(compose, out, keys):
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--fonts", type=Path)
    cli.add_argument("--check", action="store_true")
    args = cli.parse_args()
    os.environ["SOURCE_DATE_EPOCH"] = "1797120000"
    fonts(args.fonts)
    data, links = compose()
    pages = PdfReader(BytesIO(data), strict=True).pages
    actual = []
    for page, key in zip(pages, keys, strict=True):
        text = page.extract_text()
        if key not in text or "\ufffd" in text or len(text) < 1000:
            raise ValueError(f"Bad text on page with {key}")
        actual.extend(a.get_object()["/A"]["/URI"] for a in page["/Annots"])
    if actual != links:
        raise ValueError("Missing link")
    if args.check:
        if out.read_bytes() != data:
            raise SystemExit(f"Rebuild {out.name} using this script without --check")
    else:
        out.parent.mkdir(parents=True, exist_ok=True)
        out.write_bytes(data)
    print("PASS", sha256(data).hexdigest())


if __name__ == "__main__":
    render(compose, OUT, [TITLE, "Lemma 2", "Lemma 3", "Lemma 4"])
