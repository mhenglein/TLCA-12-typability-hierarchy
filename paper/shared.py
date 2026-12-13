"""Shared proof tables, using the project paper layout and the pinned proof."""
from io import BytesIO

from reportlab.pdfgen import canvas
from build import A4, PENG, ROOT
from networks import Sheet, render

TITLE = "How much can sharing save?"
OUT = ROOT / "output/pdf/sharing-proofs.pdf"
BASE = ("https://github.com/mhenglein/TLCA-12-typability-hierarchy/blob/"
        "661dcd0f7c07e0fc2a645b86502b9dcd3a26893a/")


class Page(Sheet):
    pages = 3


def src(unit=""):
    return BASE + "bridge/TLCA12/Shared" + unit + ".lean"


def compose():
    stream, links = BytesIO(), []
    pdf = canvas.Canvas(stream, pagesize=A4, invariant=1, pageCompression=0, lang="en")
    pdf.setTitle(TITLE)
    pdf.setAuthor("TLCA 12 typability hierarchy project")
    pdf.setSubject("Optimal linear proofs and tower lower bounds with shared syntax")
    pdf.setCreator("TLCA 12 · paper/shared.py")
    p = Page(pdf, 1, "Proof size with sharing", TITLE, links)
    p.para("Allow both sides of a translation to share types, terms, contexts and "
           "proof steps. For a family with one redex, the shortest source proof "
           "is linear to within an additive constant. Every lower positive order "
           "still costs at least one exponential per order lost.", lead=True)
    p.para("Use Curry assignment with constructor β-conversion. F₀ is System F. "
           "Fᵣ permits constructors up to order r. The order of * is 0 and that "
           "of i → j is max(ord(i)+1, ord(j)). Define E(0,m) = m and E(i+1,m) "
           "as 2 raised to E(i,m). All indices are natural numbers.")
    p.heading("Theorem 1. Minimum table size")
    p.para("Fix s > r ≥ 1. Set j = s−1, n = 64(m+1) and k = n+2. For the term "
           "W below, let Nᵢ be the smallest number of entries in any order i proof "
           "table, allowing arbitrary well-formed environments and result types. "
           "Both minima exist. For some constant c independent of m,")
    p.math("2k + 8 ≤ Nₛ ≤ 2k + c,                 E(s−r,m) < Nᵣ.", highlight=True)
    p.para("The upper bound at order s uses a fixed closed endomorphism type. The "
           "lower bound at order r even allows the declaration types and the result "
           "to vary with m. For example, lowering from order three to one can turn "
           "a linear table into one of at least double exponential size.")
    p.heading("Xuyang Peng’s terms")
    p.para("Write a₀ = λx y. x and aᵢ = λf x. f (f x) for i > 0. Let S(f) = λx. f (f x) "
           "with x fresh. Define t₀(f) = f and tᵢ₊₁(f) = tᵢ(f aᵢ). Write hᵏ x for k nested calls.")
    p.math("Mⱼ = λz f u. u (z aⱼ) (z (S(f))) (tⱼ(f)),",
           "W = (λh x. hᵏ x) Mⱼ.")
    p.para("Peng gives Mⱼ a fixed closed type A → A at order s. His collapse "
           "theorem ensures W has an order-one typing. His sharp double exponential "
           "at orders two and one measures normalized type height. This paper "
           "measures the size of the whole proof with sharing.")
    p.refs([("Theorem", src()), ("Witness", PENG+"FomegaCollapse/Witness.lean"),
            ("Earlier cost paper", BASE+"output/pdf/the-cost-of-lowering-order.pdf")])

    p = Page(pdf, 2, "Representation and source bound", "One entry per operation", links)
    p.para("In a finite table each operation refers only to earlier entries. References "
           "can repeat without limit. Copies and unused entries are allowed. A proof "
           "of a judgment is a table containing that judgment.", lead=True)
    p.heading("Exactly what is stored")
    p.para("Make one entry for each allocated node of a kind, list of kinds, constructor, "
           "list of term declarations, or raw term. Reference its children. A constructor "
           "variable refers to its kind context. Constructor lambdas and universals "
           "also reference the bound kind. The empty term context refers to its kind "
           "context. Indices have unit cost. Each list has an empty node and a node per cons.")
    p.para("Each inference stores references to its term context, subject, result type "
           "and all premise judgments. Application also references the domain. "
           "Universal introduction references the kind and elimination its constructor "
           "argument. Variable, abstraction and conversion need no further references. "
           "Use the usual typing side conditions. Count one entry per operation, "
           "including each inference. We charge neither for checking side conditions "
           "nor for conversion certificates. This counts nodes, without bit lengths or "
           "instructions that generate further syntax.")
    p.heading("Lemma 2. The tables give exactly the ordinary typings")
    p.para("Read a table in order. Each inference is a correct ordinary rule with "
           "available premises. Conversely, build the syntax by induction. To add an "
           "inference, concatenate tables for its required syntax and for all premises, "
           "then add the inference. All earlier references remain valid. This also "
           "proves both existence claims on page 1, by well-ordering.")
    p.heading("Lemma 3. Two entries per iteration suffice")
    p.para("Put B = A → A. Build a fixed table for Mⱼ : B, both lookups in "
           "h : B, x : A, the context h : B, and B → B. The proof already provides "
           "the empty context, B and A. Starting at x, each step adds one application "
           "term and its inference. Reuse the lookup of h each time. The two lambdas "
           "and the final application take six further entries, two each. Hence 2k+c "
           "entries suffice. The same argument works with any fixed typable "
           "endomorphism in place of Mⱼ.")
    p.refs([("Entries and rules", src("Table")), ("Adequacy", src("Build")),
            ("Iteration", src())])

    p = Page(pdf, 3, "Two lower bounds", "Sharing cannot shorten a path", links)
    p.heading("Lemma 4. Every proof table pays twice for term depth")
    p.para("Let a count all entries other than inferences and b count inferences. "
           "Measure term depth with variables at one and each other node adding "
           "one to the maximum child depth. Every stored term has depth at most "
           "a. Every subject of a stored inference has depth at most b.")
    p.para("Indeed the two bounds hold initially. Adding a syntax node increases "
           "a. Adding an inference increases b. A variable has depth one, application "
           "and abstraction add one to the greatest premise depth, and every other "
           "rule preserves its subject. Every conclusion references its own subject. "
           "Hence both bounds apply to W. Its numeral gives depth at least k+4 "
           "including the last application. Add the bounds to obtain 2k+8.")
    p.heading("Lemma 5. A table of length N bounds two proof quantities")
    p.para("Unfold all shared steps. Let q count the most universal rules on one "
           "proof path. Let H bound raw depth of application domains and universal "
           "elimination arguments, and one plus the right spine length in arrows of "
           "each generalized kind. Raw constructor depth starts at zero and adds one "
           "per node above a variable, ignoring kind annotations. We can take")
    p.math("q ≤ N,                       H ≤ N.", highlight=True)
    p.para("Each step along a path visits an earlier entry. Each charged constructor "
           "or kind has its own required reference and the same argument applies "
           "to its children. Reusing such entries may copy paths when unfolding, "
           "but the maximum of their lengths cannot increase.")
    p.heading("Apply the earlier depth bound")
    p.para("Use Theorem 1 and its stronger path bound in The cost of lowering "
           "constructor order, pages 2–5. In any order r proof of this W, that argument "
           "extracts a type for tⱼ(Sⁿ(aⱼ)) of raw depth at most (n+2)d¹⁵, "
           "where d = max(H,2q+1,2). Peng’s reduction produces E(s,n)+1 leading "
           "lambdas. An order r type of depth D permits at most E(r,D) of them. "
           "Cancelling r levels gives E(s−r,n) < (n+2)d¹⁵.")
    p.para("Set g = s−r, z = E(g−1,m). If N ≤ E(g,m), Lemma 5 gives d ≤ 2^(z+2). "
           "Also n+2 ≤ 2^(7+z). Hence the exponent on the right is at most "
           "7+z+15(z+2) ≤ 64(z+1) ≤ E(g−1,n). The last inequality follows by "
           "induction on g−1 using 64(2^x+1) ≤ 2^(64(x+1)). This contradicts "
           "the strict bound above.")
    p.refs([("Depth counts", src("Count")), ("Table bounds", src("Table")),
            ("Path bound", BASE+"bridge/TLCA12/CostGap.lean")])
    pdf.save()
    return stream.getvalue(), links


if __name__ == "__main__":
    render(compose, OUT, [TITLE, "One entry per operation", "Sharing cannot shorten"])
