"""A standalone proof of the criterion for partial shape assignments."""
from io import BytesIO

from reportlab.pdfgen import canvas
from build import A4, PAPER, PENG, ROOT
from networks import Sheet, render

TITLE = "Where an arrow shape breaks a cycle"
OUT = ROOT / "output/pdf/arrow-shapes.pdf"
BASE = ("https://github.com/mhenglein/TLCA-12-typability-hierarchy/blob/"
        "53db1e560096343d4445d1b97eac1189a02cb3c2/bridge/TLCA12/")


def src(unit):
    return BASE + "Interface" + unit + ".lean"


def compose():
    stream, links = BytesIO(), []
    pdf = canvas.Canvas(stream, pagesize=A4, invariant=1, pageCompression=0, lang="en")
    pdf.setTitle(TITLE)
    pdf.setAuthor("TLCA 12 typability hierarchy project")
    pdf.setSubject("Preserving partial arrow shapes in systems of Curry judgments")
    pdf.setCreator("TLCA 12 · paper/interfaces.py")
    p = Sheet(pdf, 1, "Constrained typability", TITLE, links)
    p.para("Suppose two functions use each other’s results. Asking for some common "
           "assignment of types can require any order. But if even one of those two "
           "types has a prescribed simple arrow shape, order one suffices whenever "
           "the requirements can be met at all.", lead=True)
    p.math("y : B   ⊢   M : A               x : A   ⊢   N : B", highlight=True)
    p.heading("What can be prescribed?")
    p.para("An arrow shape is an ordered binary tree with unlabelled leaves. At a leaf "
           "allow a proper type whose constructor β-normal form is headed by a free "
           "variable. Its arguments are opaque. At a fork require an arrow with the two "
           "given shapes. Close these rules under constructor β-conversion and insertion "
           "of unused universal quantifiers of any kind at any node.")
    p.para("Thus a → b and ∀c. (F (∀X.X) → a) have the same shape when c is unused. "
           "The type ∀X. X → X does not have this shape. Its binder is used.")
    p.heading("Theorem 1. An exact test")
    p.para("Fix a finite directed graph. Each vertex has an ordered input list, possibly "
           "empty, repeated or partly unused. Fix shapes on any subset of the vertices, "
           "called marks. A labelling puts a pure λ-term at each vertex or leaves it "
           "external. Choose a proper type per vertex in one common kind context. Each "
           "term must have its vertex type under the list of input declarations. External "
           "vertices still need types. Every mark must match.")
    p.para("Fix any r ≥ 1. The following two conditions are equivalent.")
    p.para("1. For every labelling, if it has an Fω solution respecting the marks, it "
           "has an Fᵣ solution respecting those same marks.")
    p.para("2. Every directed cycle contains at least one mark.")
    p.para("In the positive case the binary calculus of Xuyang Peng suffices. In the negative "
           "case normal definitions can force every positive order, even if we forget "
           "all marks in the target.")
    p.para("We use Curry assignment. F₀ is System F. Constructor order starts at zero "
           "and ord(j → k) = max(ord(j) + 1, ord(k)). No term changes during translation.")
    p.refs([("Definitions and criterion", src("Criterion")), ("Shapes", src("Profile")),
            ("Two cycles tested", src("Checks"))])

    p = Sheet(pdf, 2, "Proof ingredients", "What a caller can ask for", links)
    p.para("We use the observation model in Peng’s proof of collapse, §§5–7. His "
           "theorem for a single judgment can change both declarations freely. "
           "To keep several connected judgments consistent we need the following "
           "ingredients of that proof.")
    p.heading("Observations and specialization")
    p.para("Fix Peng’s base interpretation of all free constructor variables. For each "
           "type A there are nonempty sets of values x and tests n. A pair determines "
           "an observation O(A,x,n), a finite type tree. It can contain arrows, one "
           "ground atom, binary choices and blocks that bind private choices.")
    p.para("Write Γ ⊩ M : T for a judgment on these trees. For every sufficiently large "
           "k, interpreting each block with k binary binders gives a typing, uniformly "
           "in the free choices. Only binary variables are quantified. Instantiations "
           "use variables or the two projections. We say U refines T if every judgment "
           "at U also holds at T, with the same term and assumptions.")
    p.math("U refines T      if      Γ ⊩ M : U    implies    Γ ⊩ M : T    for all Γ, M.")
    p.para("Refining an input preserves a judgment. The new variable at U still has "
           "the requested type T by specialization. Apply Peng’s context rule to all "
           "slots, including multiple occurrences of the same declaration.")
    p.heading("Two facts from Peng")
    p.para("1. At a fixed value x, any two observations of A have a common refinement "
           "at x. Join their tests. The projections recover the two requests. This "
           "works even when the two tests supply different constructors.")
    p.para("2. Each typing derivation computes an output value from input values. "
           "For every test of that output, it returns input tests so that the same "
           "term has the output observation under the resulting input observations. "
           "The output value is chosen before the output test.")
    p.para("We use these facts at each vertex separately. The next step makes their "
           "choices agree across the whole graph.")
    p.refs([("Soundness", PENG+"FomegaCollapse.lean"), ("Joining tests", PENG+"FomegaCollapse/Observe.lean"),
            ("Context rule", PENG+"FomegaCollapse/Target.lean"), ("Refinement", src("Order"))])

    p = Sheet(pdf, 3, "Upper bound", "Two passes give one assignment", links)
    p.heading("Lemma 2. A mark gives a single observation")
    p.para("For a matching declaration the observation is independent of the value "
           "and test. It has the specified arrow shape after deleting blocks.")
    p.para("Proof. Normalize type constructors. A variable head in the base environment "
           "ignores all arguments and returns the ground observation. An arrow gives "
           "a block over the arrow between its two observations. At an unused binder "
           "the caller supplies a constructor, and the body ignores it. This adds a "
           "block over the same body observation. Formally these statements hold in "
           "every dimension, so shifting the body under a block leaves the conclusion "
           "unchanged. Conversion preserves denotation. This proves the lemma.")
    p.para("These trees contain no choice nodes. Interpreting a block therefore inserts "
           "only unused binders. In particular a mark matches again after interpretation.")
    p.heading("Forward pass. Fix a value at every vertex")
    p.para("Take an Fω solution. Ignore edges out of marks only when sorting. The "
           "remaining graph is acyclic, so order it with suppliers before clients. "
           "Start with arbitrary valid values everywhere. At each defined vertex compute "
           "its value from the current inputs. Keep external values unchanged.")
    p.para("For each final value collect its observations over all tests. Each possible "
           "output in this set has a supporting judgment with inputs from the corresponding "
           "sets, by fact 2. A marked input might still have had a provisional value. "
           "Lemma 2 ensures that its observation is also available at the final value.")
    p.heading("Backward pass. Agree on the types")
    p.para("Start with one observation per vertex. Process definitions in reverse order. "
           "For the current output take a supporting judgment. Join each input request "
           "with that supplier’s current observation using fact 1. Repeat for every slot. "
           "Only earlier vertices can change, since every other request is at a mark. "
           "Hence every processed output stays fixed. Input refinement keeps all processed "
           "judgments valid, including the one just added.")
    p.para("Finally take the maximum of the finitely many thresholds for k, using zero "
           "if none occur. Interpret all trees together with one ground name. This is "
           "the promised binary solution and proves sufficiency.")
    p.refs([("Two passes", src("Flow")), ("Common depth", src("")), ("Vacuous blocks", src("Profile")),
            ("Neutral heads", src("Shape"))])

    p = Sheet(pdf, 4, "Converse and consequence", "Where higher order can still enter", links)
    p.heading("A cycle that avoids the marks")
    p.para("Fix r ≥ 0. Peng’s Theorem 1.2 gives a closed β-normal abstraction λx.b "
           "that has some type T → T at order r + 1 and none at order r. Choose a "
           "simple cycle missing all marks. At its first vertex place b, reading the "
           "last vertex as x. Each other vertex on the cycle returns its predecessor. "
           "Leave other vertices external. A loop needs just b.")
    p.math("C ⊢ b : A               A ⊢ x : B               B ⊢ x : C", highlight=True)
    p.para("At order r + 1 give the cycle type T throughout. Reuse one fresh ground "
           "variable for all leaves of all prescribed shapes. Extra inputs may be "
           "ignored. The routed bodies are normal. The formal construction also permits "
           "unmarked branches that copy a predecessor and receive T.")
    p.para("Conversely, take any solution, even one ignoring the marks. Restrict the "
           "cycle judgments to their chosen inputs. A variable may change type through "
           "instantiation, so A, B and C above need not be equal. Substitute b into each "
           "successive variable judgment. This keeps the body b unchanged and derives "
           "C ⊢ b : C. Abstraction gives an endomorphism without raising the order. "
           "Thus order r is impossible. This proves necessity and the strictness claim.")
    p.heading("Corollary 3. An obstruction for a single term")
    p.para("Suppose an arbitrary closed term M has type A → A in Fω, and A matches "
           "some arrow shape. Then M has a type B → B in F₁ with B of that same shape.")
    p.para("Proof. By Lemma 2 both copies of A have one observation U. Soundness "
           "gives M at a block over U → U. The outer block is unused, so instantiate "
           "it away and interpret both copies at the same depth. This needs no η rule. "
           "In particular every endotype of each of Peng’s separators above order one "
           "fails to match any such shape.")
    p.para("The result allows leaf names to merge and unused binders to appear inside "
           "arrows. Whether literal simple annotations can always survive remains open.")
    p.refs([("Converse", src("Criterion")), ("Endomorphisms", src("Profile")),
            ("Peng’s hierarchy", PENG+"FomegaCollapse/Hierarchy.lean")])
    pdf.save()
    return stream.getvalue(), links


if __name__ == "__main__":
    render(compose, OUT, [TITLE, "Observations", "Forward pass", "Corollary 3"])
