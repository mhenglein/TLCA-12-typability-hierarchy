"""Labelled simple interfaces, restored after the binary translation."""
from io import BytesIO

from reportlab.pdfgen import canvas
from build import A4, PENG, ROOT
from networks import Sheet, render

TITLE = "Which type names can stay fixed?"
OUT = ROOT / "output/pdf/keeping-type-names.pdf"
BASE = ("https://github.com/mhenglein/TLCA-12-typability-hierarchy/blob/"
        "0e6ddca969ad5a881d98dc2f587968666a865312/bridge/TLCA12/")


def src(unit=""):
    return BASE + "Color" + unit + ".lean"


def compose():
    stream, links = BytesIO(), []
    pdf = canvas.Canvas(stream, pagesize=A4, invariant=1, pageCompression=0, lang="en")
    pdf.setTitle(TITLE)
    pdf.setAuthor("TLCA 12 typability hierarchy project")
    pdf.setSubject("Literal atomic assignments and simple types with labelled leaves")
    pdf.setCreator("TLCA 12 · paper/colors.py")
    p = Sheet(pdf, 1, "Literal assignments", TITLE, links)
    p.para("If every declaration and the result of an Fω typing are free ground "
           "variables, the whole judgment holds in F₁ unchanged. Names can repeat "
           "or differ. The raw term may contain arbitrary redexes.", lead=True)
    p.math("α₁, …, αₙ ⊢ M : β     in Fω    iff    α₁, …, αₙ ⊢ M : β     in F₁.",
           highlight=True)
    p.para("The list gives the types of the term variables in slot order. A ground "
           "variable is a constructor variable of kind *. Keep the same kind context K. "
           "The reverse implication is inclusion. For the forward implication we prove "
           "a stronger statement with shared intermediate types.")
    p.heading("Theorem 1. Fixed names and unknowns together")
    p.para("Fix finitely many vertices. Each v has a list of input vertices d(v), "
           "with repetitions allowed. Fix a free ground variable in K at each of any "
           "chosen vertices, called marks. Give each vertex either a term or no definition. "
           "A solution assigns one type Aᵥ in K to each vertex, respecting the marks. "
           "At every defined vertex require")
    p.math("Aᵤ₁, …, Aᵤₙ  ⊢  Mᵥ : Aᵥ,       where d(v) = [u₁, …, uₙ].")
    p.para("Fix r ≥ 1. Ask whether every labelling solvable in Fω has a solution in "
           "Fᵣ with the same prescribed names and K. This guarantee holds if and only "
           "if every directed cycle contains a mark. An edge goes from u to v when "
           "u occurs in d(v). The test includes labellings with external inputs. A "
           "missed cycle can force any positive least order, even when the target "
           "drops all prescriptions.")
    p.heading("Comparison")
    p.para("Xuyang Peng proves same-term collapse allowing the entire context and "
           "result to change. He can use one ground name. Our earlier shape criterion "
           "also permits all leaf names to merge. We use his semantics to retain each "
           "name, even in different definitions that must produce the same marked type. "
           "System F has order zero. Order limits used constructors and kinds. The "
           "ambient context may contain unused higher kinds. The order of * is zero. "
           "That of i → j is max(ord(i)+1, ord(j)). Use Curry assignment with constructor "
           "β-conversion throughout.")
    p.refs([("One judgment", src("Sequent")), ("Criterion", src("Criterion")),
            ("Earlier shapes", BASE+"InterfaceCriterion.lean")])

    p = Sheet(pdf, 2, "Simple types", "Preserve the entire labelled tree", links)
    p.heading("Theorem 2. A uniform change at arrow children")
    p.para("A simple type here is a finite arrow tree over free ground variables in K. "
           "Let Vₖ(T) bind k fresh unused binary operator variables outside T. Put")
    p.math("Pₖ(α) = α,       Pₖ(A → B) = Vₖ(Pₖ(A)) → Vₖ(Pₖ(B)).", highlight=True)
    p.para("Prescribe an arbitrary simple type at each mark in Theorem 1. For every "
           "Fω-solvable labelling, ask for solutions in Fᵣ at all sufficiently large k "
           "with each prescribed S replaced by exactly Pₖ(S). The threshold may "
           "depend on the source solution. This guarantee holds if and only if every "
           "cycle meets a mark. Theorem 1 follows since Pₖ leaves atoms untouched.")
    p.para("For one arbitrary judgment at simple types in its context and result, the "
           "same transformation suffices throughout. For any finite collection of "
           "implementations with this common interface, use one k by taking the largest "
           "threshold. The translations of equal subtrees in corresponding positions "
           "agree even when they occur in unrelated judgments.")
    p.heading("Why the names really are different")
    p.para("For fixed k, a variable declared at Pₖ(S) can be used at Pₖ(T) in Fᵣ "
           "exactly when S = T. Neither translated type starts with a quantifier. "
           "Both are constructor normal. Peng’s variable inversion lemma says that "
           "a variable with such a declaration can acquire only a prefix of unused "
           "quantifiers, up to conversion. Here the prefix must be empty.")
    p.para("Now arrows are injective. Each Vₖ is injective too. Open the added "
           "binders at any closed binary constructor, one by one. Vacuity gives "
           "back the body. Induction on the two trees recovers S = T, including "
           "each variable name. The converse is the variable rule.")
    p.heading("Example")
    p.para("If S = α → β and T = β → α with distinct α,β, the unlabelled shapes "
           "agree. A variable at the new S still cannot be used at the new T, even "
           "after choosing an arbitrarily large common k.")
    p.heading("The limit")
    p.para("An internal unused quantifier is still syntax. These results give exact "
           "atomic assignments. For general simple types they leave open whether k "
           "can always be chosen zero.")
    p.refs([("Padding", src("Read")), ("Equality and implementations", src("Tests")),
            ("Variable inversion", PENG+"FomegaCollapse/RankPrefix.lean")])

    p = Sheet(pdf, 3, "Construction", "Give each name its own selector", links)
    p.para("We recall the pieces of Peng’s interpretation used here. At each type "
           "a value and a test give a finite observation tree. A tree uses one base b, "
           "arrows, binary selectors c(L,R) and blocks binding private selectors. "
           "A tree judgment holds if every sufficiently large uniform block length "
           "gives a typing in the binary calculus for every free selector assignment.")
    p.para("A coordinate change u renames free selectors or chooses projections. It "
           "acts recursively on trees. Write w for shifting old coordinates to the "
           "even positions, leaving the odds private. Write B(t) for a block around "
           "the shifted tree t·w. Its private slots are unused. Lifting u through "
           "this block acts on even positions by u and leaves the odds alone. Thus")
    p.math("B(t)·u = B(t·u).")
    p.heading("A different interpretation of the free variables")
    p.para("For each ground variable α choose its slot number c in K. Let its tree "
           "be L(α) = c(b,b). Give it singleton value and test spaces and the "
           "readout L(α)·u at coordinate change u. This is a valid formula. "
           "Naturality is composition of coordinate changes. Peng’s tree action "
           "provides a realizing code for this readout. Use his default interpretation "
           "for all other kinds. The free selector stays a variable until page 4.")
    p.para("Extend the tree assignment by L(A → D) = B(L(A)) → B(L(D)). For any "
           "value and test at a simple S, the observation at u is")
    p.math("B(L(S))·u.", highlight=True)
    p.para("At an atom, Peng’s observation inserts the block and uses the shifted "
           "readout. At an arrow the two child observations are independent of their "
           "values and tests by induction. Combine them under a new block and use "
           "the displayed action law. This proves the formula. Constructor β-conversion "
           "does not change the observation.")
    p.para("For a single judgment take any valid input values and any valid output "
           "test. Peng’s soundness theorem supplies a tree judgment. All simple "
           "types have the displayed observations at the identity.")
    p.refs([("Interpretation", src()), ("Action", PENG+"FomegaCollapse/Track.lean"),
            ("Observation", PENG+"FomegaCollapse/Observe.lean"), ("Soundness", PENG+"FomegaCollapse.lean")])

    p = Sheet(pdf, 4, "Proof of Theorem 2", "Restore the names simultaneously", links)
    p.heading("Get one tree per vertex")
    p.para("Ignore outgoing edges of marks only for sorting. If all cycles meet "
           "marks, the remaining graph is acyclic. In forward order choose a value "
           "at each vertex. A definition computes its value from the input values "
           "by Peng’s soundness theorem. Use a default for external or still unknown "
           "marked values. Changing the latter later cannot affect their observations.")
    p.para("In reverse order request one output test at each definition, using a "
           "default if needed. Soundness gives input tests and the tree judgment. "
           "Where several requests reach one producer, combine them by Peng’s join "
           "at its fixed value. Its joined tree specializes to each requested tree by "
           "the two projections. A variable at that tree therefore serves all the "
           "earlier uses, by context substitution. Marked trees already agree.")
    p.heading("Remove only the outer block at marks")
    p.para("Change each B(L(S)) at a mark to L(S). At an input the variable can "
           "regain the vacuous outer block by generalization. At an output open it "
           "by instantiation. Apply these rules to each judgment and take the largest "
           "of the finitely many thresholds for k. All original slots are retained.")
    p.para("Evaluate at any such k with a distinct free binary variable for each "
           "coordinate. In one first-order substitution send the variable c for α to the "
           "constant template returning α. Let b become ∀a.a. Unused coordinates "
           "can return that same type. Thus c(b,b) becomes α. Inside B(t) each "
           "private binder only shifts the old variables. Substitution commutes "
           "with this shift, so B(t) gives exactly Vₖ of the decoded t. By induction "
           "L(S) gives Pₖ(S). This last substitution uses full F₁.")
    p.heading("If a cycle misses the marks")
    p.para("For any j ≥ 0 put the body of Peng’s jth separating abstraction at one "
           "cycle vertex and variable relays at the others. Leave all other definitions "
           "absent. The closed order-(j+1) endotype works in K, with the prescribed "
           "types elsewhere. Conversely, cut along the relays in any solution to "
           "recover an endotype. Peng’s strict separation excludes every order ≤ j.")
    p.refs([("Two passes", BASE+"InterfaceFlow.lean"), ("Strip outside", src("Flow")),
            ("Restore", src("Read")), ("Cycle", src("Criterion"))])
    pdf.save()
    return stream.getvalue(), links


if __name__ == "__main__":
    render(compose, OUT, [TITLE, "Theorem 2", "A different interpretation", "outer block"])
