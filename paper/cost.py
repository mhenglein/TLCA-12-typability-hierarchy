"""A paper on explicit proofs and normalized height, with reproducible links."""
from io import BytesIO

from reportlab.pdfgen import canvas
from build import A4, PENG, ROOT
from networks import Sheet, render

TITLE = "The cost of lowering constructor order"
OUT = ROOT / "output/pdf/the-cost-of-lowering-order.pdf"
BASE = ("https://github.com/mhenglein/TLCA-12-typability-hierarchy/blob/"
        "f92c7e14661ed1de789ffcfef1943145e3608b72/bridge/TLCA12/")


class Page(Sheet):
    pages = 6


def src(unit=""):
    return BASE + "Cost" + unit + ".lean"


def peng(unit):
    return PENG + "FomegaCollapse/" + unit + ".lean"


def compose():
    stream, links = BytesIO(), []
    pdf = canvas.Canvas(stream, pagesize=A4, invariant=1, pageCompression=0, lang="en")
    pdf.setTitle(TITLE)
    pdf.setAuthor("TLCA 12 typability hierarchy project")
    pdf.setSubject("Lower bounds for all typings of a family with a single redex")
    pdf.setCreator("TLCA 12 · paper/cost.py")
    p = Page(pdf, 1, "Proof size", TITLE, links)
    p.para("Dropping one order can turn a quadratic typing proof into one of exponential size. "
           "Dropping two can cost a double exponential. This continues at every order, "
           "even with a free choice of all the new types.", lead=True)
    p.para("Use Curry assignment with constructor β-conversion. F₀ is System F. In Fᵣ the "
           "bound r applies to constructor orders, with ord(*) = 0 and ord(i → k) = "
           "max(ord(i) + 1, ord(k)). Fω has no such bound. Write E(0,m) = m and "
           "E(i+1,m) = 2 raised to E(i,m). All numerical parameters are natural numbers.")
    p.heading("Theorem 1. An exponential level per order lost")
    p.para("Fix target r ≥ 1 and source s > r. Set j = s − 1, n = 64(m+1) and k = n+2. "
           "There are closed terms W(j,n) of size 2n+8j+29 with exactly one redex, "
           "a closed type A and constants c,d such that for every m")
    p.math("Fₛ has a proof of W(j,n) : A → A of size k² + ck + d.",
           "Fᵣ has proofs, and every one has size > E(s−r,m).", highlight=True)
    p.para("The lower bound allows arbitrary well-formed contexts and result types. Size counts explicit proof trees as defined on page 2. In fact "
           "either a written type or kind is deep, or a proof path uses many quantifier "
           "rules. Constructor conversion certificates cost nothing.")
    p.heading("Theorem 2. Normal judgment height at order one")
    p.para("For the same fixed s ≥ 2 the source proofs need only bounded type height after "
           "normalization, independently of m. At order one the least possible maximum "
           "normal judgment height exceeds E(s,m). The two measures are different.")
    p.heading("What comes from earlier work")
    p.para("Xuyang Peng proved unrestricted collapse, strict endomorphism separation and "
           "a sharp double exponential for normal height at s = 2, r = 1 (Theorems 1.1–1.3). "
           "We use his terms and lemmas. We compare explicit proofs at every pair of "
           "positive orders and extend his normal height lower bound to every source order.")
    p.refs([("Proof size", src()), ("Height and term size", BASE+"Tower.lean"),
            ("Peng’s witness", peng("Witness"))])

    p = Page(pdf, 2, "Construction", "A short proof at the source order", links)
    p.para("Count one node per variable, application and abstraction. Let num(k) = λh x. hᵏ x, "
           "where hᵏ denotes k nested calls. Put K = λx y. x, D = λf x. f (f x), "
           "S(f) = λx. f (f x) with x fresh, a₀ = K and aᵢ = D for i > 0. Define")
    p.math("t₀(f) = f,       tᵢ₊₁(f) = tᵢ(f aᵢ),",
           "Mⱼ = λz f u. u (z aⱼ) (z (S(f))) (tⱼ(f)),",
           "W(j,n) = num(n+2) Mⱼ.")
    p.para("Both operands are closed and β-normal. For j > 0 the tail adds j−1 copies "
           "of D and one K, each with an application. Thus Mⱼ has 8j+21 nodes, also "
           "at j = 0 by direct count. The numeral has 2k+3 nodes. Peng gives an "
           "Fⱼ₊₁ proof of Mⱼ : A → A for fixed closed A. Iterate at this one type. "
           "His collapse theorem gives an order-one proof of W, hence one at every r ≥ 1.")
    p.heading("The explicit measure")
    p.para("Use variable, application, abstraction, universal introduction and elimination, "
           "and conversion. Count each sequent’s two contexts, subject, result and one rule "
           "tag. Count all syntax nodes, including kind annotations on constructor lambdas "
           "and quantifiers. Each index costs one. Add the raw constructor argument at "
           "each elimination. Sum over the tree, with no charge for proving conversion. "
           "This sum is the final numerical index of the relation Written in Lean.")
    p.para("Write X,Y for the line costs of x : A and h : A → A in the numeral body. "
           "The ith application has line cost X+2i. The body costs k²+k(X+Y+1)+X. "
           "Each of the two abstractions and the last application adds its cost at k = 0 "
           "plus 2k. Add the fixed proof of Mⱼ once. This gives the claimed quadratic.")
    p.heading("Two smaller quantities")
    p.para("Let q bound the number of universal rules on any path. Let H bound the raw "
           "depth of every application domain and instantiating constructor, and one plus "
           "the number of arrows on the right spine of each generalized kind. Raw depth is zero for a variable "
           "and one plus maximum child depth otherwise, ignoring kind annotations. "
           "Each proof has such bounds, both at most its size. The source can keep both constant.")
    p.refs([("Counting", src("Written")), ("Quadratic sum", src()),
            ("Budgets", src("Proof")), ("Fixed iteration", src("Gap"))])

    p = Page(pdf, 3, "Proof of Theorem 1", "Delay the type substitutions", links)
    p.para("Reducing every type after each call would lose control of its depth. We keep "
           "the substitutions in ordinary, unreduced syntax and expose just the domains "
           "needed by the next call.", lead=True)
    p.heading("Depth bookkeeping")
    p.para("A simultaneous constructor substitution of depth d has every image of raw "
           "depth at most d. It adds at most d to the depth of any expression. Under a "
           "binder its lift still satisfies the bound. So depths add under composition. "
           "Applied to a proof with bounds H,q it gives bounds H+d,q by the six rules. "
           "All substitutions respect kinds and the bound r on constructor order.")
    p.para("Write G(q,H) = (q+1)H. Two operations suffice for a fixed part of the term. "
           "First, recover premises of an application with bounds G(q,H), q when its "
           "result can be forgotten. Peel off conversion and elimination. Close each "
           "generalization by the constant constructor returning ∀a.a, with as many "
           "lambdas as its kind requires. Each costs at most H and there are at most q.")
    p.para("Second, expose a lambda as a prefix of universals followed by an arrow, up "
           "to conversion. Start at introduction and read the proof towards the conclusion. "
           "Generalization adds a binder. Elimination consumes a binder and substitutes its "
           "argument throughout the remaining prefix and body proof, adding at most H. "
           "Confluence separates arrows from universals and makes both injective. The "
           "body now has bounds G(q,H), q with prefix variables fresh. If the prefix "
           "must be closed, one more application of G suffices.")
    p.heading("Expose the numeral once")
    p.para("Recover the two operands of W, then expose the two numeral lambdas. The "
           "first has an arrow type, so its prefix is empty. Close the second prefix. "
           "These four operations give B = G(q,·)⁴(H). Wherever h was looked up in "
           "hᵏ x, insert the operand proof of Mⱼ at its declared type, using conversion "
           "and weakening as needed. The body contains only variables and applications. "
           "A path visits at most one insertion, even under universal rules. Thus")
    p.math("Mⱼᵏ x   has bounds   B, Q   where   Q = 2q.", highlight=True)
    p.refs([("Substitution", src("Proof")), ("Inversion", src("View")),
            ("Numeral", src("Numeral"))])

    p = Page(pdf, 4, "Proof of Theorem 1", "What one call passes to the next", links)
    p.para("Call P an origin of T at cost d if, after a possibly empty prefix of "
           "universals, T is an arrow whose domain is Pσ up to conversion. The images "
           "of σ have depth at most d. P may live in another kind context. The images "
           "may mention the prefix variables.")
    p.heading("A split that keeps the same B and Q")
    p.para("Given a proof of F X : T, follow it back to the application rule. Keep the "
           "generalized variables fresh and retain both premises F : U → V and X : U "
           "with their original bounds B,Q. An origin of V at cost d is an origin of T "
           "at cost d+QB. Indeed, going forward, generalization adds a prefix binder, "
           "conversion changes no origin, and elimination opens one binder by a "
           "substitution of depth at most B. The same argument tracks an origin from "
           "a variable declaration to any of its uses. This is why the bound on the "
           "argument proof need never increase down the iteration.")
    p.heading("Three pieces from F = Mⱼ")
    p.para("Expose z at domain U up to conversion. Expose f under fresh variables, at "
           "type T′. This T′ is an origin of V at cost zero. Expose u and close its "
           "prefix. Recover the three applications headed by u. These steps take at "
           "most seven uses of G(Q,·). Write")
    p.math("P₀ = G(Q,·)⁷(B),       L = QB + Q G(Q,P₀).")
    p.para("The last argument gives f : T′ ⊢ tⱼ(f) : C with depth(C) ≤ P₀, since C "
           "is a charged application domain. The two other arguments are calls of z. "
           "Suppose P is an origin of U at cost QB. Recover each call’s premises at "
           "bound G(Q,P₀). Track that origin through z to its arrow type at the call. "
           "The cost is now at most L. Arrow injectivity identifies the argument "
           "domain, so for possibly different substitutions of depth at most L we have")
    p.math("⊢ aⱼ : Pσ,             f : T′ ⊢ S(f) : Pτ.", highlight=True)
    p.para("Delete unused assumptions in all three judgments. This uses ordinary "
           "strengthening since the displayed terms have no other free variables.")
    p.refs([("Origins and split", src("Domain")), ("One call", src("Link")),
            ("Repeated calls", src("Repeat"))])

    p = Page(pdf, 5, "Proof of Theorem 1", "One final comparison", links)
    p.heading("Extract a long computation from a short proof")
    p.para("From a+1 nested calls obtain an origin P of their result at cost QB and "
           "a typing of tⱼ(Sᵃ(f)) under f : P at a type C of depth at most P₀+aL. "
           "For one call use its last argument, with the origin supplied by the split. "
           "For the induction step split the outer call and apply the hypothesis to "
           "its argument. Its origin now serves as the P on page 4. Apply τ throughout "
           "the inner typing and substitute S(f) for its variable. This adds one "
           "squaring and at most L to depth(C). The outer call gives the new origin.")
    p.para("Use this with a = n on the inner n+1 calls. For the last call use σ "
           "and aⱼ instead of τ and S(f). We get a closed term with a result type C")
    p.math("⊢ tⱼ(Sⁿ(aⱼ)) : C,         depth(C) ≤ P₀ + (n+1)L.")
    p.para("Peng’s chain reduction gives E(j+1,n)+1 leading lambdas. Subject reduction "
           "preserves C. His leading-lambda and constructor bounds limit this count to "
           "E(r,depth(C)). With g = s−r, we have E(s,n) = E(r,E(g,n)). Monotonicity "
           "therefore gives the strict lower bound below.")
    p.math("E(g,n) < P₀ + (n+1)L ≤ (n+2)b¹⁵", highlight=True)
    p.para("Here b ≥ max(H,2q+1,2). Each application of G multiplies by at most b. "
           "Thus B ≤ b⁵, P₀ ≤ b¹² and L ≤ 2b¹⁴ ≤ b¹⁵.")
    p.heading("Remove the polynomial loss")
    p.para("Suppose H,q ≤ E(g,m). Put z = E(g−1,m) and b = 2^(z+2). Then m ≤ z, "
           "n+2 ≤ 2^(7+z), and (n+2)b¹⁵ ≤ 2^(7+z+15(z+2)). This exponent is at most "
           "64(z+1) ≤ E(g−1,n), a contradiction. The last inequality follows by induction "
           "on g−1 from 64(2^x+1) ≤ 2^(7+x) ≤ 2^(64(x+1)) for x ≥ 0. This proves "
           "Theorem 1, including the stronger bound on the two smaller quantities.")
    p.heading("What grows")
    p.para("At fixed target order, the number of exponential levels in this lower "
           "bound is unbounded as the source order varies. For example, at s = 4, r = 2 "
           "the bound is 2^(2^m). This is a lower bound on the cheapest target proof. "
           "We do not know a matching general upper bound for translation.")
    p.refs([("Extraction", src("Repeat")), ("Arithmetic", src("Gap")),
            ("Leading lambdas", peng("RankInversion")), ("Bound", peng("SpineStep"))])

    p = Page(pdf, 6, "Proof of Theorem 2", "When the types are already normal", links)
    p.para("Let h bound the normal height of each judgment’s result type. Normalize "
           "constructor redexes and count a variable head with its list of arguments "
           "as one node above its children. Leaves have height one. Arrows and universals "
           "add one. Source iteration uses only a fixed set of types.")
    p.heading("Use Peng’s order-one inversion lemmas")
    p.para("At order one Peng’s saturated presentation gives exactly the same attainable "
           "bounds. Types there are trees with fully applied heads. A substitution uses "
           "trees with holes. Trimming the images at height D ≥ 2 leaves every substituted "
           "type of height at most D unchanged. Using such images multiplies height by "
           "at most D. This lets us charge the visible result of an instantiation even "
           "when the original substitution is very large.")
    p.para("Invert W’s application and the numeral’s first lambda. The arrow forces "
           "h ≥ 2. Trimming at h gives a body proof bounded by h². Open the second "
           "lambda with its result forgotten. Split the k calls as on page 4, keeping "
           "h² and tracking arrow domains through universal prefixes, now requiring only "
           "some finite bound on the substitutions relating the domains.")
    p.para("At each use of the iteration variable, trace its arrow back to the original "
           "proof of Mⱼ at height h. For z, then f, use Peng’s bounded inversion with "
           "both visible endpoint heights at most h². Each costs a factor h². Thus "
           "the three pieces on page 4 are available at height h⁵. In the two calls "
           "to z, trim the domain substitution at h⁵ since the argument type already "
           "fits. Repeating the induction on page 5 now multiplies the result bound "
           "by h⁵ per call. Peng’s chain height lemma gives")
    p.math("E(j+1,n) + 2 ≤ h^(5(n+2)).", highlight=True)
    p.para("For j ≥ 1 put z = E(j−1,m). Then 5(n+2) ≤ 2^(9+z) and 2z+9 ≤ E(j−1,n) "
           "by the scaling inequality on page 5. So E(j,m)·5(n+2) ≤ E(j,n). "
           "Consequently h > E(j+1,m). Existence and well-ordering give the least bound. "
           "We leave matching upper bounds for j > 1 and other proof encodings open.")
    p.refs([("Height proof", BASE+"Tower.lean"), ("Inversion", peng("QuantInv")),
            ("Domain trimming", peng("LowerFocus")), ("Chain", peng("ChainHeight"))])
    pdf.save()
    return stream.getvalue(), links


if __name__ == "__main__":
    render(compose, OUT, [TITLE, "The explicit measure", "Depth bookkeeping",
                          "Three pieces", "Remove the polynomial", "order-one inversion"])
