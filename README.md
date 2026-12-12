# TLCA 12 · The Fω typability hierarchy

**TLCA #12 has a positive answer.** Every pure λ-term that has an Fω typing also has an F₁ typing. This includes open terms. The term stays exactly the same, down to every variable index and unreduced application. The assumption types and result type can change.

[Xuyang Peng, Theorem 1.1](https://hexagonmath.org/pdf/2612.01358v1#page=1) gives the mathematical proof. This repository connects [Peng’s pinned Lean development](https://github.com/Galuisss/fomega-typability-lean/tree/2225cccf2680b0c17fd527a4fefc0938a7318b00) to our original definitions and checks the comparison in both Lean and Nanoda.

[Original question](https://tlca.di.unito.it/opltlca/opltlcasu19.html) · [Main theorem](bridge/TLCA12.lean) · [Proof guide](bridge/README.md) · [Independent review](reviews/2026-12-12-collapse-bridge.md)

## How can two calls share a declaration?

Suppose one use needs `A → A` and another needs `B → B`. Give the variable one type, `∀c. (c A B) → (c A B)`. Choosing the first projection at one call gives A on both sides. Choosing the second at the other gives B. The arrow is visible before either choice. Peng shows how to combine the uses even when they request different higher-order constructors under a quantifier. [How the example generalizes](sources/peng26.md).

## Verify the answer

Use Python 3.11 or later, Git and Lean 4.36.0. From the repository root run

```sh
python3 bridge/check.py
```

The [comparison](research/claims/C258.md) preserves the number of term declarations. It also gives a derivation using only [saturated binary choices](research/claims/C259.md). Add `--consequences` to replay the earlier reductions, including [the two types in #224](research/questions/Q224.md). The separate 4.33.1 codebase and its GitHub audit do not include this command.

The original [1993 restriction](sources/ghr93.md) remains unavailable. It is independent of this proof. The question of a particular [finite specialization algorithm](research/questions/Q004.md) is stronger than asking whether a typing exists.

<details>
<summary>Earlier research and the questions it motivated, before the general proof</summary>

The following entries record the earlier search as of [8df1adad](https://github.com/mhenglein/TLCA-12-typability-hierarchy/tree/8df1adad54c90c46538c40ad39ec256cd62cbf3c). References to a possible separator or an open collapse question describe that stage of the work. [C258](research/claims/C258.md) now rules out every separator.

We isolated the first call that might fail in the [last identity test](research/claims/C246.md). Write I = λx.x and v = λr s t.m. If every use of s and t takes at most **three arguments**, Lean proves that v v I I has an F₁ typing. With s taking none and t taking exactly **four**, the universal question already covers all of TLCA #12. [Why the fourth argument matters](research/claims/C248.md)

**Two uses of a projection suffice.** Let K = λa b.a, which returns its first input. In q = λr.r p I (λx.r x), r occurs twice. Supplying K gives q K, which reduces to p K. Lean also proves the reverse typing step, so the two calls have exactly the same F₁ judgments. [Two uses](research/claims/C250.md) · [What one use would require](research/claims/C251.md) · [Independent checks](reviews/2026-12-12-threeuses.md)

**One way to force an exact type fails in F₁.** In System F a surrounding term can test whether a program can be typed with x declared at A → A for a fresh type variable A. In F₁ that same test accepts λz w.x z w. The second application would be impossible at the required declaration. [Counterexample](research/claims/C252.md) · [Every universal binder used](research/claims/C253.md) · [Why adding constant functions fails](research/claims/C254.md) · [Independent checks](reviews/2026-12-12-fresh-atom.md)

**What works so far.** A closed normal function with Fω type ∀X.X → T still [accepts every F₁ argument](research/claims/C244.md), even itself. Its result type may change. [Two projections](research/claims/C243.md) expose the applications where the result matters. [The order of the arguments matters too](research/claims/C245.md). [Independent checks](reviews/2026-12-12-components.md)

Lean has reduced the full question to two types for one closed normal term. Take any L = λx.x b c with a single use of x and [one fixed Fω type](research/claims/C242.md). Can we always give L both R and R → S in F₁? We may choose both types. That would type L L. This works because every call p K needed for [the earlier reduction](research/claims/C053.md) can be recovered from such a self-application. [Why this suffices](research/claims/C242.md) · [Lean equivalence](formal/FrontierResearch/Lowering/LiveCollapse.lean) · [Open question](research/questions/Q224.md)

If any counterexample exists, one reaches the identity function I in exactly two β-steps. It can even have the Fω type ∀X.X → X. One step is impossible for a critical counterexample, where all proper parts and all immediate reductions already have F₁ typings. [One-step theorem](research/claims/C202.md) · [Two-step equivalence](research/claims/C204.md)

```text
(λx.(λ_.I) b) u   →   (λ_.I) (b[u/x])   →   I
```

The program discards the computation b[u/x]. The type checker still has to check b using one declaration of x that u can supply. We can [reduce any failure](research/claims/C203.md) to a single critical call (λx.b) u. We asked whether **some** typing of b[u/x] always lets all copies of u share a declaration. A conflict in one typing can disappear in another. [Exact criterion](research/claims/C144.md) · [Example](research/claims/C146.md)

**Every two-step path from a critical counterexample to normal form must erase an argument.** If both calls use their arguments, the original term already types in F₁. The key is that one non-erasing step can finish only when exactly one redex remains. Duplicating an argument that contains a redex would leave at least two. [Two-step proof](research/claims/C206.md) · [Why erasure matters](research/claims/C207.md)

**One type can serve a whole round of new calls.** Start with a normal body and a normal operand. If substitution creates calls that finish in one non-erasing parallel round, we can compute the shared declaration from the operand alone. For a lambda, substitute I for its parameter and check whether this creates a redex. [The identity test](research/claims/C205.md)

**Reaching full normal form in two non-erasing parallel rounds gives an F₁ typing.** The first round can copy an unfinished function. Before any of these copies is applied in the final round, each must develop to the same normal function. That lets us type the original function once for all its uses. The proof allows open terms and needs no Fω assumption. [Two-round theorem](research/claims/C208.md)

**The normal form tells us which type to give the original term.** This works for any two non-erasing parallel rounds, even if the first round hides a lambda. For example Δ (λz.I z) and (I I) I both reach I. Both can receive ∀X.X → X. We can also choose the final result type before copying an operand. [Endpoint rule](research/claims/C224.md) · [Why the result quantifier goes outside](research/claims/C226.md)

**One declaration can handle a whole list and itself.** In (λd.h (d m) (d (d n)) (d d)) U, all five occurrences of d share a type. The list and depths can vary. Let U be a normal lambda using its parameter, h a free variable and the external inputs able to normalize in two rounds. Any three-round path for this program suffices to type the unreduced program in F₁. The self-call can be absent or repeated. [Full statement](research/claims/C225.md) · [Exact schedule test](research/claims/C222.md) · [Self-call construction](research/claims/C221.md) · [Lean client](reviews/2026-12-12-pair-exact.lean)

**Three non-erasing rounds give a separate question.** Write Δ = λx.x x. If Δ a reaches normal form in three rounds and a can finish in two, [the original self-call has an F₁ typing](research/claims/C237.md). Allowing a to need all three rounds already includes [every three-round program](research/claims/C238.md). If a a has a typing, a failure at Δ a must rule out [every shared pair](research/claims/C239.md). In a [checked example](research/claims/C240.md) changing just the result type repairs a conflict. [Next test](research/questions/Q225.md) · [Independent checks](reviews/2026-12-12-live.md)

[The prescribed endpoint question](research/questions/Q203.md) and [the question about any F₁ typing](research/questions/Q186.md) both reduce to [one duplicated call](research/claims/C232.md). For the latter, [a minimal failure](research/claims/C233.md) would already have typable proper parts and immediate reducts.

[One schedule tests any round bound](research/claims/C227.md) · [Why all orders terminate](research/claims/C228.md) · [What closed programs tell us](research/claims/C229.md) · [A failed shortcut](research/claims/C231.md) · [Recheck the reductions](reviews/2026-12-12-three.md)

**One β-step to normal form gives an exact test.** If (λx.b) v occurs anywhere in a program and contracting it makes the whole program normal, the original program has an F₁ typing exactly when v does. This includes an unused v that refers to a surrounding parameter. Every immediate reduct of a critical term must therefore still contain a redex. [Proof](research/claims/C202.md)

**Which β-steps could matter?** A critical term cannot contain a redex with a variable argument. At an innermost redex (λx.b) v, either b duplicates a lambda or v calls a variable bound by a surrounding lambda. For example, under λy, the operand λz.y z calls y while λz.z y just passes y. Both remaining cases can still have F₁ typings. [Proof and exact scope](research/claims/C200.md) · [Lean examples](reviews/2026-12-12-live-inputs-steps.lean)

**A closed input needs no more than one binder if it is β-normal.** The open question for arbitrary closed inputs already reduces to λy.(λz.z P K y) I with P closed and normal. This is a test for the input types of one term N. [Normal inputs](research/claims/C195.md) · [One-redex reduction](research/claims/C196.md) · [Remaining case](research/questions/Q166.md)

**One higher-order binder can do the work of two first-order binders.** Consider λy.k y with k expecting ∀A B.A→B. For this lambda to fit the input shape of the test term N, its two matching lists each need at least two first-order binders. One order-two binder in each list suffices for that shape. The same lambda already works in F₁ with two. Changing k can remove the constraint altogether. [Proof](research/claims/C190.md) · [Lean examples](reviews/2026-12-11-probe-width.lean) · [Can a closed argument force two?](research/questions/Q166.md)

**A program can reduce to a free head and still have incompatible types.** Lean checks a term N with two F₁ types, P and Q. Separate copies in `h N N` can take P and Q. In `(λx.h x x) N`, both copies must use one declaration of x. Even Fω cannot supply P and Q that way. If h accepts P twice, the same original term works in F₁. [Worked example](research/claims/C176.md)

**The obstruction for N is now exact.** Every type of N has two internal lists of quantifiers that match in length, order and kind. Any finite collection of closed F₁ types of N shares one declaration precisely when their lists agree. This works in both Fω and F₁. [Criterion](research/claims/C181.md) · [Higher-order example](reviews/2026-12-11-probe-sharing.lean)

**Applying N can remove the conflict.** In `(λx.x (λy.x I)) N I`, the reduct has a typing with incompatible requests. Lean restores the same result on the original term by retyping the arguments. This works for arbitrary nesting when every use takes a literal lambda or passes the variable directly to a free head. [Restoration theorem](research/claims/C186.md) · [Next test](research/questions/Q162.md)

**A smallest counterexample cannot end in an argument headed by a free variable.** For example, any F₁-typable function accepts an independently typable argument `h a b`. Put both typings in one context, expose an arrow in the function's type, and use h to supply the required input. The same test covers some arguments that compute a free head. [Theorem](research/claims/C161.md) · [Computed operands and counterexample](research/questions/Q139.md)

Two locally bound functions can also receive the same operand without forcing different declarations. In `(λx.λh.λj.h x (j x)) I`, opening h and j removes both demands. More generally, opening k unapplied parameters removes exactly k constructors from any putative counterexample while preserving the separation. [Opening theorem and scope](research/claims/C160.md)

**Every possible counterexample has a critical call that uses its operand at least twice outside direct arguments to free functions.** In `λk.h x (k x)`, only the x passed to the local function k counts. With at most one such use, an F₁ typing of the reduct and an F₁ typing of the operand always give the original term an F₁ typing. This holds even for an open operand. [General theorem](research/claims/C158.md) · [Checked examples](reviews/2026-12-11-free-argument-demands.lean)

**When the operand is the identity, two of its uses must be bare and outside those free argument positions.** In `λk.h x (k x) (x I)`, h is free. The first x can take a new type from h. The last x acts on I. Only the x passed to k constrains the shared declaration, so the original term keeps its F₁ result. The next question is whether two remaining bare uses can always be made compatible. [Exact criterion and worked example](research/claims/C159.md) · [Two-bare question](research/questions/Q132.md)

**In a critical call supplied by K = λv.λw.v, at least two occurrences of the parameter receive zero or one argument.** Only bare and one-argument occurrences remain in the common-declaration test. Lean checks both children of every full call, including a genuine type instantiation between its two arguments. [Exact theorem and example](research/claims/C163.md) · [Remaining mixed case](research/questions/Q121.md)

A consumer with two prescribed input types can force incompatible uses of I. Even after closing the term with two lambdas, one change to the consumer's input type gives an F₁ typing. The very same closed function inhabits both consumer types. [Fixed-domain example](research/claims/C152.md) · [Closed originals and reducts](reviews/2026-12-11-two-bare-control.lean)

A second exclusion covers every term that reaches full β-normal form in one non-erasing parallel round. The 1993 authors announced a restricted lowering theorem. Its exact occurrence condition and its coverage of #4 remain unverified. [Parallel check](research/claims/C147.md) · [1993 source audit](sources/ghr93.md)

The proof establishes strong normalization for this repository’s full Curry-style Fω. It also settles which closed terms inhabit ∀Y.Y C→Y D. A separate result gives both suppliers of a two-call program shared F₁ declarations from checks on their source proofs. [Term normalization](research/claims/C139.md) · [Closed inhabitation](research/claims/C140.md) · [Two actual calls](research/claims/C142.md) · [Checking discarded code](research/claims/C141.md)

For one higher-order H, the Lean check allows any finite list of closed monomorphic inputs and every constant input λZ.X. When the supplier’s derivation passes, one F₁ declaration works before X or any caller is known. Calls through a shared variable can now pass through types with no F₁ representative. The checked examples retain the original raw program. [Finite interface](research/claims/C133.md) · [Two-call program](research/claims/C134.md) · [Shared lookups](research/claims/C135.md)

A computed call can also lower when single-use reductions expose a shared variable. A proof at one fresh type covers some duplicating computations. Extending that guarantee to every erasing wrapper would settle the full conjecture. [Computed calls](research/claims/C136.md) · [Exact boundary](research/claims/C137.md) · [Two calls on f x](research/claims/C138.md)

Earlier results cover a finite table of closed unary inputs and a separate method that checks only the supplier’s result. [Finite observations](research/claims/C127.md) · [Result recovery](research/claims/C128.md)

For every source in the binary two-probe class, one F₁ declaration types the unchanged term λf.λx.f x and serves all its actual first-order callers. It also works inside an entire unreduced program when higher-order steps in the client are confined to lookups of that declaration. A checked program makes two incompatible requests of it. [Whole-program theorem and example](research/claims/C125.md) [Exact theorem](research/claims/C121.md) · [Lean proof](formal/FrontierResearch/Lowering/BinaryLowering.lean)

The proof gives one first-order description for a finite family of type functions taking proper types as inputs. It handles functions of different arities and preserves and reflects equality of results. [Finite presentation](research/claims/C120.md)

What happens when the input is itself a type function F? If the source calls F on a bound type X, keeping X in scope works even for nested calls such as F(F X). If the source instead passes F itself to a free higher-order K, one expression built from fixed operations on proper types cannot even return K I and K D at the unary identity and duplicator. Retyping the same term may still change its shared declaration. [Binder construction](research/claims/C123.md) · [Two-input obstruction](research/claims/C124.md) · [Open question](research/questions/Q004.md)

For one fixed source declaration of λf.λx.f x, a single F₁ declaration serves an infinite family of callers. For every positive m, some caller needs exactly m stored type observations to reconstruct the higher-order calculation. The proof gives the same raw term the type each caller requests. [Shared declaration and genuine calls](research/claims/C113.md) · [Exact lower bound](research/claims/C112.md) · [Repeated targets and the third test](research/claims/C114.md)

A higher-order type function that gives equal outputs on two distinct closed monomorphic unary inputs must give equal outputs everywhere. This rules out selective collisions on the inputs in issue #4. For unrestricted term typability, the needed declarations now follow from [C258](research/claims/C258.md). [Rigidity proof](research/claims/C111.md) · [General question](research/questions/Q004.md)

For the raw application E = λf.λx.f x, let f and x each choose a separate unary type function. If their choices match at two different outputs, one function factors through the other on every proper input. For the two-probe interface, three fixed F₁ declarations suffice. The original typing chooses one before any caller is known. The examples include two incomparable calls in one unreduced closed program. [Why the functions must be related](research/claims/C107.md) · [Exact source class](research/claims/C108.md) · [Two-call program](research/claims/C109.md)

A variable can keep its original declaration for every use without higher-order instantiation exactly when the consecutive outer binders of its normalized type all have kind of order at most one. This also gives a source-proof test for computed calls to a shared local function. [Exact criterion](research/claims/C076.md) · [Closed two-call example](research/claims/C077.md)

For any variable with a first-order declaration, Fω and F₁ agree on every exact first-order result. The same holds for the identity and closed application trees of identities. [Exact endpoint theorems](research/claims/C075.md) · [Proof handoff](notes/2026-12-10-exact-lookup.md) · [1993 source audit](sources/ghr93.md)

There is also a construction for any closed β-normal supplier whose type passes a simple test. Open the leading quantifiers of its normalized type and follow the arrows. If every leaf starts with a variable, give each distinct leaf a fresh type variable. This determines one F₁ declaration before looking at the clients. Each variable use can still obtain its exact first-order result. [Construction and its limits](research/claims/C080.md) · [Two calls observe the same leaves differently](formal/FrontierResearch/Lowering/OpenObservationExamples.lean)

If collapse fails, a smallest counterexample has no redex using its parameter once and no erasing redex with a closed operand. Yet a single closed redex with two uses, `(λz.((z z) p) K) I`, already tests the full question as p varies. I is the identity and K is the first projection. With zero uses of z and a normal body b, every (λz.b) I is F₁-typable. [Why reductions preserve the typing](research/claims/C070.md) · [Smallest-counterexample theorem](research/claims/C072.md) · [Sharp boundary](research/claims/C073.md)

Let U = ∀T.T→T, the polymorphic type of the identity I. For a normal term λr.r s, exact retyping at U→U always succeeds when s is independent of r. In fact the source typing forces s to be I. With two arguments, a fixed family λr.r p K already tests the full open problem. The guarded function p encodes the input program, and K is the first projection. Each test is closed and normal, uses r once, and has exactly one unused binder. [The sharp one- and two-argument result](research/claims/C063.md) · [Checked Lean proof](formal/FrontierResearch/Lowering/IdentityOperator.lean)

A variable given U = ∀X.X→X can supply a type P exactly when removing the leading quantifiers from P’s normal form leaves an arrow B→B. If a variable given a type of the identity serves A→A for a type variable A, every lookup of that declaration passes this test. Suppose a body’s higher-order instantiations all occur at variables given U in its replacement context, and their original declarations pass the test. The body then has an F₁ typing. This also gives an F₁ typing to the original application (λz.body) I when z is such a variable. [Exact test](research/claims/C069.md) · [Why one call suffices](research/claims/C066.md) · [Whole-program theorem and example](research/claims/C068.md)

An earlier family at W→W, for W = ∀A B.A→B→A, has every binder used. For operators with one saturated use of the projection, the discarded argument can always be retyped if it is normal. The selected computation must keep its exact atomic result. Lean proves this for arbitrarily many variable arguments. It also proves it for compound arguments whenever each lambda in the selected computation uses its parameter exactly once. If repeated uses are allowed and all binders must be used, fixing the argument list to the single identity I still tests the whole non-erasing question in this context. [Fixed operand](research/claims/C062.md) · [Earlier full-problem family](research/claims/C053.md) · [Splicing](research/claims/C056.md) · [Variable arguments](research/claims/C059.md) · [Linear compound terms](research/claims/C061.md) · [Remaining question](research/questions/Q056.md)

Lean proves an exact reformulation. A term is F₁-typable if and only if it has an Fω proof whose type instantiations all use first-order kinds. Everything else in that proof may use higher kinds. The open question is whether every Fω-typable term has such a proof. A higher-order instantiation can also be removed when the proof just introduced that quantifier, even across constructor conversions. [First-order theorem](research/claims/C022.md) · [Source proof rewrite](research/claims/C024.md)

For any finite family of distinct closed monomorphic unary inputs, a closed producer accepts independent proper types after its Fω proof is translated. The program may contain redexes. The order of the final observer stays four. An open variable with its original declaration obeys a stricter condition. [Finite-family theorem](research/claims/C050.md) · [Two-input example](research/claims/C046.md) · [Open-variable obstruction](research/claims/C045.md)

A second equivalent test asks for some F₁ typing of a program with one redex and one unused binder. The redex supplies K = λx.λy.x to a closed normal operator, and the unused binder is K’s second argument. [Construction](research/claims/C051.md) · [Earlier test with the identity](research/claims/C048.md)

A finite list of type observations has an exact limit. A closed type function can recover G B from G A₁,…,G Aₙ for every closed unary G exactly when B is already in the list up to β-conversion. Every finite list misses a type inhabited by the identity. A lowering procedure can still choose observations from the source proof. [Finite observation theorem](research/claims/C038.md)

**Every Church numeral pair from TLCA #5 fits F₁.** Lean checks the same unreduced term `(Nₘ Nₙ) K` for all natural numbers `m,n`, including zero. Its result has exactly `n^m` extra arguments of one fixed type. [Read the proof](research/claims/C001.md) · [Open the Lean theorem](formal/FrontierResearch/Problem5/F1/Q010.lean) · [Read the independent review](reviews/2026-12-08-first-order.md)

TLCA #12 asks whether **every** pure lambda term typable in Fω is also typable in F₁. F₁ lets type constructors take types as arguments. Fω also lets them take other constructors. The numeral proof works because each step needs only a unary constructor: even `λa. fⁿ(a)` takes an ordinary type as its input. The general answer is now [C258](research/claims/C258.md). [Original problem](https://tlca.di.unito.it/opltlca/opltlcasu19.html) · [Precise statement](research/problem.md)

</details>

## Find the evidence

- [Formal definitions and proof map](formal/README.md) covers the restricted rules, their inclusion into Fω, and the proof for arbitrary numerals.
- [Literature guide](sources/literature.md) explains the original F₁ rules, Urzyczyn's 1991 observation about 22K, the 1993 partial result, and the disputed 1997 proof. [BibTeX](sources/references.bib) · [Search log](sources/search-log.md)
- [Current work](STATE.md) links each open hypothesis to a GitHub issue with its own first test. [Research index](research/INDEX.md) · [Contribution guide](CONTRIBUTING.md)

## Replay the earlier research

For the original library, use Python 3.11 or later and Lean 4.33.1. Run from the repository root.

```sh
python3 scripts/check_formal.py
python3 scripts/check.py
```

For a fresh-clone check with a receipt, supply a new output directory outside the checkout:

```sh
python3 scripts/reproduce.py --formal --output /tmp/tlca12-reproduction
```

The [reproduction guide](docs/reproduction.md) explains the receipt. This project started from the [frontier research template](https://github.com/mhenglein/frontier-research-template).
