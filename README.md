# TLCA 12 · The Fω typability hierarchy

**TLCA #12 remains open.** We can now decide exactly when a variable can keep its declaration for every use without higher-order type instantiation. Normalize its type and inspect the consecutive outer universal binders. Each must have kind of order at most one. Higher-order types below an arrow can stay. This also gives a checked source-proof test for computed calls, including two uses of the same locally bound function. The open step is choosing a different declaration that fits both the supplied value and all its callers when the fixed declaration fails. [Exact criterion](research/claims/C076.md) · [Closed two-call example](research/claims/C077.md)

For any variable with a first-order declaration, Fω and F₁ agree on every exact first-order result. The same holds for the identity and closed application trees of identities. [Exact endpoint theorems](research/claims/C075.md) · [Proof handoff](notes/2026-12-10-exact-lookup.md) · [1993 source audit](sources/ghr93.md)

A supplier can also change its declaration once for every first-order client. This works for the identity at one observed input, even with two incomparable client types. It also works for any closed β-normal supplier at finitely many distinct closed monomorphic unary inputs in an arrow-and-variable template. One checked client observes both α and α→α and keeps its exact result in F₁. [One-input proof](research/claims/C078.md) · [Finite-input proof and example](research/claims/C079.md) · [Open two-client problem](research/questions/Q075.md)

If collapse fails, a smallest counterexample has no redex using its parameter once and no erasing redex with a closed operand. Yet a single closed redex with two uses, `(λz.((z z) p) K) I`, already tests the full question as p varies. I is the identity and K is the first projection. With zero uses of z and a normal body b, every (λz.b) I is F₁-typable. [Why reductions preserve the typing](research/claims/C070.md) · [Smallest-counterexample theorem](research/claims/C072.md) · [Sharp boundary](research/claims/C073.md)

Let U = ∀T.T→T, the polymorphic type of the identity I. For a normal term λr.r s, exact retyping at U→U always succeeds when s is independent of r. In fact the source typing forces s to be I. With two arguments, a fixed family λr.r p K already tests the full open problem. The guarded function p encodes the input program, and K is the first projection. Each test is closed and normal, uses r once, and has exactly one unused binder. [The sharp one- and two-argument result](research/claims/C063.md) · [Checked Lean proof](formal/FrontierResearch/Lowering/IdentityOperator.lean)

A variable given U = ∀X.X→X can supply a type P exactly when removing the leading quantifiers from P’s normal form leaves an arrow B→B. If a variable given a type of the identity serves A→A for a type variable A, every lookup of that declaration passes this test. Suppose a body’s higher-order instantiations all occur at variables given U in its replacement context, and their original declarations pass the test. The body then has an F₁ typing. This also gives an F₁ typing to the original application (λz.body) I when z is such a variable. [Exact test](research/claims/C069.md) · [Why one call suffices](research/claims/C066.md) · [Whole-program theorem and example](research/claims/C068.md)

An earlier family at W→W, for W = ∀A B.A→B→A, has every binder used. For operators with one saturated use of the projection, the discarded argument can always be retyped if it is normal. The selected computation must keep its exact atomic result. Lean proves this for arbitrarily many variable arguments. It also proves it for compound arguments whenever each lambda in the selected computation uses its parameter exactly once. If repeated uses are allowed and all binders must be used, fixing the argument list to the single identity I still tests the whole non-erasing question in this context. [Fixed operand](research/claims/C062.md) · [Earlier full-problem family](research/claims/C053.md) · [Splicing](research/claims/C056.md) · [Variable arguments](research/claims/C059.md) · [Linear compound terms](research/claims/C061.md) · [Remaining question](research/questions/Q056.md)

Lean proves an exact reformulation. A term is F₁-typable if and only if it has an Fω proof whose type instantiations all use first-order kinds. Everything else in that proof may use higher kinds. The open question is whether every Fω-typable term has such a proof. A higher-order instantiation can also be removed when the proof just introduced that quantifier, even across constructor conversions. [First-order theorem](research/claims/C022.md) · [Source proof rewrite](research/claims/C024.md)

For any finite family of distinct closed monomorphic unary inputs, a closed producer accepts independent proper types after its Fω proof is translated. The program may contain redexes. The order of the final observer stays four. An open variable with its original declaration obeys a stricter condition. [Finite-family theorem](research/claims/C050.md) · [Two-input example](research/claims/C046.md) · [Open-variable obstruction](research/claims/C045.md)

A second equivalent test asks for some F₁ typing of a program with one redex and one unused binder. The redex supplies K = λx.λy.x to a closed normal operator, and the unused binder is K’s second argument. [Construction](research/claims/C051.md) · [Earlier test with the identity](research/claims/C048.md)

A finite list of type observations has an exact limit. A closed type function can recover G B from G A₁,…,G Aₙ for every closed unary G exactly when B is already in the list up to β-conversion. Every finite list misses a type inhabited by the identity. A lowering procedure can still choose observations from the source proof. [Finite observation theorem](research/claims/C038.md)

**Every Church numeral pair from TLCA #5 fits F₁.** Lean checks the same unreduced term `(Nₘ Nₙ) K` for all natural numbers `m,n`, including zero. Its result has exactly `n^m` extra arguments of one fixed type. [Read the proof](research/claims/C001.md) · [Open the Lean theorem](formal/FrontierResearch/Problem5/F1/Q010.lean) · [Read the independent review](reviews/2026-12-08-first-order.md)

TLCA #12 asks whether **every** pure lambda term typable in Fω is also typable in F₁. F₁ lets type constructors take types as arguments. Fω also lets them take other constructors. The numeral proof works because each step needs only a unary constructor: even `λa. fⁿ(a)` takes an ordinary type as its input. The question for all terms remains open. [Original problem](https://tlca.di.unito.it/opltlca/opltlcasu19.html) · [Precise statement](research/problem.md)

## Find the evidence

- [Formal definitions and proof map](formal/README.md) covers the restricted rules, their inclusion into Fω, and the proof for arbitrary numerals.
- [Literature guide](sources/literature.md) explains the original F₁ rules, Urzyczyn's 1991 observation about 22K, the 1993 partial result, and the disputed 1997 proof. [BibTeX](sources/references.bib) · [Search log](sources/search-log.md)
- [Current work](STATE.md) links each open hypothesis to a GitHub issue with its own first test. [Research index](research/INDEX.md) · [Contribution guide](CONTRIBUTING.md)

## Reproduce

With Python 3.11 or later and Lean 4.33.1 installed, run from the repository root:

```sh
python3 scripts/check_formal.py
python3 scripts/check.py
```

For a fresh-clone check with a receipt, supply a new output directory outside the checkout:

```sh
python3 scripts/reproduce.py --formal --output /tmp/tlca12-reproduction
```

The [reproduction guide](docs/reproduction.md) explains the receipt. This project started from the [frontier research template](https://github.com/mhenglein/frontier-research-template).
