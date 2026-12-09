# TLCA 12 · The Fω typability hierarchy

**TLCA #12 remains open.** It suffices to check closed programs with exactly one β-redex in the entire term. The argument of that redex is always the identity, the program has the fixed Fω type ∀A B.A→B→A, and it returns the first projection in exactly three head steps. If any Fω-typable program fails to have an F₁ typing, one in this class fails too. Every program with zero redexes has an F₁ typing. [Proof and worked construction](research/claims/C048.md) · [Lean equivalence](formal/FrontierResearch/Lowering/SingleRedex.lean)

Lean proves an exact reformulation. A term is F₁-typable if and only if it has an Fω proof whose type instantiations all use first-order kinds. Everything else in that proof may use higher kinds. The open question is whether every Fω-typable term has such a proof. A higher-order instantiation can also be removed when the proof just introduced that quantifier, even across constructor conversions. [First-order theorem](research/claims/C022.md) · [Source proof rewrite](research/claims/C024.md)

For one observed input G, ∀H.E(H G) and ∀A.E(A) are interchangeable at the result or a bound argument of any Fω body. For any finite family of distinct closed monomorphic unary inputs, a closed producer accepts independent proper types after its Fω proof is translated. A single observer in the original proof has more limited outputs. [Same-term theorem and example](research/claims/C050.md) A source-based checker types a class of shared functions in F₁. Self-application shows why that declaration fails on other bodies. [Single observation](research/claims/C041.md) · [Finite-family decision procedure](research/claims/C044.md) · [Checked functions](research/claims/C039.md) · [Self-application](research/claims/C040.md)

For the identity and doubling inputs, every closed Fω producer that accepts one shared type observer also accepts two independent type choices. The proof keeps the original program, including all its redexes. It uses a type observer of order four. A variable with a fixed declaration behaves differently. [Closed proof](research/claims/C046.md) · [Open-variable obstruction](research/claims/C045.md)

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
