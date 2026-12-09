# TLCA 12 · The Fω typability hierarchy

**TLCA #12 remains open.** Lean proves an exact reformulation. A term is F₁-typable if and only if it has an Fω proof whose type instantiations all use first-order kinds. Everything else in that proof may use higher kinds. The open question is whether every Fω-typable term has such a proof. A higher-order instantiation can also be removed when the proof just introduced that quantifier, even across constructor conversions. [First-order theorem](research/claims/C022.md) · [Source proof rewrite](research/claims/C024.md)

A finite scheme can now pass through a function and return with its distinct outputs intact. The limitation appears when an ordinary type argument changes which observations coincide. Lean exhibits a closed typing of identity for which translating each interface independently yields an uninhabited arrow. For a class of open declarations, Lean can read the required outputs before the argument is known and identify those that later coincide. Choosing compatible outputs across an arbitrary proof remains open. [Transport theorem](research/claims/C028.md) · [Uninhabited arrow](research/claims/C029.md) · [Parameterized repair](research/claims/C031.md) · [Open declaration reader](research/claims/C032.md) · [Current work](STATE.md)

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
