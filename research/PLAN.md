# Original proof plan

**Historical plan.** [Peng’s solution and the local comparison](claims/C258.md) settle the main problem. See [the release guide](../README.md), [the boundary](claims/C260.md) and [remaining questions](closeout.md).

## Earlier investigation

## First test

Write a kinding and term-typing judgment for F₁. Inspect every constructor argument and each universal instantiation. Define or justify the conversion relation used in the proof. Verify that the restricted typing embeds into the unrestricted Fω judgment, preserving the subject. Test curried multi-argument constructors and at least one forbidden order-two kind. [Issue 1](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/1)

For the positive control, write `P = ∀X. X → X` and `A₀(a) = a`, `Aⱼ₊₁(a) = P → Aⱼ(a)`. Rebuild these steps of Q010 for arbitrary natural `m,n`:

1. Give the inner numeral its polymorphic iterator type. Show the kinds of every instantiated argument.
2. Give the outer numeral a type that iterates at constructor kind. Check the type-level power operation, its β-laws, their congruences and transitive compositions.
3. Instantiate the result at the constructor `λa. P → a`. Check K, then the final application and conversion to `∀a. a → A_{n^m}(a)`.
4. Confirm the subject is the original application tree and check the degenerate exponents `0^0`, `0^(m+1)` and `n^0`. Audit axioms and replay in a fresh kernel. [Original derivation](https://github.com/mhenglein/TLCA-5-positive-recursive-types/blob/512e7fe7ff105e71fcb361ee328d7f988ece6deb/research/work/Q010/indexed-iteration.md)

## After the control

A successful family proof supplies a test for any proposed F₁ obstruction. One positive route specializes a second-order constructor at its finitely many observed arguments. It must respect sharing, substitutions and conversion. Independently, the negative route seeks a single Fω-typable term forcing higher order under every alternative typing. A failure of one proposed translation is compatible with either answer. [Specialization issue](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/4) · [Separation issue](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/5)

Audit the 1997 collapse argument separately. An identified gap can guide either route; it cannot decide the conjecture alone. [Prior-proof audit](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/6)

For higher-order lowering the current proof map is [Q004](questions/Q004.md). Two next tests concern [several observations in one shared scheme](questions/Q014.md) and [passing the declaration whole](questions/Q016.md). Normalization gives an exact [component type test](claims/C009.md), including an inhabited case that requires retyping.
