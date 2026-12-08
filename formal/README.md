# F₁ in Lean

The package uses the raw terms and unrestricted Fω rules from TLCA #5. Term variables and type variables have separate de Bruijn indices. Every typing judgment records the original pure term. Lean 4.33.1 and its standard library suffice; the package has no third-party Lean dependencies. [Source revision](https://github.com/mhenglein/TLCA-5-positive-recursive-types/tree/512e7fe7ff105e71fcb361ee328d7f988ece6deb/formal/Problem5)

## Proof map

| Question | Declarations | Source |
|---|---|---|
| Which constructor kinds does F₁ admit? | `FirstKind`, `HasKind`, `FirstContext`, `HasType` and `Typable` | [Restricted rules](FrontierResearch/Problem5/F1.lean) |
| Can a conversion go outside the fragment? | `Conv d k a b` stays in context `d` at kind `k`. `conv_wellKinded` proves both endpoints have that kind. `no_unchecked_high_order_beta` excludes an ill-kinded intermediate expression. | [Conversion and negative test](FrontierResearch/Problem5/F1.lean) |
| Does the syntax enforce the numerical bound? | `firstKind_iff_order_le_one`, `kind_instantiate` and `typing_is_proper` | [Order, substitution and boundary tests](FrontierResearch/Problem5/F1/Boundary.lean) |
| Do these rules preserve Fω typability? | `hasKind_embed`, `conv_embed`, `hasType_embed` and `typable_embed` | [Inclusion into Fω](FrontierResearch/Problem5/F1/Embedding.lean) |

## Numeral family

The theorem `FrontierResearch.Problem5.F1.Q010.numeralPairKTyping` takes two natural numbers and no hypotheses. Its subject is `(Nₘ Nₙ) K` in empty contexts. Its result is `∀a. a → A_{n^m}(a)`, where `A₀(a) = a` and `A_{j+1}(a) = P → Aⱼ(a)` for `P = ∀X. X → X`. [Lean proof](FrontierResearch/Problem5/F1/Q010.lean) · [Ordinary proof](../research/claims/C001.md)

| Step | Lean declaration |
|---|---|
| Type the inner numeral | `numeralStep` |
| Use a unary power to iterate the outer numeral | `powerBeta`, `iterPowerConv`, `liftPowerConv`, `numeralAtConstructors` |
| Substitute the unary arrow constructor, then apply to K | `prependConv`, `numeralPairKTyping` |
| Recover the historical 22K term | `twoTwoKTyping` |
| Obtain an existential F₁ typing; check both zero cases | [`numeral_family_typable` and the examples that follow](FrontierResearch/Problem5/F1/Boundary.lean) |

## Check it

Use an installation of Lean and Lake with the pinned [toolchain](lean-toolchain). From the repository root, run:

```sh
python3 scripts/check_formal.py
```

This builds the modules, checks the exact axiom list for every [audited declaration](audit.json), and compiles [the audit](AxiomAudit.lean). One `leanchecker --fresh AxiomAudit` pass replays those declarations and all their imports in a fresh kernel. Adding a theorem to the audit requires an entry in both files. [Fresh-clone instructions](../docs/reproduction.md)

## Lowering one higher-order constructor

[Finite representatives](FrontierResearch/Lowering/ConversionKeys.lean) gives an executable normalizer and proves that its finite slots preserve and reflect conversion between observed uses of a free H. [Conversion after substitution](FrontierResearch/Lowering/ConversionReflection.lean) proves that an F₁ body can use the normal form of its argument under any of its binders. [Ordinary proof of the finite result](../research/claims/C003.md) · [Conversion proof](../research/claims/C004.md)

[Whole-derivation lowering](FrontierResearch/Lowering/Rigid.lean) retypes every `Rigid.Deriv` judgment at the same raw subject. [Source fragment and proof](../research/claims/C005.md)

[Shared declaration](FrontierResearch/Lowering/Shared.lean) checks two incompatible component choices in one client. [Finite introduction](FrontierResearch/Lowering/Finite.lean) gives a public entry for exact finite annotations. [Component test](FrontierResearch/Lowering/Representability.lean) decides whether each unrestricted component has a convertible F₁ type and checks a typed negative example.

[First-class schemes](FrontierResearch/Lowering/Interfaces.lean) checks passing a scheme intact, returning it from a function, and instantiating the returned value. The last example closes a locally bound unary observation in both calculi. [Proof and scope](../research/claims/C010.md)

[Finite clients](FrontierResearch/Lowering/FiniteClients.lean) proves `Client.both` and checks the four normalized types for two uses of one declaration. [Finite instances](FrontierResearch/Lowering/FiniteInstances.lean) proves `instantiate_same_term` for any high function whose observed outputs pass the first-order test. [Two-use example](../research/claims/C008.md) · [Component condition](../research/claims/C011.md)
