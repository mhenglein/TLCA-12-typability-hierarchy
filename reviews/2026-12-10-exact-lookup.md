# Review of exact lookup and shared declarations

## Exact endpoints

The integrator replayed `ExactLookup.variable_iff` with a fresh client that states both implications, the exact term-context slot, a first-order kind context, and the two F₁ proper endpoints. The statement has no premise on unused context entries. Inspection of `LookupNormalForm.of_hasType` and `NormalUse.inst` confirmed that the input is an arbitrary six-rule Fω typing. In particular, cancellation substitutes the supplied constructor through the proof and handles conversion between a universal introduction and its elimination. [Lookup normal form](../formal/FrontierResearch/Lowering/LookupNormalForm.lean) · [Exact endpoint proof](../formal/FrontierResearch/Lowering/ExactLookup.lean)

The integrator also instantiated `closed_tree_iff_in` in an arbitrary first-order context and read its dependencies. C071 supplies both directions between the raw tree and I at exactly the requested type. Lambda inversion and lookup give the new Fω-to-F₁ direction for I. The identity endpoint named `asymmetricEndpoint` has different written sides which are β-convertible. The genuinely incomparable client types occur in C078. [Identity and tree proofs](../formal/FrontierResearch/Lowering/IdentityLookup.lean)

An independent reader built a clean archive of [83cf455](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/83cf4559d16536f2d925d420453cf2392ebcc018) and ran an external Lean client. They checked the signatures of `variable_iff`, `replay_prefix`, `PrefixLowering.replay`, and `exact_typing`. They supplied two actual Fω proofs on the same locally bound application r I. Opening an intervening generalization passed. Directly eliminating the higher-order declaration failed the test. The raw enclosing lambda was nevertheless F₁-typable. The local source declaration U→P in this test lies outside F₁, so the result here is existential F₁ typability. It cannot use the exact-context theorem. The client printed only `propext` and `Quot.sound`.

## Source tests and their scope

A separate Lean client evaluated `PrefixLowering.admissible`, `FreeHeadLowering.admissible 0` and `AnchoredConsumer.highCount` on the same closed source. The respective outputs were `true`, `false` and `2`. It also instantiated the unchanged judgment claimed by `PrefixLowering.exact_typing`. The example gives I to the outer parameter. The inner x remains bound at ⊥, and the theorem types the resulting function. [Closed source](../formal/FrontierResearch/Lowering/PrefixExamples.lean)

In the converse proof the result must fail **all** ordinary traces at the fixed declaration. The invariant is phrased up to constructor conversion, since β-expansion can hide a universal under an application. An independent construction of an unrestricted lookup reaches a type that cannot convert to any universal. These are the two necessary quantifiers. A failing input to the whole-program checker alone would prove neither one. [Invariant](../formal/FrontierResearch/Lowering/PrefixObstruction.lean) · [Witness](../formal/FrontierResearch/Lowering/PrefixWitness.lean)

The C078 control uses ∀H.H G→H G as its source. Both high instances are genuine. The two requests are closed normal arrows with different syntax. A variable starting at an arrow can only reach another arrow up to constructor conversion, so neither request can supply the other. The new common declaration is inhabited by I. [Client checks](../formal/FrontierResearch/Lowering/SharedLookupExamples.lean)

A second clean-archive client at [a8dd172](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/a8dd172fff78f929293c501959110814fb36af5a) tested both sides of `uniform_iff`. It supplied a declaration with a low binder followed by a high binder, and an ordinary lookup with the β-expanded endpoint (λX.X) U. It also applied the C078 common-declaration theorem to the two incomparable demands above. The independent client exited successfully.

The integrator repeated both external clients after [4530bf7](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/4530bf7b1f7dad5fbec83295c5e28cd3c7dc070b) changed the kind test to a Boolean case split. All 85 additions now depend on at most `propext` and `Quot.sound`, as read back from the Lean kernel. The 1,161 preceding audit entries are unchanged.

A clean reproduction of [9bfb302](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/9bfb302a4d1e42e9ed3a5015aea7f01961e80a3f) passed all 36 infrastructure tests and replayed 1,246 declarations in the Lean 4.33.1 kernel. The experiment registry had no entries. The mathematical evidence here is the proof replay and the explicit examples.

The public declarations and examples are listed individually in the [kernel audit](../formal/audit.json). The repository reproduction command is `python3.12 scripts/reproduce.py --formal --output /tmp/tlca12-receipt` from a clean checkout. [Reproduction guide](../docs/reproduction.md)
