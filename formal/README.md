# F₁ in Lean

The package uses the raw terms and unrestricted Fω rules from TLCA #5. Term variables and type variables have separate de Bruijn indices. Every typing judgment records the original pure term. Lean 4.33.1 and its standard library suffice; the package has no third-party Lean dependencies. [Source revision](https://github.com/mhenglein/TLCA-5-positive-recursive-types/tree/512e7fe7ff105e71fcb361ee328d7f988ece6deb/formal/Problem5)

## Proof map

| Question | Declarations | Source |
|---|---|---|
| Which constructor kinds does F₁ admit? | `FirstKind`, `HasKind`, `FirstContext`, `HasType` and `Typable` | [Restricted rules](FrontierResearch/Problem5/F1.lean) |
| Can a conversion go outside the fragment? | `Conv d k a b` stays in context `d` at kind `k`. `conv_wellKinded` proves both endpoints have that kind. `no_unchecked_high_order_beta` excludes an ill-kinded intermediate expression. | [Conversion and negative test](FrontierResearch/Problem5/F1.lean) |
| Does the syntax enforce the numerical bound? | `firstKind_iff_order_le_one`, `kind_instantiate` and `typing_is_proper` | [Order, substitution and boundary tests](FrontierResearch/Problem5/F1/Boundary.lean) |
| Do these rules preserve Fω typability? | `hasKind_embed`, `conv_embed`, `hasType_embed` and `typable_embed` | [Inclusion into Fω](FrontierResearch/Problem5/F1/Embedding.lean) |
| Can we separate the source typings of b and c? | `LiveComponents.source_iff`, `first_iff`, `collapse_iff` | [Projection and the two linear steps](FrontierResearch/Lowering/LiveComponents.lean) |
| Is b b already covered? | `LivePrefix.lower`, `uniform`, `self`, `stage_iff` | [Fresh inputs and the next argument](FrontierResearch/Lowering/LivePrefix.lean) |
| Does one last application to I suffice? | `LiveLast.first`, `witness`, `boundary`, `collapse_iff`, `shared_iff` | [Full reduction](FrontierResearch/Lowering/LiveLast.lean) · [Explanation](../research/claims/C246.md) · [Examples](../reviews/2026-12-12-components.lean) |
| Does a pair of F₁ types suffice for all of TLCA #12? | `LiveCollapse.shape_iff`, `normal_iff`, `projection_iff` | [Full reduction](FrontierResearch/Lowering/LiveCollapse.lean) · [Exact application judgments](FrontierResearch/Lowering/LiveApply.lean) · [Explanation](../research/claims/C242.md) |
| When does a three-round self-call type? | `LiveReplay.typing`, `LiveSelf.one`, `LivePair.typing`, `LiveTwo.two` | [One round](FrontierResearch/Lowering/LiveReplay.lean) · [Self-call](FrontierResearch/Lowering/LiveSelf.lean) · [Marked functions](FrontierResearch/Lowering/LivePair.lean) · [Two rounds](FrontierResearch/Lowering/LiveTwo.lean) |
| What if the operand needs three rounds? | `LiveEmbed.closed_iff`, `unfinished_iff`, `LiveShare.split_iff`, `LiveChoice.passes` | [Embedding](FrontierResearch/Lowering/LiveEmbed.lean) · [Sharing](FrontierResearch/Lowering/LiveShare.lean) · [Example](FrontierResearch/Lowering/LiveChoice.lean) · [Review and client](../reviews/2026-12-12-live.md) |
| Can every failure be reduced to a critical root application? | `CriticalSpine.root` and `CriticalSpine.collapse_iff` | [Move trailing applications and descend](FrontierResearch/Lowering/CriticalSpine.lean) |
| Can a critical term return I in two steps? | `CriticalTwoSteps.critical_iff`, `fixed_witness`, `two_iff` and `collapse_iff` | [Exactly when collapse fails](FrontierResearch/Lowering/CriticalTwoSteps.lean) |
| Can two non-erasing steps reach normal form from a critical term? | `CriticalPositive.typable` and `erases` | [General typing proof](FrontierResearch/Lowering/CriticalPositive.lean) · [Head step](FrontierResearch/Lowering/CriticalPositiveHead.lean) · [Old redex](FrontierResearch/Lowering/CriticalPositiveBody.lean) |
| Can all newly created calls use one type? | `CriticalPositiveCall.declaration`, `identity_test`, `uniform`, `round` and `parallel` | [Computed declaration and guarded round](FrontierResearch/Lowering/CriticalPositiveCall.lean) |
| Why guard the erased arguments? | `CriticalPositiveLimits.erase_first`, `erase_second` and `unrestricted` | [Three raw failures](FrontierResearch/Lowering/CriticalPositiveLimits.lean) · [Examples and controls](../reviews/2026-12-12-positive-steps.lean) |
| Can the first round copy a reducible argument? | `RoundPair.typable` and `critical` | [Induction](FrontierResearch/Lowering/RoundPair.lean) · [Declaration invariant](FrontierResearch/Lowering/RoundPairTyping.lean) · [Binder shifts](FrontierResearch/Lowering/RoundPairScope.lean) · [Support](FrontierResearch/Lowering/RoundPairSupport.lean) |
| Can a list of self-application calls use one type? | `RoundPair.self_input`, `RoundPairSelf.shared`, `at_bottom`, `three` and `typable` | [Shared unary constructor scheme](FrontierResearch/Lowering/RoundPairSelf.lean) · [Two and three rounds](../reviews/2026-12-12-round-pair.lean) |
| Can one declaration serve every eligible normal input? | `Batch.uniform`, `shared`, `at_bottom`, `typable` and `three` | [Types](FrontierResearch/Lowering/BatchSpec.lean) · [Shapes](FrontierResearch/Lowering/BatchShape.lean) · [Operator](FrontierResearch/Lowering/BatchBody.lean) · [Inputs](FrontierResearch/Lowering/BatchInput.lean) · [Assembly](FrontierResearch/Lowering/Batch.lean) · [Tests](../reviews/2026-12-12-batch.lean) |
| Can the inputs still need a round? | `BatchFull.uniform`, `shared`, `at_bottom`, `typable` and `three` | [Transfer](FrontierResearch/Lowering/BatchAdvance.lean) · [Visibility](FrontierResearch/Lowering/BatchVisible.lean) · [Original types](FrontierResearch/Lowering/RoundPair.lean) · [Assembly](FrontierResearch/Lowering/BatchFull.lean) · [Tests](../reviews/2026-12-12-batch-full.lean) |
| Can one declaration accept its own results at every depth? | `Nest.twice`, `uniform`, `shared`, `typable` and `of_expansions` | [Test](FrontierResearch/Lowering/NestCore.lean) · [Results](FrontierResearch/Lowering/NestLink.lean) · [Assembly](FrontierResearch/Lowering/Nest.lean) · [Paths](FrontierResearch/Lowering/NestPath.lean) · [Review](../reviews/2026-12-12-nest.md) |
| Does the same two-call test give a path at every depth? | `NestClosure.two_iff_all`, `fixed_witness`, `shared` | [Depth reduction](FrontierResearch/Lowering/NestDepth.lean) · [Call restrictions](FrontierResearch/Lowering/NestSufficient.lean) · [Passivity](FrontierResearch/Lowering/NestPassivity.lean) · [Closure](FrontierResearch/Lowering/NestClosure.lean) · [Review](../reviews/2026-12-12-nest-depth.md) |
| Can single and repeated calls share a declaration under their own tests? | `Mix.own_tests`, `rich_case`, `quiet_case` | [Proof](FrontierResearch/Lowering/Mix.lean) · [Constructor](FrontierResearch/Lowering/MixChoice.lean) · [Standalone client](../reviews/2026-12-12-mix.lean) · [Review](../reviews/2026-12-12-mix.md) |
| Can a declaration serve as its own seed? | `SelfClient.eligible_iff`, `own_tests`, `all_depths` | [Proof](FrontierResearch/Lowering/SelfClient.lean) · [Two indices](FrontierResearch/Lowering/SelfChoice.lean) · [Literal example](../reviews/2026-12-12-mix-self.lean) |
| Which schedules can finish? | `SelfPath.ordinary`, `nested`, `SelfEarly.iff_early` | [Exact tests](FrontierResearch/Lowering/SelfPath.lean) · [Timing](FrontierResearch/Lowering/SelfEarly.lean) · [Counterexamples](../reviews/2026-12-12-self.lean) · [Review](../reviews/2026-12-12-self.md) |
| Which paths finish within k rounds? | `Sweep.normal_iff`, `SweepSafe.keep`, `SweepStrong.strong` | [Test](FrontierResearch/Lowering/Sweep.lean) · [Safety](FrontierResearch/Lowering/SweepSafe.lean) · [Termination](FrontierResearch/Lowering/SweepStrong.lean) |
| Do closed cases suffice for endpoint typing? | `ThreeUniform.closed_iff`, `uniform_iff` | [Closing and reopening](FrontierResearch/Lowering/ThreeUniform.lean) · [Failed shortcut](FrontierResearch/Lowering/ThreeDelay.lean) |
| Which three-round programs remain? | `ThreeSpine.exact_iff`, `typable_iff`, `ThreeRoot.self`, `ThreeRoot.typable_iff` | [Last step](FrontierResearch/Lowering/ThreeCore.lean) · [Bare root](FrontierResearch/Lowering/ThreeSpine.lean) · [Conflicts](FrontierResearch/Lowering/ThreeRoot.lean) · [Review and client](../reviews/2026-12-12-three.md) |
| Can two rounds determine the original type? | `PairFlexible.typing`, `PairExact.typing` | [Endpoint type](FrontierResearch/Lowering/PairType.lean) · [Stronger result](FrontierResearch/Lowering/PairFlexible.lean) · [Instance](FrontierResearch/Lowering/PairExact.lean) |
| Does a three-round path suffice on two-round inputs? | `PairList.uniform`, `ordinary`, `all_depths` | [Proof](FrontierResearch/Lowering/PairList.lean) · [Client](../reviews/2026-12-12-pair-exact.lean) · [Review](../reviews/2026-12-12-pair-exact.md) |

## Binary functions at one application

| Question | Lean declaration | Source |
|---|---|---|
| Can one declaration serve every binary source and caller in #99? | `BinaryLowering.uniform` | [Source-to-supplier theorem](FrontierResearch/Lowering/BinaryLowering.lean) |
| Can the whole program keep its result when both requests occur in the same term? | `BinaryPrograms.uniform_programs`, `well_formed_program` | [Every covered client and single-use expansion](FrontierResearch/Lowering/BinaryPrograms.lean) · [Two incomparable requests in one closed program](../reviews/2026-12-11-two-unary-inputs.lean) |
| Can a finite system of functions with proper inputs share one signature? | `ProperCode.call`, `ProperCode.encode_iff`, `FiniteProperPresentation.build` | [Substitution and exact equality](FrontierResearch/Lowering/ProperCode.lean) · [Mixed arities and one interpretation](FrontierResearch/Lowering/FiniteProperPresentation.lean) |
| Why does an actual unary constructor input need further work? | `UnaryBinderBoundary.no_source_template`, `specialize`, `inhabited` | [Two probes under a binder](FrontierResearch/Lowering/UnaryBinderBoundary.lean) |
| Which unary calls can a first-order binder represent? | `BinderAwareInputs.template_kind`, `specialize_kind`, `specialize_eq` | [Nested calls under a proper binder](FrontierResearch/Lowering/BinderAwareInputs.lean) |
| Can fixed functions of proper arguments reproduce K I and K D? | `NeutralUnaryBoundary.projection_of_two_names`, `no_family`, `individual` | [Two distinct bare names force a projection](FrontierResearch/Lowering/NeutralUnaryBoundary.lean) · [Binary projection client](../reviews/2026-12-11-neutral-projection.lean) |
| What does the full Fω source force? | `BinaryProbes.source_iff`, `BinaryNormalRows.source_iff` | [Four equations](FrontierResearch/Lowering/BinaryProbes.lean) · [Literal equalities of normal trees](FrontierResearch/Lowering/BinaryNormalRows.lean) |
| Can both dependencies cross? | `BinaryCross.uniform_agreement`, `BinaryCross.shared_supplier`, `BinaryArrowWitness.from_observations` | [Exact coordinate equations](FrontierResearch/Lowering/BinaryCross.lean) · [Fresh-argument test](FrontierResearch/Lowering/BinaryArrowWitness.lean) |
| Can one declaration carry an input beneath a quantifier? | `BinaryPresentation.uniform`, `QuantifiedBinaryFrame.family` | [Finite presentation](FrontierResearch/Lowering/BinaryPresentation.lean) · [Quantified family](FrontierResearch/Lowering/QuantifiedBinaryFrame.lean) · [Two actual incomparable calls](../reviews/2026-12-11-binary-scoped-client.lean) |
| Which proper subtrees can leave their binders? | `ProperCut.movable_iff`, `ProperCut.eligible_subst`, `ScopedShells.runWith_subst` | [Extraction criterion](FrontierResearch/Lowering/ProperCut.lean) · [Substitution inside a supplied shell](FrontierResearch/Lowering/ScopedShells.lean) |

The [binary interface client](../reviews/2026-12-11-unrestricted-binary-client.lean) tests two incomparable requests, mixed arities and the empty family. A [second client](../reviews/2026-12-11-two-unary-inputs.lean) specializes one source at two different observers of the same unary constructors. The [projection client](../reviews/2026-12-11-neutral-projection.lean) tests a third argument vector. To replay a client, run `lake build` in `formal/`, followed by `lake env lean ../reviews/<filename>.lean`.

## Shared declarations for an application

For E = λf.λx.f x, lookups of f and x meet at a common type. Their source types can contain different local quantifiers.

| Question | Lean declaration | Evidence |
|---|---|---|
| Which typing steps lead to f x at an arbitrary source type? | `ApplicationInversion.numeral_one_trace_iff` | [Nested certificate](FrontierResearch/Lowering/ApplicationInversion.lean) |
| When can one first-order declaration serve a finite family of exact requests? | `FiniteApplication.direct_family`, `open_family`, `application` | [Source restrictions](FrontierResearch/Lowering/FiniteApplication.lean) · [Unreduced two-use program](FrontierResearch/Lowering/ApplicationExamples.lean) |
| How can two source argument lists preserve equality at a type with no first-order representative? | `ApplicationInterface.uniform_pairs`, `ApplicationMiddle.no_f1_middle`, `positive_application` | [Uniform projection for one caller](FrontierResearch/Lowering/ApplicationInterface.lean) · [Typed test](FrontierResearch/Lowering/ApplicationMiddle.lean) |
| Does equality at each caller suffice inside a shared declaration? | `ApplicationDependency.independent_choices_fail`, `linked_projection` | [Two caller projections and a third substitution](FrontierResearch/Lowering/ApplicationDependency.lean) |
| When the operand determines the operator's input, can one fixed declaration serve every caller? | `ApplicationFactorization.uniform`, `higher_order_calls` | [Two quantified arguments and a dependent result](FrontierResearch/Lowering/ApplicationFactorization.lean) |

## Shared declarations for the identity

| Question | Lean declaration | Evidence |
|---|---|---|
| Which types can the raw identity have? | `TerminalInputs.from_declaration`, `IdentityDirectForm.declaration_iff` | [Terminal lookups](FrontierResearch/Lowering/TerminalInputs.lean) · [Both directions for the supplier](FrontierResearch/Lowering/IdentityDirectForm.lean) |
| Can every actual finite family of first-order identity calls share one type? | `FiniteIdentity.all_finite`, `open_family`, `specialized_family`, `tree_family` | [Theorems](FrontierResearch/Lowering/FiniteIdentity.lean) · [Joining the caller rows](FrontierResearch/Lowering/VectorFamilies.lean) |
| Which closed Fω types can K inhabit? | `ProjectionSource.declaration_iff` | [The two arrows and their scopes](FrontierResearch/Lowering/ProjectionSource.lean) |
| Can all actual finite callers of K share a declaration? | `FiniteProjection.all_finite`, `observations_iff`, `open_family`, `specialized_family` | [Theorems](FrontierResearch/Lowering/FiniteProjection.lean) · [Caller extraction](FrontierResearch/Lowering/ProjectionRows.lean) |
| When does an unreduced K supplier work in a program? | `FiniteProjection.after_linear_path`, `application`, `ProjectionExamples.whole_program` | [Full program and boundary cases](FrontierResearch/Lowering/ProjectionExamples.lean) |
| Can numeral one be contracted to the identity at its exact type? | `AppliedIdentityBoundary.contraction_loses_type` | [Inhabited counterexample](FrontierResearch/Lowering/AppliedIdentityBoundary.lean) |
| Can a shared declaration retain a binary head bound in the argument? | `BoundHeadSource.family` | [Source-to-family proof](FrontierResearch/Lowering/BoundHeadSource.lean) · [Binary example](FrontierResearch/Lowering/IdentityFamilyExamples.lean) |
| When can the surrounding program be retyped? | `IdentityClientTraces.application` | [Trace conditions and replay](FrontierResearch/Lowering/IdentityClientTraces.lean) · [Two calls and a live binder](FrontierResearch/Lowering/IdentityFamilyExamples.lean) |
| Can finite callers use an input computed from a fresh result variable? | `DependentFamilies.all_finite` | [Construction](FrontierResearch/Lowering/DependentFamilies.lean) · [Arbitrary source lookups](FrontierResearch/Lowering/DependentExtraction.lean) |
| Which other sources does this cover? | `IdentitySourceSchemas.direct_family` | [One direct instantiation under a result binder](FrontierResearch/Lowering/IdentitySourceSchemas.lean) · [Two incomparable binary calls](FrontierResearch/Lowering/DependentFamilyExamples.lean) |
| Which quantified domains can reveal another universal? | `DomainHeads.exposes_iff`, `DomainHeads.classify` | [Both directions and the lambda-operand obstruction](FrontierResearch/Lowering/DomainHeads.lean) |
| Can one input list preserve all observations that combine its entries? | `SimultaneousInputs.all_observations` | [First-order list for one caller](FrontierResearch/Lowering/SimultaneousInputs.lean) |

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

Run from the repository root with Lean and Lake from the pinned [toolchain](lean-toolchain).

| Command | What it checks |
| --- | --- |
| `python3 scripts/check_formal.py --edit` | Rebuild changed dependencies with Lake and check every listed axiom set. Skips kernel replay. |
| `python3 scripts/check_formal.py --verify` | Reuse the local Lake cache, audit axioms and replay the audit and its imports in a fresh kernel. This is the default. |
| `python3 scripts/check_formal.py --release` | Run full verification in a temporary copy of the current formal sources without the local Lake cache. |

Use edit mode for feedback in a trusted checkout. Before reporting a proof as
checked, run full verification. It checks that every listed module is included
in the replay. Release mode includes uncommitted source changes.
Use a clean commit for a reproducible release.

The default command builds the modules, checks the exact axiom list for every [audited declaration](audit.json), and compiles [the audit](AxiomAudit.lean). One `leanchecker --fresh AxiomAudit` pass replays those declarations and all their imports in a fresh kernel. Adding a theorem to the audit requires an entry in both files. [Fresh-clone instructions](../docs/reproduction.md)

## Lowering one higher-order constructor

[Finite representatives](FrontierResearch/Lowering/ConversionKeys.lean) gives an executable normalizer and proves that its finite slots preserve and reflect conversion between observed uses of a free H. [Conversion after substitution](FrontierResearch/Lowering/ConversionReflection.lean) proves that an F₁ body can use the normal form of its argument under any of its binders. [Ordinary proof of the finite result](../research/claims/C003.md) · [Conversion proof](../research/claims/C004.md)

[Whole-derivation lowering](FrontierResearch/Lowering/Rigid.lean) retypes every `Rigid.Deriv` judgment at the same raw subject. [Source fragment and proof](../research/claims/C005.md)

[Shared declaration](FrontierResearch/Lowering/Shared.lean) checks two incompatible component choices in one client. [Finite introduction](FrontierResearch/Lowering/Finite.lean) gives a public entry for exact finite annotations. [Component test](FrontierResearch/Lowering/Representability.lean) decides whether each unrestricted component has a convertible F₁ type and checks a typed negative example.

[First-class schemes](FrontierResearch/Lowering/Interfaces.lean) checks passing a scheme intact, returning it from a function, and instantiating the returned value. The last example closes a locally bound unary observation in both calculi. [Proof and scope](../research/claims/C010.md)

[Finite clients](FrontierResearch/Lowering/FiniteClients.lean) proves `Client.both` and checks the four normalized types for two uses of one declaration. [Finite instances](FrontierResearch/Lowering/FiniteInstances.lean) proves `instantiate_same_term` for any high function whose observed outputs pass the first-order test. [Two-use example](../research/claims/C008.md) · [Component condition](../research/claims/C011.md)

## Building a new quantified value under live assumptions

| Question | Lean | Evidence |
|---|---|---|
| Can a term create a scheme while it uses an outer variable? | `Deriv.both`, `same_term`, `live_two_columns` | [Term rules](FrontierResearch/Lowering/Producers.lean) · [Zero, one and two observations](FrontierResearch/Lowering/ProducersExamples.lean) |
| Why can the source bind one variable and the target bind many? | `realize_weaken`, `realize_substitute` | [Binder and substitution proofs](FrontierResearch/Lowering/ProducersSyntax.lean) |
| Can a program actually use an output with no convertible F₁ representative? | `structural_component`, `interacting_typings` | [Closed producer and consumer](FrontierResearch/Lowering/ProducersExamples.lean) |
| Can the source type supply its own output annotation? | `recover_conv`, `synthesize_iff`, `automatic_step`, `recovers_nested_output`, `open_input_deferred` | [Algorithm, guarantees and boundary](FrontierResearch/Lowering/ProducersReadback.lean) |

The [F₁ soundness proof](FrontierResearch/Lowering/Inhabitation.lean) covers every F₁ typing rule under well-formed assumptions. `no_closed_bottom` and `no_closed_independent` rule out all closed producers of the two indicated types. `splitting_aliases_fails` in [the source recovery module](FrontierResearch/Lowering/ProducersReadback.lean) then handles β-equivalent observations of *any* argument kind. [Ordinary argument](../research/claims/C014.md)

[Hidden observations](FrontierResearch/Lowering/HiddenObservation.lean) checks `same_source_two_targets`, `conclusion_recovers_one` and the repair `recover_from_wider_derivation`. [Raw-rule tests](FrontierResearch/Lowering/RawRules.lean) checks successful but incompatible type recoveries at one universal elimination. `pass_fixed_result` uses the literal result inside a full program. [Worked examples](../research/claims/C016.md)

## Starting from an original Fω proof

| Read in this order | Lean entry points |
|---|---|
| Record the six original typing rules and recover the original judgment. | [`Trace.typing`, `trace_iff`](FrontierResearch/Lowering/OmegaTrace.lean) |
| State the source grammar and prove that two codes for convertible source types coincide. | [`Fits`, `represents`, `coherent`, `substituted`](FrontierResearch/Lowering/SourceForms.lean) |
| Derive compatible declarations and intermediate results across the full raw proof. | [`Admissible`, `reconstruct`, `closed_at`, `same_term`](FrontierResearch/Lowering/TraceLowering.lean) |
| Decide the condition on a supplied proof and table. | [`fitsCheck_iff`, `traceCheck_iff`, `checked_same_term`](FrontierResearch/Lowering/TraceCheck.lean) |
| Run self-application and a family with a hidden use. | [`self_at_one`, `hidden_iff`](FrontierResearch/Lowering/TraceExamples.lean) |
| See why a single table per kind cannot cover every proof of a typable term. | [`no_shared_table`, `local_tables`](FrontierResearch/Lowering/GrowingObservations.lean) |
| See an ordinary locally bound type argument survive in the target. | [`leaf_outside`, `rejected`, `target`](FrontierResearch/Lowering/OpenFirstOrder.lean) |
| Retain arbitrary ordinary constructor applications around one marked higher-order declaration. | [`component_from_endpoint`, `lower`, `close_typable`](FrontierResearch/Lowering/OrdinaryClient.lean) · [Two distinct uses of one declaration](FrontierResearch/Lowering/OrdinaryClientExamples.lean) |

## Local lowering

| Mathematical question | Lean entry point |
|---|---|
| Does a raw proof passing the local test type the same term in F₁? | [`LocalTrace.lower` and `typable`](FrontierResearch/Lowering/LocalTrace.lean) |
| Which instantiations always pass? | [`LocalOrdinary.first_project_inst`](FrontierResearch/Lowering/LocalOrdinary.lean) and [`LocalClasses.uniform_step`](FrontierResearch/Lowering/LocalClasses.lean) |
| Can we eliminate a high introduction followed by instantiation? | [`LocalCuts.remove_cuts` and `lower_ready`](FrontierResearch/Lowering/LocalCuts.lean) |
| When do independent columns give the exact projected result? | [`LocalColumns.projected_instance`, `eliminate` and `specialize`](FrontierResearch/Lowering/LocalColumns.lean) |
| What still resists automatic reconstruction? | [`LocalResidual.closed_outside_class` and `two_column_lookup`](FrontierResearch/Lowering/LocalResidual.lean) |
| How can one shared declaration serve different high instances across a raw proof? | [`LocalShared.lower` and `close_one`](FrontierResearch/Lowering/LocalShared.lean) · [Closed self-application](FrontierResearch/Lowering/LocalSharedExample.lean) |
| Exactly which source types have a recoverable finite scheme? | [`TransportRead.recover_iff`](FrontierResearch/Lowering/TransportRead.lean) |
| Can a computed scheme be used again at arbitrary finite depth? | [`TransportCertified.lower` and `closed_at_every_depth`](FrontierResearch/Lowering/TransportCertified.lean) |
| Can an ordinary substitution make the computed target uninhabitable? | [`TransportRead.impossible_interface`](FrontierResearch/Lowering/TransportRead.lean) |
| When can a term identify two previously independent columns? | [`TransportBoundaryMap.reindex`](FrontierResearch/Lowering/TransportBoundaryMap.lean) |
| Can two calls vary both the ordinary parameter and the high constructor? | [`regroup` and `same_column_iff`](FrontierResearch/Lowering/TransportFamily.lean) · [`two_uses`](FrontierResearch/Lowering/TransportFamilyUses.lean) · [Closed example](FrontierResearch/Lowering/TransportFamilyExample.lean) |
| Can a source type reveal its open input family before the parameter is known? | [`TransportFamilyRead.recover_iff`, `two_uses`, and the three scope tests](FrontierResearch/Lowering/TransportFamilyRead.lean) |
| What exactly remains of TLCA #12? | [`typable_iff_ordinary_proof` and `collapse_iff`](FrontierResearch/Lowering/LocalReduction.lean) |

## Shared functions and finite groupings

| Statement | Lean entry |
|---|---|
| Each successful run on a raw Fω tree types the same term in F₁. | [`GenericTrace.lower` and `typable`](FrontierResearch/Lowering/GenericTrace.lean) |
| The source type carried by a successful result agrees up to β-conversion with the input judgment. | [`GenericTraceSource.check_source`](FrontierResearch/Lowering/GenericTraceSource.lean) |
| At every pair of iteration counts, a closed term with all values supplied checks at U in both systems. | [`GenericTraceExamples.finished_at_every_depth`](FrontierResearch/Lowering/GenericTraceExamples.lean) |
| An independently read function domain can produce an empty arrow. A different declaration types the same subject. | [`source_and_empty_image` and `repair`](FrontierResearch/Lowering/GenericTraceBoundary.lean) |
| A bound consumer and its concrete argument can be retyped from the raw source. The fixed-arrow counterexample succeeds. | [`lower_call` and `repaired_closed_call`](FrontierResearch/Lowering/GenericInterfaceSelectorsSource.lean) |
| A closed program supplies the function, both producers and both continuations. It admits a single F₁ declaration with different selectors at the two calls. | [`finished_at_U`](FrontierResearch/Lowering/GenericInterfaceSelectorCalls.lean) |
| Proper-type projections encode exactly the rowwise-compatible groupings. One function can accept differently grouped arguments. | [`table_iff`, `selected_scheme` and `apply_padded_consumer`](FrontierResearch/Lowering/GenericInterfaceSelectors.lean) |

The proper code ∀X.G X detects exactly β-conversion of closed unary constructors. The same module proves an open η counterexample and excludes a closed decoder even for the monomorphic inputs λZ.Z and λZ.Z→Z at U. [`UnaryProbe.closed_code_iff`, `open_high_observer` and `no_monomorphic_decoder`](FrontierResearch/Lowering/UnaryProbe.lean)

On closed monomorphic constructors a single observation at U preserves and reflects β-conversion. The normal arrow tree can be read back from the observation. [Arrow-tree recognition and conversion](FrontierResearch/Lowering/MonomorphicObservation.lean)

For the alternative observation G A, the one-place and finite-place theorems identify exactly when a closed type function can recover G B. Every finite list misses a type inhabited by the identity. [`ClosedObservationDecoder.two_tests_iff`](FrontierResearch/Lowering/ClosedObservationDecoder.lean) · [`FiniteObservationDecoder.all_closed_iff` and `fresh_inhabited_test`](FrontierResearch/Lowering/FiniteObservationDecoder.lean)

The joint source reader characterizes recognizable input and output patterns; the application construction checks an actual function implementation and two uses of its result. [Source reader](FrontierResearch/Lowering/PointwiseSource.lean) · [Calls and examples](FrontierResearch/Lowering/PointwiseCalls.lean)

The all-width selector obstruction for δ combines a source derivation and alternative F₁ typing with a proof that Ω cannot finish on the weak-head machine. [Both implementations](FrontierResearch/Lowering/PointwiseSelfApplication.lean) · [Machine and typing soundness](FrontierResearch/Lowering/HeadNormalization.lean) · [Combined boundary](FrontierResearch/Lowering/PointwiseBoundary.lean)

One shared observation can be exchanged for an ordinary quantifier both at the result and inside an assumption in an arbitrary Fω proof. With several closed monomorphic inputs, their output types satisfy a common arrow-erasure invariant. [Exchange theorems](FrontierResearch/Lowering/SingleObservation.lean) · [Observer compatibility](FrontierResearch/Lowering/MonomorphicObserver.lean) · [Complete decision procedure for I and D at ordinary outputs](FrontierResearch/Lowering/ObserverPairs.lean) · [Exact criterion for every finite family](FrontierResearch/Lowering/ObserverFamily.lean)

For I and D, `ObserverVariable.restrict_to_source` converts a typing at independent quantifiers to the two-input declaration. `strengthen_assumption` transports an arbitrary consumer body. `no_exchange_lookup` excludes the opposite direction for a variable declared at the two-input type, at every index and in every context. `K_S` and `K_W` give the same closed inhabitant of both declarations. [Term-typing proofs](FrontierResearch/Lowering/ObserverVariable.lean) · [Ordinary explanation](../research/claims/C045.md)

## Closed producers and a single-redex test for collapse

| Question | Lean entry points |
|---|---|
| Can the same closed producer take the two independent proper types? | [`closed_iff` and `reader_order`](FrontierResearch/Lowering/ClosedProducer.lean) · [translation of all typing rules](FrontierResearch/Lowering/DecoratedTyping.lean) |
| Does a one-step expansion of K at a fixed source type suffice? | [`close_open`, `extract_open`, `collapse_iff_W` and `collapse_iff_S`](FrontierResearch/Lowering/FixedResultReduction.lean) |
| Does one redex anywhere in the term suffice, with the identity as its argument? | [`normal_typable`, `exactly_one`, `single_typable_iff`, `collapse_iff_fixed_W` and `collapse_iff_fixed_S`](FrontierResearch/Lowering/SingleRedex.lean) |
| Why does an F₁ typing survive the chosen reductions? | [full lambda inversion](FrontierResearch/Lowering/F1Abstraction.lean) · [substitution and subject reduction](FrontierResearch/Lowering/SubjectPreservation.lean) |

[Worked single-redex proof](../research/claims/C048.md) · [Independent checks](../reviews/2026-12-09-closed-producers.md)

The [non-erasing control](FrontierResearch/Lowering/NonErasingControl.lean) checks what happens if an unused variable is passed to a fresh helper. Even a concrete closed composition function permits an F₁ typing that fails to recover the input. [Counterexample](../research/claims/C049.md)

For any finite family of closed monomorphic unary inputs, [`FiniteProducer.closed_iff` and `at_outputs`](FrontierResearch/Lowering/FiniteProducer.lean) retype the identical subject inside Fω. The [single finite reader](FrontierResearch/Lowering/FlagReader.lean) has order four for every width. The example starts from a direct source typing and includes a redex in the program and in one constructor. [Ordinary proof](../research/claims/C050.md)

The exact [F₁ retyping of normal producers](FrontierResearch/Lowering/NormalProducer.lean) includes an open simply typed result, both directions at a prenex scheme, a high-kind control and uniqueness of the normal inhabitant of W. The [projection-guard proof](FrontierResearch/Lowering/ProjectionGuard.lean) confines all syntactic erasure to K. The [fixed-operator proof](FrontierResearch/Lowering/FixedOperator.lean) reduces collapse to the single exact type W→W on canonical closed normal operators. [Worked derivations and quantifiers](../research/claims/C053.md)

The [one-use theorem and arity family](FrontierResearch/Lowering/OneUseSpine.lean) locate the polymorphic input at the head. Its sole occurrence can take arbitrarily many term arguments. [Ordinary proof](../research/claims/C054.md)

## Exact retyping at U→U and W→W

Let I = λv.v and U = ∀T.T→T. For a normal argument s independent of r, an Fω typing of λr.r s at U→U forces s to be I. With two arguments, an exact F₁ typing of the closed normal test λr.r p K is equivalent to F₁ typability of the program encoded by p. `one_arg_rigid`, `first_iff`, and `collapse_iff` give the one-argument result, the pointwise test and the equivalence for open inputs. [Lean](FrontierResearch/Lowering/IdentityOperator.lean) · [Derivation](../research/claims/C063.md)

For an ordinary result in an ordinary context, a term in which each lambda binds one occurrence keeps its exact simple type. `LinearNormal.ordinary` constructs the normalizing path and uses `LinearExpansion.simple_linear_steps` to return to the original term. [Ordinary-type lowering](FrontierResearch/Lowering/LinearNormal.lean) · [Exact expansion](FrontierResearch/Lowering/LinearExpansion.lean)

In Γ = [y:B,x:A], exact retyping of every non-erasing computation at A is equivalent to exact retyping for normal non-erasing heads applied to the single operand I. `identityTest_first_iff` recovers the original open judgment. `identityOperator_first_iff` expresses the same test inside a closed normal operator at W→W. [Lean](FrontierResearch/Lowering/RelevantIdentity.lean) · [Three equivalent statements](../research/claims/C062.md)

## Repeated arguments and higher-order identity declarations

- [SharedIdentity](FrontierResearch/Lowering/SharedIdentity.lean) restores one shared variable from arbitrarily many copies of I in a simple derivation. `chain_first` handles an unbounded family of self-applications.
- [ProducerExpansion](FrontierResearch/Lowering/ProducerExpansion.lean) gives the exact independent F₁ scheme to finite-input producers along a specified path. `repeated_control` has two distinct constructor inputs and two uses of its identity parameter.
- [IdentitySchemes](FrontierResearch/Lowering/IdentitySchemes.lean) proves `no_common` for all possible Fω declarations of the identity. `first_lookup` recovers each F₁-well-kinded result. `Anchor.trace_lookup` also handles higher-order results using a trace with only proper-kind instantiation.

- [IdentitySchemes](FrontierResearch/Lowering/IdentitySchemes.lean) also contains the computable `accepts` test. `accepts_iff_lookup` characterizes exact Fω lookup from U. `accepts_iff_first_lookup` covers F₁-well-kinded targets. A negative answer only excludes this replacement.
- [AnchoredConsumer](FrontierResearch/Lowering/AnchoredConsumer.lean) rebuilds an actual typing trace whose higher-order instantiations occur at variables assigned U in a compatible context. `replay_trace` preserves the exact result in Fω. `typable` gives an F₁ typing for the original term. [Statement and checks](../research/claims/C068.md)

## Computed calls and the remaining redexes

| Question | Main declarations | Evidence |
|---|---|---|
| When does a purely source-side test suffice for calls of arbitrary result shape? | `FreeHeadLowering.admissible`, `replay`, `exact_result`, `typable` | [Free heads](FrontierResearch/Lowering/FreeHeadLowering.lean) · [Derivation](../research/claims/C074.md) |
| When can a computed subject replace the variable declared at the identity type? | `ComputedInstances.replay_trace`, `typable` | [Computed instances](FrontierResearch/Lowering/ComputedInstances.lean) · [Hypotheses and controls](../research/claims/C071.md) |
| Can a β-step using its parameter once be reversed at an arbitrary F₁ type? | `PolymorphicExpansion.reverse_steps`, `SingleUseReduction.exact_iff`, `collapse_iff` | [Reconstruction](FrontierResearch/Lowering/PolymorphicExpansion.lean) · [Terminating reducer](FrontierResearch/Lowering/SingleUseReduction.lean) |
| How does a closed erasure affect typability? | `SmallestWitness.erasing_iff`, `erasing_expansion`, `collapse_iff_residual` | [Closed erasures and minimal witnesses](FrontierResearch/Lowering/SmallestWitness.lean) |
| How many occurrences at the only redex still permit encoding the full question? | `TwoUseTest.zero_uses`, `root_cases`, `stopped` | [Exact threshold](FrontierResearch/Lowering/TwoUseTest.lean) |
| Can a lookup or identity keep its exact first-order endpoints? | `ExactLookup.variable_iff`, `IdentityLookup.identity_iff`, `closed_tree_iff_in` | [Exact lookup](FrontierResearch/Lowering/ExactLookup.lean) · [Identity](FrontierResearch/Lowering/IdentityLookup.lean) |
| Which declarations support every exact lookup with ordinary instantiations? | `ExactLookup.prefixOK`, `PrefixObstruction.uniform_iff` | [Sufficiency](FrontierResearch/Lowering/ExactLookup.lean) · [Necessity](FrontierResearch/Lowering/PrefixObstruction.lean) |
| Can computed calls keep their local declarations? | `PrefixLowering.admissible`, `replay`, `exact_typing`, `PrefixExamples.local_calls` | [Whole proof](FrontierResearch/Lowering/PrefixLowering.lean) · [Closed example](FrontierResearch/Lowering/PrefixExamples.lean) |
| Can one declaration serve all first-order lookups at several different inputs? | `SchemeObservation.specialize_in`, `SharedLookup.finite_clients`, `SharedLookup.finite_normal`, `SharedLookupExamples.two_observation_client` | [Finite theorem and hypotheses](../research/claims/C079.md) · [Open client at two different outputs](FrontierResearch/Lowering/SharedLookupExamples.lean) |
| Which single declaration fits an identity supplier and all its first-order clients? | `SharedLookup.common_identity`, `single_observation`, `SharedLookupExamples.incomparable_clients` | [Shared declaration](FrontierResearch/Lowering/SharedLookup.lean) · [Two incomparable clients](FrontierResearch/Lowering/SharedLookupExamples.lean) |

## Independent unary applications and monomorphic inputs

| Goal | Checked declaration |
|---|---|
| Recover a factor from two distinct shared outputs, including below binders | [ProbeAgreement.graphs](FrontierResearch/Lowering/ProbeAgreement.lean) |
| Classify the independent applications and choose one F₁ declaration for every caller | [IndependentProbeLowering.source_iff and three_fixed](FrontierResearch/Lowering/IndependentProbeLowering.lean) |
| Replay two high calls and their lowered program | [IndependentProbeProgram.original_program and whole_program](FrontierResearch/Lowering/IndependentProbeProgram.lean) |
| Recover equality of the operand inputs given a closed normalizing inhabitant | [LeibnizOperand.of_normal_reduct](FrontierResearch/Lowering/LeibnizOperand.lean) |
| Classify order-two observers on closed monomorphic inputs | [MonomorphicRigidity.constant_or_injective](FrontierResearch/Lowering/MonomorphicRigidity.lean) |
| Compute the exact minimum number of stored points for a packed result | [PackedObservationFamily.two_rows_iff, minimum_points and inhabited_targets](FrontierResearch/Lowering/PackedObservationFamily.lean) |
| Exhibit two inhabited targets where one point fails and two suffice | [PackedObservation.no_single_packed_decoder and two_points_suffice](FrontierResearch/Lowering/PackedObservation.lean) |
| Use one F₁ declaration at all widths in a genuine source | [PackedCallers.all_callers and unbounded](FrontierResearch/Lowering/PackedCallers.lean) |
| Count the distinct targets when the same universal occurs several times | [PackedObservationFamily.three_rows_iff and minimum_with_repeats](FrontierResearch/Lowering/PackedObservationFamily.lean) · [The third test detects a missing target](FrontierResearch/Lowering/RepeatedPackedObservation.lean) |
