# Check TLCA #12

Start in the repository root with Git, Python 3.11 or later and Lean 4.36.0. Elan reads the [toolchain file](lean-toolchain) when the checker enters this package. For a standalone Lean installation, put its `bin` directory first on `PATH`. The first run fetches [Peng’s Lean development](https://github.com/Galuisss/fomega-typability-lean/tree/2225cccf2680b0c17fd527a4fefc0938a7318b00) with Lake. We do not distribute the dependency.

```sh
python3 bridge/check.py --theorem
```

This exports just [TLCA12.collapse](TLCA12.lean) and its dependencies. The complete incoming term, including unused context slots, is allowed. [Peng’s Theorem 1.1](https://hexagonmath.org/pdf/2612.01358v1#page=1) supplies the mathematical implication. [Our comparison](../research/claims/C258.md) proves it for the original [Fω](../formal/FrontierResearch/Problem5/Omega.lean) and [F₁](../formal/FrontierResearch/Problem5/F1.lean) definitions.

## Select the scope

| Command from the repository root | Results exported with their dependencies |
| --- | --- |
| `python3 bridge/check.py --theorem` | The forward implication on the local predicates. |
| `python3 bridge/check.py` | Both directions, the binary fragment, the comparison of the two F₁ presentations, [Peng’s first separation](TLCA12/Boundary.lean) and [the first two worked examples](TLCA12/Paper.lean). |
| `python3 bridge/check.py --networks` | [Acyclic compilation](TLCA12/NetworkLet.lean), [cycle reduction](TLCA12/NetworkCycle.lean), [the criterion](TLCA12/Network.lean), [least orders](TLCA12/NetworkSpectrum.lean) and [controls](TLCA12/NetworkChecks.lean) in Peng’s intrinsic syntax. |
| `python3 bridge/check.py --interfaces` | [Partial shape prescriptions](TLCA12/InterfaceCriterion.lean), [endomorphisms](TLCA12/InterfaceProfile.lean) and [tests](TLCA12/InterfaceChecks.lean). |
| `python3 bridge/check.py --colors` | [Literal names](TLCA12/ColorSequent.lean), [labelled arrows](TLCA12/ColorCriterion.lean), [equality reflection and controls](TLCA12/ColorTests.lean). |
| `python3 bridge/check.py --cost` | [Unshared proof sizes](TLCA12/Cost.lean), [quantifier paths and raw depth](TLCA12/CostGap.lean) at all pairs of positive orders. |
| `python3 bridge/check.py --height` | [Normalized heights, term size and form](TLCA12/Tower.lean) for the same family. |
| `python3 bridge/check.py --shared` | [Shared tables](TLCA12/SharedTable.lean), [adequacy](TLCA12/SharedBuild.lean), [depth counts](TLCA12/SharedCount.lean) and [the hierarchy](TLCA12/Shared.lean). |
| `python3 bridge/check.py --schemes` | [Substitution paths](TLCA12/SchemeCriterion.lean), [finite interpolation](TLCA12/SchemeLabels.lean), [iteration](TLCA12/SchemeRun.lean), [the receiver](TLCA12/Scheme.lean) [controls](TLCA12/SchemeTests.lean) and [inhabited examples](TLCA12/SchemeExamples.lean). |
| `python3 bridge/check.py --offsets` | [Simultaneous substitution networks](TLCA12/OffsetCriterion.lean), [one root for many judgments](TLCA12/OffsetPaths.lean), [path schedules](TLCA12/OffsetTrail.lean), [receiving words](TLCA12/Rejoin.lean), [two-sided descent](TLCA12/Dual.lean), [same-order sharing with cycles](TLCA12/CyclicCriterion.lean), [least schedules](TLCA12/CyclicLeast.lean), [Boolean test](TLCA12/CyclicTest.lean), [sharpness](TLCA12/CyclicSharp.lean), [two traversals](TLCA12/ReturnPower.lean), [retained tests](TLCA12/ReturnHierarchy.lean), [finite copies](TLCA12/FoldExact.lean), [reflection at fixed action](TLCA12/FoldReflect.lean), [walk equivalence](TLCA12/FoldProject.lean), [walk hierarchy](TLCA12/FoldHierarchy.lean), [two opposite slots](TLCA12/FoldExample.lean), [application inversion](TLCA12/WalkNormalApply.lean), [normal walk witnesses](TLCA12/WalkNormalHierarchy.lean), [single-slot criterion](TLCA12/MismatchCriterion.lean), [proper-type selector](TLCA12/MismatchBlend.lean), [strict inclusions](TLCA12/MismatchStrict.lean), [program between calls](TLCA12/AdapterTerm.lean), [network encoding](TLCA12/AdapterNetwork.lean), [ordinary term criterion](TLCA12/AdapterIncompatible.lean), [uniform sharing](TLCA12/AdapterSharing.lean), [uniform descent and exact feedback](TLCA12/AdapterCriterion.lean), [short starting words](TLCA12/LongPathShort.lean), [unbounded walks](TLCA12/LongPathHierarchy.lean), [witness size](TLCA12/LongPathSize.lean), [comparison with tours](TLCA12/LongPathPeriod.lean), [periodic configurations](TLCA12/AperiodicPeriod.lean), [stationary steps](TLCA12/AperiodicStay.lean), [finite reduction](TLCA12/AperiodicFinite.lean), [SMART](TLCA12/AperiodicSmart.lean), [hierarchy without a repeatable circuit](TLCA12/AperiodicExample.lean), [separated words](TLCA12/PaletteGraph.lean), [joint opening](TLCA12/PaletteInvert.lean), [finite selection](TLCA12/PaletteFamily.lean), [ordinary program](TLCA12/PaletteCompiler.lean), [bounded-walk criterion](TLCA12/PaletteCriterion.lean), [change of alphabet](TLCA12/PaletteReduction.lean), [sharp chains](TLCA12/PaletteChain.lean), [shared-port obstruction to grouping](TLCA12/PaletteShared.lean), [shared input observations](TLCA12/FacesView.lean), [forward evaluation](TLCA12/FacesForward.lean), [backward tests](TLCA12/FacesBackward.lean), [gluing](TLCA12/FacesGlue.lean), [finite templates](TLCA12/FacesRead.lean), [arbitrary sharing](TLCA12/FacesCriterion.lean), [two-vertex example](TLCA12/FacesFork.lean), [executable pattern test](TLCA12/DecisionForms.lean), [weight bounds](TLCA12/DecisionBounds.lean), [shared arrow pattern criterion](TLCA12/PatternCriterion.lean), [sharp pattern bounds](TLCA12/PatternMinimum.lean), [one-name factor](TLCA12/PatternUniformIff.lean), [partial closure](TLCA12/SpanTestFactor.lean), [power identity](TLCA12/SpanTestPower.lean), [tree factorization](TLCA12/SpanTestTreeFactor.lean), [System F equivalence](TLCA12/SpanTestZero.lean), [implication](TLCA12/SpanTestImplication.lean), [optimal number of tests](TLCA12/SpanTestMinimum.lean), [signed heights](TLCA12/RayTestSchedule.lean), [infinite backward walks](TLCA12/RayTestRay.lean), [branching ancestors](TLCA12/RayTestCriterion.lean), [free uses](TLCA12/RayTestSparse.lean), [comb](TLCA12/RayTestTurn.lean), [stabilizing output schemes](TLCA12/PairSplitBoundary.lean), [least times](TLCA12/PairSplitLevels.lean), [counting losses](TLCA12/PairSplitCount.lean), [open intermediate types](TLCA12/PairSplitEnds.lean), [common endings](TLCA12/CrossTestCriterion.lean), [pairwise sharing](TLCA12/CrossTestSharing.lean), [the boundary for pairs](TLCA12/CrossTestBoundary.lean), [finite walk tests](TLCA12/WalkTestCriterion.lean), [common final words](TLCA12/WalkTestSchedule.lean), [exact wiring boundary](TLCA12/WalkTestBoundary.lean), [uniform word pairs](TLCA12/PairShapeCriterion.lean), [exact sharing and size](TLCA12/PairShapeExact.lean), [two-step test](TLCA12/PairShapeProbeCriterion.lean), [positive orders on cyclic sites](TLCA12/SpectrumCriterion.lean), [simultaneous interpolation](TLCA12/SpectrumExact.lean), [sending suffixes](TLCA12/SpectrumAppend.lean), [receiving suffixes](TLCA12/SpectrumSharp.lean), [overlapping words](TLCA12/LiftSiteReduction.lean), [color agreement by tag](TLCA12/LiftSiteLocal.lean), [overlapping chain](TLCA12/LiftSiteExample.lean), [terminal elimination](TLCA12/LiftSiteUnpack.lean), [limit of scheduling](TLCA12/LiftSiteLimit.lean), [chains and single layers](TLCA12/DualExamples.lean), [composition](TLCA12/OffsetCut.lean) and [controls](TLCA12/OffsetChecks.lean). |
| `python3 bridge/check.py --small` | [Normal witnesses](TLCA12/Small.lean), [identity seed](TLCA12/SmallIdentity.lean), [spine obstruction](TLCA12/MinBound.lean) and [size interval](TLCA12/SmallCheck.lean). |
| `python3 bridge/check.py --atomic` | [Original atomic judgments](TLCA12/Atomic.lean), [projection calls and single-use exact preservation](TLCA12/Selected.lean) via the earlier single-use reduction. |
| `python3 bridge/check.py --consequences` | All of the above, [the final argument](TLCA12/Last.lean), [marked uses](TLCA12/Requests.lean) and [earlier reductions](TLCA12/Consequences.lean). |

Add `--receipt /tmp/tlca12.json` with a new filename to save a JSON result. The [checker](check.py) verifies the external checkout and [manifest](lake-manifest.json), treats new proof warnings as errors and lists axioms for each root. Some imported 4.33.1 files emit deprecation warnings in the last three modes. We check the new modules individually there. Lean’s `leanchecker` and Nanoda both read the same export. The [policy](nanoda.json) permits only `propext`, `Classical.choice` and `Quot.sound`.

A successful run prints Lean’s acceptance and Nanoda’s declaration count with no errors. Compare the receipt’s project commit, `clean` flag, upstream revision, toolchain, theorem names and both verdicts. The SHA-256 identifies the actual export checked on that machine. For a Git-free archive, commit and cleanliness are unknown. Use a fresh Git checkout for release verification.

The [hosted proof workflow](../.github/workflows/bridge.yml) checks the last mode after changes to this package or the imported Lean source tree. Download **tlca12-proof-receipt** on the run page. A [paper build](../.github/workflows/paper.yml) and the older [4.33.1 library audit](../formal/README.md) have separate scopes.

## Count free parameters and symbols

Run `python3 bridge/check.py --offsets` from the root for all [parameter results](../reviews/2026-12-15-parameters.md) and their dependencies. The full `--consequences` replay includes the same 893 parameter roots.

- [Exact width](TLCA12/ParameterSharp.lean) counts free entries in the common kind context. [Width for lists](TLCA12/ParameterDecision.lean) and [width for a variable](TLCA12/ParameterDetermine.lean) distinguish `some 0`, `some 1` and `none` at order bounds of at least two.
- For one free kind with bounded argument lists, [two commuting actions](TLCA12/ParameterHierarchy.lean) and [one moving action](TLCA12/ParameterSolo.lean) give separate strict hierarchies.
- The [dictionary bound](TLCA12/ParameterBound.lean) controls the cost before normalization. [Exact sizes](TLCA12/ParameterExact.lean) and the [order-three improvement](TLCA12/ParameterQuadratic.lean) concern a fixed right side. [The arity lower bound](TLCA12/ParameterWide.lean) also allows both actions to move.
- Allowing both actions to move gives a [polynomial bound at order two](TLCA12/ParameterFreedom.lean#L42). The [commutation proof](TLCA12/ParameterOpenSquare.lean) compares composite images on open terms.
- The [proper observation test](TLCA12/ParameterCharacterize.lean) applies at every order. The [suffix criterion](TLCA12/ParameterSuffix.lean) gives the exact scope of the rule that compares only fully applied images.
- [Packing](TLCA12/ParameterTogether.lean) achieves cost at most 2^23 · (n+1)^10 using one order-two parameter with n+2 inputs. The [two-action budget](TLCA12/ParameterChargeBoth.lean#L24) allows both substitutions to move.

After the Lean build, check the small independent trees and the eleven explicit boundary evaluations.

```sh
python3 experiments/parameters/check.py
python3 -B experiments/parameters/blocks.py
python3 -B experiments/parameters/moving.py
python3 -B experiments/parameters/packed.py
python3 -B experiments/parameters/examples.py
(cd bridge && LEAN_NUM_THREADS=1 lake env lean -j1 -DwarningAsError=true ../experiments/parameters/Boundaries.lean)
```

## Decide a list of shared arrow patterns

Use [`Pairs.check ps r`](TLCA12/DecisionForms.lean#L55) for a list of pattern pairs with decidable name equality and a natural constructor order. Try zero and then one to find the least order. If both fail, no order works. The compiler proves coverage. For the lower-level [graph test](TLCA12/DecisionTest.lean#L64), supply a list covering every vertex. Repetitions are allowed. The program assumes coverage and does not check it.

The [report](TLCA12/DecisionTest.lean#L24) stores the minimum and the minimum of the negated weights, with separate cases for absence and unboundedness. Evaluate the [examples](../experiments/finite-shifts/Examples.lean) from the repository root with

```sh
cd bridge
LEAN_NUM_THREADS=1 lake build TLCA12.DecisionForms
lake env lean -j1 -DwarningAsError=true ../experiments/finite-shifts/Examples.lean
lake env lean -j1 -DwarningAsError=true ../experiments/finite-shifts/Boundaries.lean
```

## Test a finite substitution network

For [`Cyclic.check D G xs`](TLCA12/CyclicTest.lean#L73), supply every vertex exactly once in `xs`. The checker uses the list both to collect letters and to count rounds. **It does not validate the list.** Omitting a vertex with a growing loop can change rejection to acceptance. Use [`check_iff`](TLCA12/CyclicTest.lean#L82) with proofs of `xs.Nodup`, `∀ u, u ∈ xs` and `FiniteGraph E`, and provide decidable equality of letters and decidable dependence. The [review](../reviews/2026-12-13-cyclic.md) includes runnable checks.

For [`Return.check D f g es`](TLCA12/ReturnFinite.lean#L50) supply giving and taking functions and the ordered list of port occurrences in one traversal. The [test](TLCA12/ReturnFinite.lean#L54) checks repeatability of that list. It does not validate the connection to a graph. For the [hierarchy theorem](TLCA12/ReturnHierarchy.lean#L16) supply the [slot selection](TLCA12/ReturnSlots.lean) and a proof of [`Lap`](TLCA12/ReturnCircuit.lean#L30) too.

## Read the proof

| Step | What to inspect |
| --- | --- |
| Keep the term | [Basic](TLCA12/Basic.lean) proves `read_encode` by induction, including free indices. It proves that weakening and simultaneous substitution commute with reading constructors. |
| Recover kinded conversion | [Conversion](TLCA12/Conversion.lean) joins raw β-conversions, lifts each reduction from its kinded end and identifies the common reduct by injectivity. |
| Present the input | [Source](TLCA12/Source.lean) represents every context slot and lifts all six typing rules. |
| Lower | [Peng’s collapse theorem](https://github.com/Galuisss/fomega-typability-lean/blob/2225cccf2680b0c17fd527a4fefc0938a7318b00/FomegaCollapse.lean#L41-L51) changes the typing and preserves the term and number of term slots. [How the proof handles two uses](../sources/peng26.md). |
| Recover the restricted rules | [Target](TLCA12/Target.lean) converts the numerical order bound into first-order kinding. It uses [conversion reflection](../formal/FrontierResearch/Lowering/ConversionReflection.lean) to meet the stronger intermediate-step requirement. |
| Assemble | [lower](TLCA12.lean) uses a singleton ground context and checks every term slot. `collapse` gives the forward implication. `typable_iff` uses the existing reverse embedding. |
| Compare the presentations | [Saturated](TLCA12/Saturated.lean) covers template instantiation and the binary conclusion. [RankedInput](TLCA12/RankedInput.lean) and [Normalize](TLCA12/Normalize.lean) give the independent, conversion-preserving direction. See [C259](../research/claims/C259.md). |
| Test | [Inhabited controls](TLCA12/Controls.lean) and [consequences](TLCA12/Consequences.lean) are downstream of the main proof. |
| Separate | [Boundary](TLCA12/Boundary.lean) reads the order-two witness in Fω and uses the order-one encoder to exclude every F₁ endomorphism typing. [Statement and limits](../research/claims/C260.md). |
| Explain the last identity | [Last](TLCA12/Last.lean) checks a complete term twice. One typing reaches an uninhabited last input. Another accepts the final argument. |
| Recover one declaration | [Requests](TLCA12/Requests.lean) uses a typing of the whole application to choose compatible requests on its reduct. [Scope](../research/claims/C261.md). |
