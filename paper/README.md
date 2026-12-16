# Editable LaTeX papers

These papers are part of the TLCA 12 typability hierarchy project. The companion explains [Xuyang Peng’s original results](https://hexagonmath.org/pdf/2612.01358v1) and the comparison with this repository’s definitions. The research notes build on his [pinned Lean proofs](../bridge/lake-manifest.json). The [research status](../STATE.md) states the exact scope and open problems.

| Paper | LaTeX | PDF | Lean replay |
| --- | --- | --- | --- |
| Why higher-order types can disappear | [Source](why-higher-order-types-can-disappear.tex) | [PDF](../output/pdf/why-higher-order-types-can-disappear.pdf) | `--consequences` |
| When types feed back | [Source](when-types-feed-back.tex) | [PDF](../output/pdf/when-types-feed-back.pdf) | `--networks` |
| Where an arrow shape breaks a cycle | [Source](arrow-shapes.tex) | [PDF](../output/pdf/arrow-shapes.pdf) | `--interfaces` |
| Which type names can stay fixed? | [Source](keeping-type-names.tex) | [PDF](../output/pdf/keeping-type-names.pdf) | `--colors` and `--atomic` |
| The cost of lowering constructor order | [Source](the-cost-of-lowering-order.tex) | [PDF](../output/pdf/the-cost-of-lowering-order.pdf) | `--cost` and `--height` |
| How much can sharing save? | [Source](sharing-proofs.tex) | [PDF](../output/pdf/sharing-proofs.pdf) | `--shared` |
| Which substitution paths preserve typability? | [Source](substitution-paths.tex) | [PDF](../output/pdf/substitution-paths.pdf) | `--schemes` |
| When do separate type checks compose? | [Source](substitution-networks.tex) | [PDF](../output/pdf/substitution-networks.pdf) | `--offsets` |
| Short normal witnesses for the endomorphism hierarchy | [Source](small-endomorphisms.tex) | [PDF](../output/pdf/small-endomorphisms.pdf) | `--small` |
| When do substitutions on both sides preserve sharing? | [Source](two-sided-substitutions.tex) | [PDF](../output/pdf/two-sided-substitutions.pdf) | `--offsets` |
| Exponential compression of shared type constraints | [Source](parameter-compression.tex) | [PDF](../output/pdf/parameter-compression.pdf) | `--offsets` |
| How many free type parameters does a shared judgement need? | [Source](parameter-width.tex) | [PDF](../output/pdf/parameter-width.pdf) | `--offsets` |
| A strict order hierarchy for one free type parameter | [Source](parameter-arity.tex) | [PDF](../output/pdf/parameter-arity.pdf) | `--offsets` |
| The written cost of a shared type judgement at orders two and three | [Source](parameter-size.tex) | [PDF](../output/pdf/parameter-size.pdf) | `--offsets` |
| How often must order three be used? | [Source](parameter-reuse.tex) | [PDF](../output/pdf/parameter-reuse.pdf) | `--offsets` |
| A second substitution saves one order in the size of type certificates | [Source](parameter-actions.tex) | [PDF](../output/pdf/parameter-actions.pdf) | `--offsets` |
| What can a proper type observe? Packing commuting substitutions into one parameter | [Source](parameter-packing.tex) | [PDF](../output/pdf/parameter-packing.pdf) | `--offsets` |
| Deciding the least constructor order for shared arrow patterns | [Source](finite-shifts.tex) | [PDF](../output/pdf/finite-shifts.pdf) | `--offsets` |
| When shared arrow patterns need higher-order polymorphism | [Source](shared-patterns.tex) | [PDF](../output/pdf/shared-patterns.pdf) | `--offsets` |
| Separating commuting substitutions in System F | [Source](disjoint-actions.tex) | [PDF](../output/pdf/disjoint-actions.pdf) | `--offsets` |
| Ordinary sharing on infinite networks of polymorphic terms | [Source](backward-walks.tex) | [PDF](../output/pdf/backward-walks.pdf) | `--offsets` |
| When can a polymorphic typing dispense with substitution? | [Source](iterated-types.tex) | [PDF](../output/pdf/iterated-types.pdf) | `--offsets` |
| Pairs of walks and ordinary sharing in polymorphic type assignment | [Source](walk-pairs.tex) | [PDF](../output/pdf/walk-pairs.pdf) | `--offsets` |
| When do individual walks suffice for polymorphic type sharing? | [Source](walk-tests.tex) | [PDF](../output/pdf/walk-tests.pdf) | `--offsets` |
| Which substitution words matter in polymorphic type assignment? | [Source](word-pairs.tex) | [PDF](../output/pdf/word-pairs.pdf) | `--offsets` |
| Preserving each positive order in polymorphic type assignment | [Source](positive-orders.tex) | [PDF](../output/pdf/positive-orders.pdf) | `--offsets` |
| Overlapping substitution words in polymorphic type assignment | [Source](overlapping-words.tex) | [PDF](../output/pdf/overlapping-words.pdf) | `--offsets` |
| Bounded walks and shared inputs in polymorphic type assignment | [Source](shared-ports.tex) | [PDF](../output/pdf/shared-ports.pdf) | `--offsets` |
| Bounded walks and polymorphic type assignment with separated substitution words | [Source](separated-words.tex) | [PDF](../output/pdf/separated-words.pdf) | `--offsets` |
| High constructor order without a repeatable circuit | [Source](aperiodic.tex) | [PDF](../output/pdf/aperiodic.pdf) | `--offsets` |
| Long walks force high constructor order | [Source](long-walks.tex) | [PDF](../output/pdf/long-walks.pdf) | `--offsets` |
| When does a shared type comparison preserve the order hierarchy? | [Source](one-slot.tex) | [PDF](../output/pdf/one-slot.pdf) | `--offsets` |
| Finite copies and closed walks in polymorphic type assignment | [Source](finite-copies.tex) | [PDF](../output/pdf/finite-copies.pdf) | `--offsets` |
| Two traversals suffice for repeatable feedback in polymorphic typing | [Source](repeatable-circuits.tex) | [PDF](../output/pdf/repeatable-circuits.pdf) | `--offsets` |

[Exponential compression](parameter-compression.tex) gives the joint theorem and the depth-two example, with links to the technical arguments in the six companion papers.

[Free parameters](parameter-width.tex) gives sharp widths and decides the minimum at order two and above. [One admissible parameter](parameter-arity.tex) proves strictness at every positive order with the same arity restriction on the free kind. [Written cost](parameter-size.tex) gives the exact fixed-right symbol minima through order two, including total cost and all minimizing cycles. At order three with the right action fixed to identity, its quadratic upper and lower bounds agree in growth rate for arbitrary free kind contexts. [How often must order three be used?](parameter-reuse.tex) gives the exponential rate for every fixed cap on applications taking order-two arguments per filling. It characterizes both individual and pooled allowances permitting polynomial cost.

[Two actions](parameter-actions.tex) gives an order-two polynomial bound when both substitutions can move. [The packing paper](parameter-packing.tex) obtains the width and size advantages simultaneously and characterizes agreement on proper types of bounded order. Both actions can move in the width and arity results. The exponential lower bound on unshifted written size at order two uses an identity right action.

[Deciding the least constructor order](finite-shifts.tex) computes the answer directly from the structural criterion. The [certificate method](../notes/2026-12-14-walk-certificates.md) provides an independent route to the same classification. The program computes both signed extrema of every strict walk relation, including the empty and unbounded cases. Lean proves correctness and a magnitude bound. The paper gives the operation count.

[Shared arrow patterns](shared-patterns.tex) gives an exact test for a finite list of prescribed arrow trees with shared proper-type holes. If the list has any solution with two commuting substitutions, order one suffices. Opposite signs on two reachable returns are exactly what can prevent order zero. A single variable use detects the difference.

[Disjoint actions](disjoint-actions.tex) proves that a commuting pair can always be replaced by a receiving substitution in System F. The key is a power identity forced by a repeated tree address. This resolves the order-zero case left open in [word pairs](word-pairs.tex) and [iterated types](iterated-types.tex).

[Infinite networks](backward-walks.tex) tests ordinary sharing by pairs of finite walks and the partial sums on consistent infinite backward walks. The branching hypothesis is on the free variables of the terms. A comb shows why the tests can pass without a schedule.

[Iterated types](iterated-types.tex) characterizes which vertices must stabilize to guarantee ordinary sharing. It finds least times for one construction, counts strict changes, and uses open intermediate types to remove a supplier substitution.

[Pairs of walks](walk-pairs.tex) gives a single normal program testing two walks for a common final word. It proves an exact criterion for removing substitutions under local bounds on the shortest attainable endings and determines the wirings where pairs always suffice.

[When do individual walks suffice?](walk-tests.tex) builds a normal test for each finite family of nonempty walks. It characterizes schedules by common final words, and gives the precise wirings on which testing walks individually always decides ordinary sharing.

[Which substitution words matter?](word-pairs.tex) classifies uniform word pairs at each order. It gives an exact ordinary-sharing criterion on infinite networks, a sharp two-node bound and one normal labelling testing two-step walks.

[Preserving each positive order](positive-orders.tex) proves a fixed-order equivalence even on cyclic sites. It gives an exact interpolation theorem for families of closed substitutions and shows which suffixes can matter.

[Overlapping words](overlapping-words.tex) proves the bounded-walk criterion for a scheduled class with local color agreement. A terminal elimination theorem shows why the schedule is not necessary.

[Shared inputs](shared-ports.tex) gives the descent theorem for any number of users of a port. [Separated words](separated-words.tex) also gives a reduction to one ordinary term when all users can be grouped without creating a cycle.

The [aperiodic example](aperiodic.tex) uses the [long-walk theorem](long-walks.tex). Lean checks both the specific example and the general controller reduction. The undecidability corollary also uses an external theorem on moving-tape machines.

The [shared comparison paper](one-slot.tex) covers one slot and finite networks with a common giving word and a common taking word. Sections 7–9 separate order descent with variable tests retained from recovery of ordinary sharing.

Section 6 of [Finite copies and closed walks](finite-copies.tex) gives normal programs for all successful walks. The general translation in Section 3 uses bindings and need not preserve normality.

## Build from source

[Download all sources as a ZIP](../output/latex/tlca12-sources.zip). Unpack the archive and run `tectonic why-higher-order-types-can-disappear.tex` to build the companion. Each article is self-contained with [the shared style](tlca12.sty) and [BibTeX entries](references.bib). [BUILD.txt](BUILD.txt) gives the command for all articles. No separate font archive, figures or repository checkout is needed for the TeX build.

To rebuild the publication in this repository use Python 3.12 and [Tectonic 0.17.0](https://github.com/tectonic-typesetting/tectonic/releases/tag/tectonic%400.17.0) on your PATH. From the repository root run

```sh
python3 -m venv .venv
.venv/bin/python -m pip install -r paper/requirements.txt
.venv/bin/python paper/build.py
.venv/bin/python paper/build.py --check
```

The [builder](build.py) packs the editable files into a deterministic ZIP, unpacks it into a new directory and compiles each article in turn. The first run needs access to Tectonic’s TeX resources. Once cached, add `--only-cached` for an offline build. The engine runs BibTeX automatically. The script sets `SOURCE_DATE_EPOCH=1797120000` and uses deterministic mode.

With `--check`, the ZIP and every PDF must match the committed bytes. The script checks compiler and bibliography diagnostics, page size, extracted text, external link annotations, project file targets and declaration line anchors. It does not contact every remote destination. The last column above is for separate [Lean and Nanoda verification](../bridge/README.md) using `python3 bridge/check.py` with the indicated flags, one at a time.

## Publication and scope

Follow the [permanent publication rules](../AGENTS.md#publication-standard). Preserve paths and authorship. Keep source, bibliography, PDF and archive together. Each verification section links the formal dependencies. The article on substitution networks proves the exact descent criterion for receiving substitutions. The [two-sided paper](two-sided-substitutions.tex) also treats cycles at fixed order. It gives an exact same-order test and a least schedule. Descent from arbitrary orders additionally requires an acyclic graph. The [circuit paper](repeatable-circuits.tex) gives a sufficient condition for a hierarchy when the target retains those tests. It covers and extends the earlier obstruction by commutation. The article on type names preserves atoms literally. The simple-type result may introduce unused binders below arrows.

[Journal edition and review](../reviews/2026-12-13-journal.md) · [Publication record](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/264)

## Follow the companion argument

| Section | Mathematical question | What to inspect |
| --- | --- | --- |
| The question and the answer | What stays fixed? | [Urzyczyn’s statement](https://tlca.di.unito.it/opltlca/opltlcasu19.html), [lower and typable_iff](../bridge/TLCA12.lean), [projections](../bridge/TLCA12/Paper.lean) and [toBinary](../bridge/TLCA12/Saturated.lean). The example uses two free type names. The theorem gives a different derivation with just one. |
| A complete program with two uses | Why can two uses share one type? | [whole_program and calls](../formal/FrontierResearch/Lowering/FiniteMixedClients.lean) check distinct source requests and the whole program. [client](../bridge/TLCA12/Paper.lean) gives the explicit choice of the one F₁ declaration. For the general proof see [Peng’s argument](../sources/peng26.md). |
| A final argument can expose the difference | Why choose the prefix again? | [finalIdentity and repaired](../bridge/TLCA12/Last.lean) check the example. [Test, witness, boundary, collapse_iff](../formal/FrontierResearch/Lowering/LiveLast.lean) distinguish the class from the example. [FixedOperator](../formal/FrontierResearch/Lowering/FixedOperator.lean) supplies the converse reduction. |
| The boundary | Can equal endpoints always survive? | [Boundary](../bridge/TLCA12/Boundary.lean) checks the local witness and judgments. [Peng’s Theorem 1.2](https://hexagonmath.org/pdf/2612.01358v1#page=2) proves the hierarchy. [C260](../research/claims/C260.md) records exactly which part we transport. |
