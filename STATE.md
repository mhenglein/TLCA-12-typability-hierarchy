# Current research state

**TLCA #12 is settled.** Xuyang Peng proved collapse and separation. Start with the [four-page companion](output/pdf/why-higher-order-types-can-disappear.pdf), [original question](research/problem.md) and [local verification](bridge/README.md). The source rule definitions and the approved problem statement are unchanged.

## Beyond the collapse

[Type sharing in finite networks](research/approaches/A004.md) is active on [#248](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/248), branch `codex/p12-networks`, owner tlca12-networks. The acyclicity criterion is a hypothesis. See also [fixed annotations](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/249), [minimal witnesses](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/250), [cost](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/251), [simplification](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/252) and [other calculi](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/253).

## Checked results

- [C258](research/claims/C258.md) and [C002](research/claims/C002.md) give the two directions for every pure term. [C259](research/claims/C259.md) checks the saturated and curried presentations. [Independent comparison review](reviews/2026-12-12-collapse-bridge.md)
- [C260](research/claims/C260.md) checks Peng’s first separation above order one. The witness has an Fω endomorphism type, some F₁ type and no F₁ endomorphism type. [Companion review](reviews/2026-12-12-companion.md)
- [C261](research/claims/C261.md) gives positive answers to #121, #132 and #162. [noCritical](bridge/TLCA12/Consequences.lean) rules out the premise of #116. It also follows from collapse that the two declarations in [Q224](research/questions/Q224.md) exist and the last argument in [C246](research/claims/C246.md) can be supplied.
- [Q007](research/questions/Q007.md) has a positive answer. [Q005](research/questions/Q005.md) and [Q178](research/questions/Q178.md) have negative answers.

## Where to contribute

[The issue review](research/closeout.md) classifies all 30 pre-release questions. The 26 remaining investigations ask for a particular construction, stronger assumptions on the result, a conclusion without an Fω premise, or a source audit. None blocks #12. [Q004](research/questions/Q004.md) asks about finite specialization and [Q008](research/questions/Q008.md) is deferred.

Work on the main question is complete. Before taking any side question, check its latest issue comments for file ownership and follow the [contribution guide](CONTRIBUTING.md). The [research registry](research/registry.json) records the current statuses. [Earlier search](HISTORY.md) · [Index](research/INDEX.md)

## Checking the evidence

The [proof replay](bridge/README.md) uses Lean 4.36.0. The earlier [formal library](formal/README.md) uses Lean 4.33.1. The [reproduction protocol](docs/reproduction.md) distinguishes both checks from historical experiments. A source search, bounded experiment or earlier attempt is evidence only for its stated scope.
