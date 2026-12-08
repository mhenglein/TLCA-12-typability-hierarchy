# TLCA 12 · The Fω typability hierarchy

Can every pure lambda term that admits an Fω typing also be typed in F₁? F₁ permits constructors that build a type from types. Fω also permits constructors that take other constructors as arguments. The term stays the same when its typing changes. [Original problem](https://tlca.di.unito.it/opltlca/opltlcasu19.html)

The general question is open in this project. Our first test covers the entire family of Church numeral pairs applied to K from TLCA #5. [Current results](STATE.md) · [Exact question](research/problem.md) · [Proof plan](research/PLAN.md) · [Issues](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues)

## Work on a hypothesis

Use the [research index](research/INDEX.md) to find its issue, the proposed statement, and the evidence needed. Claim a scoped path in the issue before writing. [Contribution guide](CONTRIBUTING.md)

## Reproduce the checks

Use Python 3.11 or later and Lean 4.33.1. From the repository root, run:

```sh
python3 scripts/check.py
python3 scripts/check_formal.py
```

The project was created from the [frontier research template](https://github.com/mhenglein/frontier-research-template). The [source guide](sources/README.md) records the mathematical references and their scope.
