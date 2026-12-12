# Reviewing the two-call path theorem and mixed inputs

**TLCA #12 is open.** The [source question](https://tlca.di.unito.it/opltlca/opltlcasu19.html) concerns arbitrary Fω-typable subjects. [C215](../research/claims/C215.md) is a theorem about non-erasing developments for a normal shared operator using its parameter. Its typing result in this family needs no Fω premise. A path in three rounds may contain a reflexive round.

[Combined proof revision](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/fcf5a487b40b0f05cff5d30e54a8ea4cc30bdab5) · [C214](../research/claims/C214.md) · [C216](../research/claims/C216.md)

## Where to check the argument

| Question | Lean declaration | Check |
|---|---|---|
| Are the restrictions sufficient? | [NestSufficient.ready_iff](../formal/FrontierResearch/Lowering/NestSufficient.lean) | Normal used lambda other than identity. The reverse implication uses the original Limits. |
| Can a new call of the parameter appear? | [NestPassivity.previous](../formal/FrontierResearch/Lowering/NestPassivity.lean) and [NestClosure.activity](../formal/FrontierResearch/Lowering/NestClosure.lean) | Track how a function position can develop to bare y. Identity is a separate case. |
| Does the proof really return to raw terms? | [NestDepth.lambda_iff](../formal/FrontierResearch/Lowering/NestDepth.lean) | The replay argument only uses already visible lambdas. The preliminary input can contain redexes. |
| Are all depths covered together? | [NestClosure.two_iff_all and fixed_witness](../formal/FrontierResearch/Lowering/NestClosure.lean) | For a fixed V, k+1 ranges over every positive depth. In the second statement V is chosen before k. |
| Is there one declaration? | [NestClosure.shared](../formal/FrontierResearch/Lowering/NestClosure.lean) and [NestDepth.Uniform](../formal/FrontierResearch/Lowering/NestDepth.lean) | Choose p before all lists and widths. The term context includes the free receiver, all at ⊥. Only nonempty lists get the path. |
| Where is the weaker single-call premise used? | [NestDepth.own_tests](../formal/FrontierResearch/Lowering/NestDepth.lean), [powers](2026-12-12-nest-powers.lean) and [index](2026-12-12-nest-index.lean) | The first proof covers bodies not calling x and applications f a with f different from x. The two further clients prove their own quantified results for narrower classes. |

## Checks against vacuous hypotheses

The [depth client](2026-12-12-nest-depth.lean) feeds a redex to λx.λy.x (x y). Its first chosen image still contains a redex. One type serves arbitrarily many calls, a different input called once and a second width. It checks the typing under a closing lambda and three rounds on the open program. It also builds two consecutive normal pairs and challenges both exceptional inputs in C214.

The powers example exchanges the roles of λy.λh.h y and Δ between the two operators. For each singleton, rejection means **no** witness to the two-call premise, even allowing a different preliminary development. Both lists still type. The index example checks that I fails the two-call premise although it can be typed at every depth for its operator. These are failures of prescribed reductions. They give no negative typability result.

## Review and replay

The review follows the fixed-V statement through the closure lemma and back to the literal list client. The [earlier typing proof](2026-12-12-nest.md) is unchanged. No implication for arbitrary clients or erasing steps is used.

```sh
python3.12 scripts/check.py
(cd formal && lake build && for part in depth powers index; do
  lake env lean -t 0 "../reviews/2026-12-12-nest-$part.lean" || exit 1
done)
python3.12 scripts/reproduce.py --formal --output "$(mktemp -d)/receipt"
```

The audit adds 40 public declarations. Each allowed axiom list is in [the inventory](../formal/audit.json). The review clients run separately from the library replay.
