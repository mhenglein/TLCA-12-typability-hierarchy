# Which two steps can matter?

[Initial plan and ownership](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/179#issuecomment-7641581280) · Base `b11e738af65f76637f30ecab4c835b06dcb4231c`

## Why focus on erasure?

[C204](../research/claims/C204.md) turns any failure of collapse into a critical term reaching I in two steps. The construction discards the same computation whose typing we need to recover. Try requiring both selected binders to use their arguments. Other binders remain unrestricted.

## What changed during the proof

1. A direct appeal to [C147](../research/claims/C147.md) misses Δ I → I I → I, where Δ = λx.x x. A parallel development can contract only redexes already present. Keep the first contractum fixed when moving trailing arguments. Do not descend to another critical witness.
2. Separate two possibilities. The first step and the head fit in a single development, or the head goes first. The second positive contraction then forces the middle term to contain exactly one redex. If the head duplicates, its argument must already be normal. A pre-existing redex in the body survives substitution, so when present it determines the second call. This leaves only a normal body and operand.
3. We first tried to select a type by inspecting a particular new call. The stronger [Q180](../research/questions/Q180.md) asks for the type before seeing any calls. Commit `992a49c` split on whether *some* lambda produces a normal result. Commit `03a3d26` replaces that existence test with a single substitution of I. This works even for shifted and nested copies in the same argument.
4. For [Q182](../research/questions/Q182.md), test the tempting extension to unrestricted erasure by building a hidden loop from normal parts. A parallel round can erase Δ Δ after developing two children. The positive proof instead requires the erased argument to have become normal. This guard still allows work inside the discarded argument.
5. The combined result in `83c7a44` no longer needs criticality or an Fω typing. Apply it to an alleged critical example only at the end.

## Outcome

[One shared declaration](../research/claims/C205.md) · [Two non-erasing steps](../research/claims/C206.md) · [Erasure limits](../research/claims/C207.md) · [Review and commands](../reviews/2026-12-12-positive-steps.md)

The general case still has to use information from the source typing or another restriction that excludes the raw looping examples. [Q184](../research/questions/Q184.md) asks how far the declaration argument extends when the first round itself copies unfinished computations.
