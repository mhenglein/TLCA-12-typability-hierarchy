# Review of three monomorphic tests with repeated targets

The general theorem was compiled at `73421a4842182cee80122877deb69784b008d6d2`. The shorter concrete witness at `847914e993a38d015283f802213eef1febc2d06c` uses that theorem. [General theorem](https://github.com/mhenglein/TLCA-12-typability-hierarchy/blob/73421a4842182cee80122877deb69784b008d6d2/formal/FrontierResearch/Lowering/PackedObservationFamily.lean) · [Concrete witness](https://github.com/mhenglein/TLCA-12-typability-hierarchy/blob/847914e993a38d015283f802213eef1febc2d06c/formal/FrontierResearch/Lowering/RepeatedPackedObservation.lean)

A separate implementation proved the sharp example without using the three-test theorem. Its first two rows force a unary decoder to agree with the identity at two distinct proper points and hence everywhere. On the third row the two required arrow trees differ. The worker built and elaborated that witness at `111d26072b65f5c62e678a23ae9171ce11c4f962`. [Independent derivation](https://github.com/mhenglein/TLCA-12-typability-hierarchy/blob/111d26072b65f5c62e678a23ae9171ce11c4f962/formal/FrontierResearch/Lowering/RepeatedPackedObservation.lean)

A separate reader compared C114 with the pinned general theorem. They verified that stored points are arbitrary, leaves can repeat, and the representative list is drawn from the actual targets. They checked that its length bounds every three-row decoder and that the matching first-order decoder works on every input.

The integrator's [short replay client](2026-12-11-three-observations-client.lean) takes the targets U,U,V with U = ∀X.X→X and V = ∀Z.U. If all three rows passed with one stored point, that point would be convertible to both U and V. The client also reconstructs every row with two stored points. From `formal/`, build `FrontierResearch.Lowering.RepeatedPackedObservation` and run `lake env lean ../reviews/2026-12-11-three-observations-client.lean`.

The result concerns nonempty right-nested arrows whose leaves are observations at universal types. A different observer shape or arbitrary shared term declarations require further proof.
