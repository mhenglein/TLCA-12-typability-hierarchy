# How many free parameters does a solution need?

Question [#304](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/304). Start from [C330](../research/claims/C330.md) and [C331](../research/claims/C331.md). Count entries in the shared finite kind context. A bound on entries does not bound their arities, the total size of fillings or action images, or proof size. Peng's unrestricted collapse allows the result, the assumptions and their sharing to change.

## Route before implementation

Try to prove that for any two commuting substitutions s,t on a context K of order at most one, all proper types have at most |K| nonconstant profiles. Use Peng's spine interpretation v, which follows the right child of arrows and interprets bound parameters of universal types by zero. Consider v(T s^i t^j) modulo an eventual additive constant on a quadrant. A representative for a parameter H is H applied to zero-valued closed arguments.

The initial idea used a left spine and fresh proper markers. A two-interpretation argument may avoid the extension of the kind context entirely. Compare an application of H with H applied to dummy arguments. If at some powers the values differ, an actual argument was selected up to a constant amount that persists under every further substitution. Prove this by a logical relation on the two interpretations, testing all related inputs at function kinds. At proper kind allow equality at zero or a persistent additive difference from some previously classified argument. Free variables at zero on any arguments still give zero. Universals bind semantic zero. For the classification itself use a second logical relation. All inputs to a free parameter of order at most one have proper kind. Try to leave internal kinds unrestricted. Commutation should be needed only to reorder powers on actual proper types.

A delayed equation with shift d > 0 and one exposed arrow on the right spine should force at least d different nonconstant profiles. Take d consecutive points on a diagonal. If a displacement 0 < k < d gives additive difference h on all future points, take d such displacements and compare k displacements of length d. Then dh = k, impossible. Test this also for general right-spine increments.

Double a link by a fork on either side with a shared middle child. Repeat n times and end with a single fork duplicating the opposite side, for a return of weight 2^n. Aim at exactly 2^n parameters at orders zero and one, and one parameter at order two via a selector. Investigate smaller arities separately. Preserve context size in the translation of fork equations to requests using fresh names. Check the reverse transfer using commutation only on proper types. Collect into one variable judgement with visible arrows at both roots.

All statements here are targets pending verification. Test n = 0, unused or closed contexts, rigid terminals, erasing parameters, unbounded arity, repeated arguments, substitution under binders and equality up to conversion. Require independent adversarial checks of both directions and proper attribution before promotion.

## Draft checkpoint for resumption · 14 December

This is unfinished work on `codex/p12-parameters`, based on [6517d59](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/6517d59a41fcc56c4935db0b30eda6e0943d6ad2). Nothing here changes the solved original problem. No exponential separation is claimed yet.

* [ParameterRelation](../bridge/TLCA12/ParameterRelation.lean) and [ParameterPowers](../bridge/TLCA12/ParameterPowers.lean) provide the two-interpretation rule and commuting iteration on actual proper types. [ParameterProfile](../bridge/TLCA12/ParameterProfile.lean) and [ParameterCapacity](../bridge/TLCA12/ParameterCapacity.lean) prove that in a finite context of order at most one, every proper type eventually has the spine value of a parameter tested on zeros, plus a constant, or is eventually constant. Only the context is bounded in this theorem.
* [ParameterDiagonal](../bridge/TLCA12/ParameterDiagonal.lean) proves a separate numerical obstruction. If a shift of d contributes one, no smaller positive shift has a constant integer difference. Two distinct columns indexed by Fin d cannot share a representative. None can be eventually constant.
* All five modules passed local Lean 4.36.0 with `-j1 -DwarningAsError=true` using existing compiled dependencies. The axiom query for `TLCA12.Offset.Pattern.Parameter.capacity` showed only propext, Classical.choice and Quot.sound. Full dependency audits, fresh replay, independent review of the new proofs, paper and integration remain outstanding. To resume in bridge, build `lake build TLCA12.ParameterDiagonal` with one worker.

Next combine the two theorems. Apply capacity to T after i and d−i powers, reindex by walk_walk and use Represent.ne_zero and Represent.same to inject Fin d into the slots of K. Count slots by induction on K.

The independent reader suggested a simpler single pair. Start with (X, X→X) and wrap (L,R) as (L→M, M→R) with a fresh M each time. Cancellation and commutation should double the powers at each of n layers, leaving Bσ^(2^n) ≡ Bτ^(2^n) → Bτ^(2^n). This avoids a separate graph transfer. For attainment with τ the identity, cycle d proper parameters, duplicating at wraparound. Try an order-two parameter applied to a d-way selector for the upper bound. Preserve the exact context in both directions. The arity and witness syntax still matter separately. Compare the existing semi-unification literature before priority claims.

Work paused by request. No current writer retains these five modules or this note. Recheck [#304](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/304), the branch and current main before taking ownership.
