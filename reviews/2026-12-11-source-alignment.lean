import FrontierResearch.Lowering.CriticalAlignment

/-! The same open program and exact result have two different marked typings.
Only one list of requests can come from a single Fω declaration. -/
namespace SourceAlignmentReview

open FrontierResearch FrontierResearch.Problem5 FrontierResearch.Problem5.Omega FrontierResearch.Lowering
open CriticalDemands CriticalAlignment

private abbrev U := Rigid.unitTy
private abbrev V := Ty.arr U (.arr U U)
private abbrev bot := FreeHeadLowering.bottom
private abbrev I := Term.identity
private abbrev body := Term.app (.app (.var 1) (.var 0)) (.var 0)

private theorem ku : F1.HasKind [] U .star := .all (.arr (.var rfl) (.var rfl))
private theorem kv : F1.HasKind [] V .star := .arr ku (.arr ku ku)

private theorem copyU : BodyReads 1 I [] [] (.var 0) U [U] :=
  .copy (.gen (.lam (.var rfl) (.var rfl (.var rfl))))
private theorem copyV : BodyReads 1 I [] [] (.var 0) V [V] :=
  .copy (.lam ku (.inst (.var rfl ku) ku))

private theorem operator (ka : F1.HasKind [] a .star) :
    BodyReads 1 I [] [] (.var 1) (.arr U (.arr a U)) [] :=
  .other (by decide) (.inst (.var (a := bot) rfl (.all (.var rfl))) (.arr ku (.arr ka ku)))

theorem mixed : Reads 1 body I [] [] U [U,V] := .root (.app (.app (operator kv) copyU) copyV)
theorem equalUses : Reads 1 body I [] [] U [U,U] := .root (.app (.app (operator ku) copyU) copyU)

-- The two mixed requests fail even in Fω, with arbitrary term assumptions on the producer.
theorem incompatible (producer : Omega.HasType [] g I p)
    (a : Omega.HasType [] [p] (.var 0) U) (b : Omega.HasType [] [p] (.var 0) V) : False := by
  have opened := QuantifiedClients.open_at (ks := [.star]) (t := .arr (.var 0) (.var 0))
    (LocalKinding.proper producer) a
  exact NormalInversion.arrow_not_all
    (IdentitySchemes.shared_endpoints producer (by rfl) opened (by rfl) b).sym

theorem mixed_fails : ¬ ClosedCommon I [U,V] := by
  rintro ⟨p,h,calls⟩
  exact incompatible h (calls U (by simp)) (calls V (by simp))

theorem equal_works : ClosedCommon I [U,U] := by
  refine ⟨U,F1.Embedding.hasType_embed F1.polymorphicIdentity,?_⟩
  intro a ha
  have eq : a = U := by simpa using ha
  subst a
  exact HasType.var (i := 0) rfl (F1.Embedding.hasKind_embed ku)

example : F1.HasType [] [bot] (.app (.lam body) I) U :=
  (identity_iff (n := 1) (b := body) (vs := []) (d := []) trivial).mpr ⟨_,equalUses,equal_works⟩

example : F1.HasType [] [bot] (.app (.app (.var 0) I) I) U := mixed.reduct

example {b vs n d t} (ctx : F1.FirstContext d) :
    F1.HasType d (context n) (Splice.apps (.app (.lam b) Term.kestrel) vs) t ↔
      ∃ xs, Reads n b Term.kestrel d vs t xs ∧ ClosedCommon Term.kestrel xs := kestrel_iff ctx

-- Three actual uses. A bad choice for the third request leaves the other
-- two unchanged. The common [U,U,U] trace restores the same original call.
private abbrev three := Term.app body (.var 0)

private theorem threeUses (last : BodyReads 1 I [] [] (.var 0) a [a])
    (ka : F1.HasKind [] a .star) : Reads 1 three I [] [] U [U,U,a] := by
  have k : BodyReads 1 I [] [] (.var 1) (.arr U (.arr U (.arr a U))) [] :=
    .other (by decide) (.inst (.var (a := bot) rfl (.all (.var rfl))) (.arr ku (.arr ku (.arr ka ku))))
  exact .root (.app (.app (.app k copyU) copyU) last)

example : Reads 1 three I [] [] U [U,U,V] := threeUses copyV kv

example : ¬ Common 1 I [U,U,V] := by
  rintro ⟨p,producer,calls⟩
  exact incompatible (F1.Embedding.hasType_embed producer)
    (F1.Embedding.hasType_embed (calls U (by simp))) (F1.Embedding.hasType_embed (calls V (by simp)))

example : F1.HasType [] [bot] (.app (.lam three) I) U := by
  apply (identity_iff (d := []) (b := three) (n := 1) (vs := []) trivial).mpr
  refine ⟨[U,U,U], threeUses copyU ku, U, F1.Embedding.hasType_embed F1.polymorphicIdentity, ?_⟩
  intro a ha
  have eq : a = U := by simpa using ha
  subst a
  exact HasType.var (i := 0) rfl (F1.Embedding.hasKind_embed ku)

end SourceAlignmentReview
