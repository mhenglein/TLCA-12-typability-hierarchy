import FomegaCollapse

/-!
Small lower-bound groundwork for closed normal endomorphism witnesses.

The first structural case is useful independently of any size argument: a
single leading lambda whose normal body is neutral can always use the order-0
bottom type as its endotype.  This is deliberately stated for `EndAt`, not
for ordinary typability, so it does not silently turn the general minimality
question into the already-known normal-term typability theorem.
-/
namespace TLCA12.MinBound

open FomegaCollapse
open FomegaCollapse.Tm

private def bottom (V : List Kind) : Con V .star :=
  .all .star (.var .top)

private theorem bottom_fits (V : List Kind) : (bottom V).Fits 0 := by
  simp [bottom, Con.Fits, Kind.order]

private theorem normal_aux (m : Tm) (n : Nat) (hn : m.Normal) (hc : m.Below n) :
    ∃ A, Ranked 0 (List.replicate n (bottom [])) m A ∧
      ((∀ b, m ≠ .lam b) → ∀ B, B.Fits 0 →
        Ranked 0 (List.replicate n (bottom [])) m B) := by
  induction m generalizing n with
  | var i =>
    have ht : Ranked 0 (List.replicate n (bottom [])) (.var i) (bottom []) :=
      .var (by simp [show i < n from hc]) (bottom_fits _)
    exact ⟨_, ht, fun _ B hb => .inst B ht hb⟩
  | ap f x ih jh =>
    obtain ⟨A,ha,_⟩ := jh n hn.2.1 hc.2
    obtain ⟨_,_,hf⟩ := ih n hn.1 hc.1
    have use (B : Con [] .star) (hb : B.Fits 0) :
        Ranked 0 (List.replicate n (bottom [])) (.ap f x) B :=
      .ap (hf hn.2.2 (.arr A B) ⟨ha.fits,hb⟩) ha
    exact ⟨_, use _ (bottom_fits _), fun _ => use⟩
  | lam t ih =>
    obtain ⟨A,ha,_⟩ := ih (n+1) hn hc
    rw [List.replicate_succ] at ha
    exact ⟨_,.lam ha (bottom_fits _),fun h => (h t rfl).elim⟩

theorem neutral_endAt_zero {m : Tm} (hc : (.lam m : Tm).Below 0)
    (hn : (.lam m : Tm).Normal) (hneutral : ∀ b, m ≠ .lam b) :
    EndAt 0 (.lam m) := by
  change m.Normal at hn
  change m.Below 1 at hc
  obtain ⟨_, _, flex⟩ := normal_aux m 1 hn hc
  have hm := flex hneutral (bottom []) (bottom_fits [])
  have hm' : Ranked 0 [bottom []] m (bottom []) := by simpa using hm
  exact ⟨[], bottom [], .lam hm' (bottom_fits [])⟩

end TLCA12.MinBound
