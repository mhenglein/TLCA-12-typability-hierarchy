import TLCA12.PairShapeHeight

/-! A simultaneous two-node separation on every wiring without
heights. The receiving substitution and all declarations are fixed. -/
namespace TLCA12.Offset.PairShape
open FomegaCollapse Network Scheme Adapter

variable {V E X : Type} {d : V → List V} {G : Diagram V E X}
  {p : V → Option Tm} {r : Nat}

private def X₀ := Con.var (KVar.top : KVar [.star] .star)

private def expand : KSub [.star] [.star]
  | _, .top => .arr X₀ X₀
  | _, .old x => nomatch x

private def Tiny (d : V → List V) (v : V) (t : Tm) :=
  t = Network.identity ∨ ∃ i u, (d v)[i]? = some u ∧ t = .lam (.var (i+1))

private theorem tiny {m : V → Tm} (ok : ∀ v, Tiny G.d v (m v)) (r : Nat) :
    One G (fun v => some (m v)) r := by
  have hx : X₀.Fits r := Nat.zero_le _
  refine ⟨[.star],expand,fun _ => .arr X₀ X₀,fun _ => X₀,?_,fun ⦃_⦄ _ h => h,?_,
    fun _ => ⟨hx,hx⟩,fun _ => hx,?_,fun _ => .var rfl ⟨hx,hx⟩⟩
  · intro j hj
    obtain rfl : j = .star := by simpa using hj
    exact Nat.zero_le _
  · intro i x _
    cases x with
    | top => exact ⟨hx,hx⟩
    | old y => cases y
  · intro v t ht
    cases ht
    rcases ok v with eq|⟨i,u,he,eq⟩
    · rw [eq]
      exact .lam (.var rfl hx) hx
    · rw [eq]
      simp only [Diagram.d,List.getElem?_map,Option.map_eq_some_iff] at he
      obtain ⟨e,g,_⟩ := he
      exact .lam (.var (by simp [g]) hx) hx

theorem small (G : Diagram V E X) (bad : ¬ Heights G.d) :
    ∃ m : V → Tm, (∀ v, (m v).Normal ∧ (m v).nodes = 2) ∧
      (∀ i, One G (fun v => some (m v)) i) ∧ ¬ Unbounded G.d (fun v => some (m v)) := by
  classical
  obtain ⟨R,⟨v₀,start⟩,next⟩ := endless bad
  have select (v : V) : ∃ t : Tm, Tiny G.d v t ∧
      (R v → ∃ i u, (G.d v)[i]? = some u ∧ R u ∧ t = .lam (.var (i+1))) := by
    by_cases b : R v
    · obtain ⟨u,h,live⟩ := next v b
      obtain ⟨i,slot⟩ := List.mem_iff_getElem?.mp h
      exact ⟨_,.inr ⟨i,u,slot,rfl⟩,fun _ => ⟨i,u,slot,live,rfl⟩⟩
    · exact ⟨Network.identity,.inl rfl,fun e => (b e).elim⟩
  obtain ⟨m,hm⟩ := Classical.axiomOfChoice select
  refine ⟨m,?_,tiny (fun v => (hm v).1),?_⟩
  · intro v
    rcases (hm v).1 with e|⟨i,u,_,e⟩ <;> rw [e] <;> exact ⟨trivial,rfl⟩
  · rintro ⟨K,A,sol⟩
    have impossible (n) (v) (h : R v) (eq : Spine.value (A v) = n) : False := by
      induction n using Nat.strongRecOn generalizing v with
      | ind n ih =>
        obtain ⟨i,u,slot,live,e⟩ := (hm v).2 h
        obtain ⟨_,term⟩ := (sol v (m v) rfl).finite_order
        rw [e] at term
        have lt := MinBound.balance term (A := A u) (i := i) (by simp [slot])
          (.lam .here)
        exact ih _ (show Spine.value (A u) < n by omega) u live rfl
    exact impossible _ v₀ start rfl

end TLCA12.Offset.PairShape
