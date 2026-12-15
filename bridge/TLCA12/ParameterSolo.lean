import TLCA12.ParameterHalf

/-! The hierarchy persists when both sides of the comparison are
required to leave the right-hand type unchanged. The two sequences
of maxima are defined separately. -/
namespace TLCA12.Offset.Pattern.Parameter.Arity
open FomegaCollapse Scheme SpanTest Mismatch
variable {V W Z K : List Kind} {i j k : Kind} {r n : Nat}

variable {m b : Nat}

def Solo (r n : Nat) := ∃ i, Allowed i ∧ Fixed [(lhs n,rhs n)] r [i]

def SoloUse (r n : Nat) := ∃ i, Allowed i ∧ FixedUse (lhs n) (rhs n) r [i]

theorem Solo.forget (v : Solo r n) : Depth r n := by
  obtain ⟨i,g,p⟩ := v
  exact ⟨i,g,p.forget⟩

theorem solo_zero (r : Nat) : Solo r 0 := by
  obtain ⟨K,h,v⟩ := fixed_cycle 0 0
  obtain ⟨i,p⟩ := List.length_eq_one_iff.mp h
  subst K
  have a : i.order ≤ 0 := by
    obtain ⟨_,_,d,_⟩ := v
    exact d _ List.mem_cons_self
  obtain rfl := ground (Nat.eq_zero_of_le_zero a)
  exact ⟨_,.atom,v.raise (Nat.zero_le r)⟩

theorem solo_iff (r n : Nat) : SoloUse r n ↔ Solo r n := by
  constructor
  · rintro ⟨i,q,v⟩
    cases n with
    | zero => exact solo_zero _
    | succ n => exact ⟨i,q,v.exposed (Nat.succ_pos _)⟩
  · rintro ⟨i,q,v⟩
    exact ⟨i,q,v.use⟩

theorem Solo.prev (w : Solo r (n+1)) : Solo r n := by
  obtain ⟨i,g,f,s,d,u,fs,h⟩ := w
  have v := h _ _ List.mem_cons_self
  simp only [lhs,rhs,Form.read,Con.sub] at v
  refine ⟨i,g,f,sq s,d,u,fs.comp fs,?_⟩
  intro a b e
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp e)
  rw [sq_sub]
  exact (v.arr_inj.1.sub s).trans v.arr_inj.2

theorem Solo.down (w : Solo r n) (e : m ≤ n) : Solo r m := by
  induction e with
  | refl => exact w
  | step _ ih => exact ih w.prev

theorem Solo.next (w : Solo r n) (l : 1 ≤ r) : Solo (r+1) (n+1) := by
  by_cases h : 2 ≤ r
  · obtain ⟨i,g,v⟩ := w
    have a : i.order ≤ r := by
      obtain ⟨_,_,d,_⟩ := v
      exact d _ List.mem_cons_self
    obtain ⟨p⟩ := universal g a (Nat.le_refl _)
    obtain ⟨T⟩ := table h
    have z := p.fixed (Nat.le_of_eq (U_order r)) v
    exact ⟨_,U_allowed _,T.fixed_double (Nat.le_of_eq (U_order _)) (z.raise (Nat.le_succ _))⟩
  · have e := w.forget.base (by omega)
    subst n
    exact ⟨bank .star 1,.one (.two .atom .atom),fixed_binary _ (by omega)⟩

def SoloCut (r m : Nat) := ∀ n, Solo r n ↔ n ≤ m

theorem solo_threshold (r : Nat) : ∃ m, SoloCut r m := by
  obtain ⟨b,h⟩ := threshold r
  suffices ∀ k, (∀ n, Solo r n → n ≤ k) → ∃ m, SoloCut r m from
    this b (fun n w => (h n).mp w.forget)
  intro k
  induction k with
  | zero => exact fun e => ⟨0,fun n => ⟨e n,(solo_zero r).down⟩⟩
  | succ k ih =>
    intro e
    by_cases u : Solo r (k+1)
    · exact ⟨_,fun n => ⟨e n,u.down⟩⟩
    · apply ih
      intro n w
      have v := e n w
      have z : n ≠ k+1 := fun eq => u (eq ▸ w)
      omega

theorem solo_increasing (l : 1 ≤ r) (a : SoloCut r m) (z : SoloCut (r+1) b) : m < b :=
  (z (m+1)).mp (((a m).mpr (Nat.le_refl _)).next l)

theorem solo_strict (r : Nat) (l : 1 ≤ r) :
    ∃ n, 0 < n ∧ SoloUse (r+1) n ∧ ∀ k ≤ r, ¬ SoloUse k n := by
  obtain ⟨m,h⟩ := solo_threshold r
  refine ⟨m+1,Nat.succ_pos _,(solo_iff _ _).mpr (((h m).mpr (Nat.le_refl _)).next l),?_⟩
  intro k e a
  obtain ⟨i,g,w⟩ := (solo_iff _ _).mp a
  exact Nat.not_succ_le_self m ((h _).mp ⟨i,g,w.raise e⟩)

end TLCA12.Offset.Pattern.Parameter.Arity
