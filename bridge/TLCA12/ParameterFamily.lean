import TLCA12.ParameterDelay

/-! The existing tests with the context fixed. The number of entries
counts free parameters, regardless of kind or the number of occurrences. -/
namespace TLCA12.Offset.Pattern.Parameter
open FomegaCollapse Spine Scheme SpanTest
variable {K : List Kind} {s t : KSub K K}

variable {X : Type} {ps : Pairs X} {a b : Form X} {n r : Nat}

def Equations (ps : Pairs X) (r : Nat) (K : List Kind) :=
  ∃ (f : X → Ty K) (s t : KSub K K),
    Bounded r K ∧ (∀ x, (f x).Fits r) ∧ KSub.Fits r s ∧ KSub.Fits r t ∧
    Commute s t ∧ ∀ a b, (a,b) ∈ ps → Pairs.Holds f s t a b

def Usage (a b : Form X) (r : Nat) (K : List Kind) :=
  ∃ (f : X → Ty K) (s t : KSub K K),
    Bounded r K ∧ (∀ x, (f x).Fits r) ∧ KSub.Fits r s ∧ KSub.Fits r t ∧
    Commute s t ∧ Ranked r [(a.read f).sub s] (.var 0) ((b.read f).sub t)

theorem equations_iff : ps.Solvable r ↔ ∃ K, Equations ps r K := Iff.rfl

theorem usage_iff : Pairs.Test a b r ↔ ∃ K, Usage a b r K := Iff.rfl

theorem Equations.use (v : Equations [(a,b)] r K) : Usage a b r K := by
  obtain ⟨f,s,t,d,u,fs,ft,c,h⟩ := v
  exact ⟨f,s,t,d,u,fs,ft,c,(Ranked.var rfl ((Form.read.ok u a).sub fs)).conv
    (h _ _ List.mem_cons_self) ((Form.read.ok u b).sub ft)⟩

theorem family_lower (le : r ≤ 1) (e : Equations [(lhs n,rhs n)] r K) :
    2^n ≤ K.length := by
  obtain ⟨f,s,t,d,_,_,_,c,h⟩ := e
  exact lower (fun j l => Nat.le_trans (d j l) le) c (h _ _ List.mem_cons_self)

theorem usage_lower (le : r ≤ 1) (hn : 0 < n) (v : Usage (lhs n) (rhs n) r K) :
    2^n ≤ K.length := by
  obtain ⟨f,s,t,d,_,_,_,c,h⟩ := v
  exact lower_use (fun j l => Nat.le_trans (d j l) le) c hn h

theorem family_nonempty (e : Equations [(lhs n,rhs n)] r K) : 1 ≤ K.length := by
  cases K with
  | nil =>
    obtain ⟨f,s,t,_,_,_,_,c,h⟩ := e
    have := lower (K := []) (n := n) (s := s) (t := t) (f := f)
      (by simp [Bounded]) c (h _ _ List.mem_cons_self)
    exact (Nat.not_lt_of_le this (Nat.pow_pos (by decide))).elim
  | cons => exact Nat.succ_pos _

theorem usage_nonempty (hn : 0 < n) (v : Usage (lhs n) (rhs n) r K) :
    1 ≤ K.length := by
  obtain ⟨f,s,t,d,u,fs,ft,c,h⟩ := v
  apply family_nonempty (n := n) (r := r)
  refine ⟨f,s,t,d,u,fs,ft,c,?_⟩
  intro a b g
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp g)
  exact from_use hn h

theorem reads {f g : Nat → Ty K} (h : ∀ i, i ≤ n → f i = g i) :
    (lhs n).read f = (lhs n).read g ∧ (rhs n).read f = (rhs n).read g := by
  induction n with
  | zero => simp only [lhs,rhs,Form.read,h 0 (Nat.le_refl _),and_self]
  | succ n ih =>
    obtain ⟨u,v⟩ := ih (fun i a => h i (Nat.le_succ_of_le a))
    simp only [lhs,rhs,Form.read,u,v,h _ (Nat.le_refl _),and_self]

/-- At a wrapping step with delay d, choose the new hole to be the old
left side after d steps. The inner equation has delay 2d. -/
theorem wrap {A : Ty K} (fs : KSub.Fits r s) (ok : A.Fits r) {d : Nat}
    (u : (iterate s (d * 2^n) A).Conv (.arr A A)) :
    ∃ f : Nat → Ty K, (∀ i, (f i).Fits r) ∧
      (iterate s d ((lhs n).read f)).Conv ((rhs n).read f) := by
  induction n generalizing d with
  | zero =>
    rw [Nat.pow_zero,Nat.mul_one] at u
    exact ⟨fun _ => A,fun _ => ok,u⟩
  | succ n ih =>
    rw [Nat.pow_succ',← Nat.mul_assoc,Nat.mul_two] at u
    obtain ⟨f,w,e⟩ := ih u
    let M := iterate s d ((lhs n).read f)
    let g := fun i => if i = n+1 then M else f i
    have h := reads (n := n) (f := g) (g := f)
      (fun i p => ite_eq_right (by omega))
    refine ⟨g,?_,?_⟩
    · intro i
      dsimp only [g]
      split
      · exact iterate_fits (Form.read.ok w _) fs _
      · exact w i
    · have m : g (n+1) = M := ite_eq_left rfl
      simp only [lhs,rhs,Form.read,h.1,h.2,m,Graph.Observe.arr,M,iter_add]
      exact .arr (.refl _) e

theorem of_cycle {A : Ty K} (low : Bounded r K) (fs : KSub.Fits r s) (ok : A.Fits r)
    (u : (iterate s (2^n) A).Conv (.arr A A)) :
    Equations [(lhs n,rhs n)] r K := by
  obtain ⟨f,w,e⟩ := wrap (d := 1) (n := n) fs ok (by rw [Nat.one_mul]; exact u)
  refine ⟨f,s,KSub.identity,low,w,fs,fun ⦃_⦄ _ h => h,?_,?_⟩
  · intro Z
    rw [Con.sub_id,Con.sub_id]
    exact .refl _
  · intro a b h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h)
    rw [Pairs.Holds,Con.sub_id]
    exact e

end TLCA12.Offset.Pattern.Parameter
