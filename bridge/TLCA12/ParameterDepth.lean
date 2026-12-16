import TLCA12.ParameterDouble

/-! Fix one free entry, and the same recursive arity restriction
at every order. Solvable depths form an initial segment. -/
namespace TLCA12.Offset.Pattern.Parameter.Arity
open FomegaCollapse Spine Scheme SpanTest Mismatch
variable {V W Z K : List Kind} {i j k : Kind} {r n : Nat}

variable {X : Type} {ps : Pairs X} {m : Nat}

def Possible (ps : Pairs X) (r : Nat) :=
  ∃ i, Allowed i ∧ Equations ps r [i]

def Depth (r n : Nat) := Possible [(lhs n,rhs n)] r

def UseDepth (r n : Nat) := ∃ i, Allowed i ∧ Usage (lhs n) (rhs n) r [i]

theorem Possible.raise (u : Possible ps r) (l : r ≤ m) : Possible ps m := by
  obtain ⟨i,q,e⟩ := u
  exact ⟨i,q,e.raise l⟩

theorem canonical (ps : Pairs X) (r : Nat) :
    Possible ps r ↔ Equations ps r [U r] := by
  constructor
  · rintro ⟨j,g,u⟩
    have l : j.order ≤ r := by
      obtain ⟨_,_,_,d,_⟩ := u
      exact d j List.mem_cons_self
    obtain ⟨v⟩ := universal g l (Nat.le_refl _)
    exact v.transport (Nat.le_of_eq (U_order r)) u
  · intro h
    exact ⟨_,U_allowed _,h⟩

theorem zero_depth (r : Nat) : Depth r 0 := by
  obtain ⟨K,h,v⟩ := ground_family 0 0
  obtain ⟨k,p⟩ := List.length_eq_one_iff.mp h
  subst K
  have a : k.order ≤ 0 := by
    obtain ⟨_,_,_,d,_⟩ := v
    exact d _ List.mem_cons_self
  obtain rfl := ground (Nat.eq_zero_of_le_zero a)
  exact ⟨_,.atom,v.raise (Nat.zero_le r)⟩

theorem use_iff (r n : Nat) : UseDepth r n ↔ Depth r n := by
  constructor
  · rintro ⟨j,q,f,s,t,d,u,fs,ft,h,v⟩
    by_cases e : n = 0
    · exact e ▸ zero_depth r
    refine ⟨j,q,f,s,t,d,u,fs,ft,h,?_⟩
    intro a b z
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp z)
    exact from_use (by omega : 0 < n) v
  · rintro ⟨j,q,e⟩
    exact ⟨_,q,e.use⟩

def sq (s : KSub K K) : KSub K K := fun ⦃_⦄ x => (s x).sub s

theorem sq_sub (s : KSub K K) (a : Ty K) : a.sub (sq s) = iterate s 2 a :=
  (Con.sub_sub a s s).symm

theorem Depth.prev (v : Depth r (n+1)) : Depth r n := by
  obtain ⟨j,g,f,s,t,d,u,fs,ft,h,p⟩ := v
  have w : Delay s t 1 ((lhs (n+1)).read f) ((rhs (n+1)).read f) :=
    p _ _ List.mem_cons_self
  simp only [lhs,rhs,Form.read] at w
  refine ⟨j,g,f,sq s,sq t,d,u,fs.comp fs,ft.comp ft,?_,?_⟩
  · intro A
    simp only [sq_sub]
    exact (commute_iter h A _ _).symm
  · intro a b z
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp z)
    rw [Pairs.Holds,sq_sub,sq_sub]
    exact w.split.1.chain h w.split.2

theorem Depth.down (v : Depth r n) (e : m ≤ n) : Depth r m := by
  induction e with
  | refl => exact v
  | step _ ih => exact ih v.prev

end TLCA12.Offset.Pattern.Parameter.Arity
