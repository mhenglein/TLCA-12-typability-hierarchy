import TLCA12.PatternGraph

/-! Eliminate vertices without adding an empty path on the diagonal.
A pivot admits arbitrarily many visits in one step. -/
namespace TLCA12.Offset.Pattern.Decision
variable {V : Type} {x y z a b c d v u : V} {i j k l : Int}

abbrev Language := Int → Prop
abbrev Matrix (V : Type) := V → V → Language

inductive Star (P : Language) : Int → Prop
  | nil : Star P 0
  | cons {i j : Int} : P i → Star P j → Star P (i+j)

theorem Star.join {P : Language} (a : Star P i) (b : Star P j) : Star P (i+j) := by
  induction a with
  | nil => simpa
  | cons p _ ih => rw [Int.add_assoc]; exact .cons p ih

def Pivot (R : Matrix V) (v : V) : Matrix V :=
  fun x y k => R x y k ∨ ∃ a b c, R x v a ∧ Star (R v v) b ∧ R v y c ∧ k = a+b+c

def Closed (R : Matrix V) (v : V) :=
  ∀ ⦃x y i j⦄, R x v i → R v y j → R x y (i+j)

variable {R S : Matrix V}

theorem Pivot.incoming (h : Pivot R v x v i) :
    ∃ a b, R x v a ∧ Star (R v v) b ∧ i = a+b := by
  rcases h with h|⟨a,b,c,f,g,t,rfl⟩
  · exact ⟨i,0,h,.nil,by omega⟩
  · exact ⟨a,c+b,f,.cons t g,by omega⟩

theorem Pivot.outgoing (h : Pivot R v v y j) :
    ∃ a b, Star (R v v) a ∧ R v y b ∧ j = a+b := by
  rcases h with h|⟨a,b,c,f,g,t,rfl⟩
  · exact ⟨0,j,.nil,h,by omega⟩
  · exact ⟨a+b,c,.cons f g,t,rfl⟩

theorem pivot_closed (R : Matrix V) (v : V) : Closed (Pivot R v) v := by
  intro x y i j a b
  obtain ⟨m,n,f,g,rfl⟩ := a.incoming
  obtain ⟨k,l,h,t,rfl⟩ := b.outgoing
  exact Or.inr ⟨m,n+k,l,f,g.join h,t,by omega⟩

theorem Closed.keep (h : Closed R u) (v : V) : Closed (Pivot R v) u := by
  intro x y i j a b
  rcases a with p|⟨p,q,r,f,g,w,rfl⟩ <;> rcases b with t|⟨s,t,l,d,e,k,rfl⟩
  · exact .inl (h p t)
  · exact .inr ⟨_,_,_,h p d,e,k,by omega⟩
  · exact .inr ⟨_,_,_,f,g,h w t,by omega⟩
  · exact .inr ⟨_,_,_,f,g.join (.cons (h w d) e),k,by omega⟩

def Elim (R : Matrix V) : List V → Matrix V
  | [] => R
  | v :: xs => Pivot (Elim R xs) v

theorem Elim.closed {xs : List V} (m : v ∈ xs) : Closed (Elim R xs) v := by
  induction xs with
  | nil => cases m
  | cons u xs ih =>
    rcases List.mem_cons.mp m with rfl | q
    · exact pivot_closed _ _
    · exact (ih q).keep _

theorem Elim.base (h : R x y k) (xs : List V) : Elim R xs x y k := by
  induction xs with
  | nil => exact h
  | cons _ _ ih => exact .inl ih

theorem Elim.le (inc : ∀ ⦃x y k⦄, R x y k → S x y k) (cl : ∀ v, Closed S v)
    {xs : List V} (h : Elim R xs x y k) : S x y k := by
  induction xs generalizing x y k with
  | nil => exact inc h
  | cons v xs ih =>
    rcases h with p | ⟨a,b,c,p,q,r,rfl⟩
    · exact ih p
    have go {i j : Int} (f : Star (Elim R xs v v) i) (g : S v y j) : S v y (i+j) := by
      induction f with
      | nil => simpa
      | cons h _ w => rw [Int.add_assoc]; exact cl v (ih h) w
    rw [Int.add_assoc]
    exact cl v (ih p) (go q (ih r))

end TLCA12.Offset.Pattern.Decision
