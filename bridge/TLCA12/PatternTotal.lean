import TLCA12.PatternUnique
import TLCA12.SpanTestVisit

/-! A failure would force a sequence of vertices. The distance to the
appropriate threshold drops strictly at every return. -/
namespace TLCA12.Offset.Pattern
variable {V X Y : Type}
namespace Graph
variable {G : Graph V} {x y z a b c d : V} {i j k : Int}
variable {M : Nat} {t u w : Int}
variable {A B : Shape (G.Token M)}

structure Bad (G : Graph V) (M : Nat) where
  v : V
  time : Int
  no : ∀ A, ¬ G.Eval M v time A

namespace Bad

theorem free (p : G.Bad M) : G.Free M p.v p.time := fun c => p.no _ (.cut c)

def Later (p q : G.Bad M) := G.Down p.v (q.time-p.time) q.v

theorem next (p : G.Bad M) : ∃ q, p.Later q := by
  apply Classical.byContradiction
  intro h
  apply p.no _ (.base p.free ?_)
  intro a b u f
  have child (y : V) (e : G.Down p.v (u-p.time) y) : ∃ A, G.Eval M y u A := by
    apply Classical.byContradiction
    intro d
    exact h ⟨⟨y,u,fun A r => d ⟨A,r⟩⟩,e⟩
  obtain ⟨A,l⟩ := child _ f.down.1
  obtain ⟨B,r⟩ := child _ f.down.2
  exact p.no _ (.arr p.free f l r)

theorem Later.trans {p q r : G.Bad M} (a : p.Later q) (b : q.Later r) : p.Later r := by
  unfold Later at *
  rw [show r.time-p.time = (q.time-p.time)+(r.time-q.time) by omega]
  exact a.add b

open Classical in
noncomputable def cost (p : G.Bad M) :=
  if ∃ i, G.Down p.v i p.v ∧ 0 < i then ((M:Int)-p.time).toNat
  else ((M:Int)+p.time).toNat

theorem cheaper (s : G.Safe) {p q : G.Bad M} (a : p.Later q) (h : p.v = q.v) :
    q.cost < p.cost := by
  unfold Later at a
  rw [h] at a
  have r := q.free.inside a
  have k : q.time-p.time ≠ 0 := fun e => s _ (e ▸ a)
  unfold cost
  rw [h]
  split
  · rename_i o
    obtain ⟨_,e,g⟩ := o
    have := s.sameSign e a g
    omega
  · rename_i n
    have : ¬ 0 < q.time-p.time := fun g => n ⟨_,a,g⟩
    omega

theorem absurd (s : G.Safe) {xs : List V} (fin : ∀ v, v ∈ xs) (p : G.Bad M) : False := by
  let f : Nat → G.Bad M := Nat.rec p (fun _ v => v.next.choose)
  have step (n) : (f n).Later (f (n+1)) := (f n).next.choose_spec
  have seq (m n : Nat) (h : m < n) : (f m).Later (f n) := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show m+1 ≤ n from h)
    induction k with
    | zero => exact step m
    | succ k ih => exact (ih (by omega)).trans (step _)
  let P := fun x i n => (f i).v = x ∧ (f i).cost = n
  obtain ⟨_,i,j,_,_,h,⟨a,b⟩,c,d⟩ := SpanTest.Tree.revisit xs P
    (fun i => ⟨(f i).v,fin _,(f i).cost,rfl,rfl⟩)
  have := cheaper s (seq i j h) (a.trans c.symm)
  omega

end Bad

theorem Safe.total (s : G.Safe) {xs : List V} (fin : ∀ v, v ∈ xs) (M : Nat) (x : V) (t : Int) :
    ∃ A, G.Eval M x t A := by
  apply Classical.byContradiction
  intro e
  exact Bad.absurd s fin (M := M) ⟨x,t,fun A h => e ⟨A,h⟩⟩

end Graph
end TLCA12.Offset.Pattern
