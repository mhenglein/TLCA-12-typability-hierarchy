import TLCA12.SpanTestSlots

/-! We need to realize each action only on the finitely many parameters of the common source types. -/
namespace TLCA12.Offset.SpanTest
open FomegaCollapse Scheme Tree

variable {X Y : Type} {K W P Q : List Kind} {i : Kind} {n : Nat}

def leaves : Tree X → List X
  | .leaf x => [x]
  | .idx _ => []
  | .arr A B => leaves A ++ leaves B
  | .all A => leaves A

theorem render.leavesEq {f g : X → Ty K} (b : Nat → Ty K) (T : Tree X)
    (e : ∀ x ∈ leaves T, f x = g x) : render f b T = render g b T := by
  induction T generalizing K with
  | leaf x => exact e x List.mem_cons_self
  | idx => rfl
  | arr _ _ a d =>
    rw [render,render,a b (g := g) (fun x h => e x (List.mem_append_left _ h)),
      d b (g := g) (fun x h => e x (List.mem_append_right _ h))]
  | all _ a =>
    rw [render,render]
    congr 1
    apply a
    intro x h
    rw [higher,higher,e x h]

def label : Name X → Label X
  | .inl z | .inr z => z

def support {w : Tree.Pair X} (v : Solution w) :=
  w.xs.flatMap fun x => (leaves (v.f x)).map label

theorem support.mem {w : Tree.Pair X} (v : Solution w) (x : X) {z : Name X}
    (h : z ∈ leaves (v.f x)) : label z ∈ support v :=
  List.mem_flatMap.mpr ⟨x,w.fin x,List.mem_map.mpr ⟨z,h,rfl⟩⟩

theorem implements {w : Tree.Pair X} (v : Solution w) (m : Name X → Ty K)
    (u : KSub K K) (a : Action (Name X)) (ok : ∀ z, Closed 0 (a z))
    (agree : ∀ z, label z ∈ support v → (m z).sub u = write m (a z)) (x : X) :
    (write m (v.f x)).sub u = write m (Tree.act a (v.f x)) := by
  rw [write.sub,write.actTree _ ok]
  exact render.leavesEq _ _ (fun z e => agree z (support.mem v x e))

theorem extend.outerVar (d : KSub P P) (Q : List Kind) (x : KVar P i) :
    extend d Q (outer P Q x) = (d x).ren (outer P Q) := by
  induction Q with
  | nil =>
    rw [Con.ren_eq_sub]
    exact (Con.sub_id _).symm
  | cons j Q ih =>
    change (extend d Q (outer P Q x)).ren KRen.wk = _
    rw [ih,Con.ren_ren]
    rfl

theorem extend.weaken (d : KSub P P) (Q : List Kind) (T : Ty P) :
    (T.ren (outer P Q)).sub (extend d Q) = (T.sub d).ren (outer P Q) := by
  rw [Con.ren_sub,Con.sub_ren]
  congr 1
  funext i x
  exact extend.outerVar _ _ _

end TLCA12.Offset.SpanTest
