import TLCA12.SpanTestRender

/-! Capture avoidance for substitution of both constructors and tree leaves. -/
namespace TLCA12.Offset.SpanTest
open FomegaCollapse Scheme Tree

variable {X Y : Type} {K W P Q : List Kind} {i : Kind} {n : Nat}

theorem render.sub (f : X → Ty K) (b : Nat → Ty K) (u : KSub K W) (A : Tree X) :
    (render f b A).sub u = render (fun x => (f x).sub u) (fun i => (b i).sub u) A := by
  induction A generalizing K W with
  | leaf | idx => rfl
  | arr _ _ a c => rw [render,Con.sub,a,c,render]
  | all _ a =>
    rw [render,Con.sub,a,render]
    congr 2
    · funext x
      rw [higher,higher,Con.ren_sub,Con.sub_ren]
      rfl
    · funext i
      cases i with
      | zero => rfl
      | succ i =>
        rw [deeper,deeper,Con.ren_sub,Con.sub_ren]
        rfl

theorem write.sub (f : X → Ty K) (u : KSub K W) (A : Tree X) :
    (write f A).sub u = write (fun x => (f x).sub u) A := by
  unfold write
  rw [render.sub]
  rfl

theorem write.ren (f : X → Ty K) (r : KRen K W) (A : Tree X) :
    (write f A).ren r = write (fun x => (f x).ren r) A := by
  simp only [Con.ren_eq_sub,write.sub]

theorem render.actTree (f : Y → Ty K) (b : Nat → Ty K) {a : X → Tree Y}
    (ok : ∀ x, Closed 0 (a x)) (T : Tree X) :
    render f b (Tree.act a T) = render (fun x => write f (a x)) b T := by
  induction T generalizing K with
  | leaf x => exact render.closed _ _ (ok x)
  | idx => rfl
  | arr _ _ g h => rw [Tree.act,render,g,h,render]
  | all _ g =>
    rw [Tree.act,render,render,g]
    congr 2
    funext x
    rw [higher,write.ren]
    rfl

theorem write.actTree (f : Y → Ty K) {a : X → Tree Y}
    (ok : ∀ x, Closed 0 (a x)) (T : Tree X) :
    write f (Tree.act a T) = write (fun x => write f (a x)) T :=
  render.actTree _ _ ok _

end TLCA12.Offset.SpanTest
