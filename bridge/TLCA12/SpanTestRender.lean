import TLCA12.SpanTestTreeFactor
import TLCA12.SpanTestFactor

/-! Interpret trees in a kind context. The second environment handles local de Bruijn indices. -/
namespace TLCA12.Offset.SpanTest
open FomegaCollapse Scheme Tree

variable {X Y : Type} {K W P Q : List Kind} {i : Kind} {n : Nat}

abbrev Ty (K : List Kind) := Con K .star
abbrev Var (K : List Kind) := KVar K .star

def defaultTy (K : List Kind) : Ty K := .all .star (.var .top)

def higher (f : X → Ty K) : X → Ty (.star :: K) := fun x => (f x).ren KRen.wk

def deeper (b : Nat → Ty K) : Nat → Ty (.star :: K)
  | 0 => .var .top
  | i+1 => (b i).ren KRen.wk

def render : {K : List Kind} → (X → Ty K) → (Nat → Ty K) → Tree X → Ty K
  | _,f,_,.leaf x => f x
  | _,_,b,.idx n => b n
  | _,f,b,.arr A B => .arr (render f b A) (render f b B)
  | _,f,b,.all A => .all .star (render (higher f) (deeper b) A)

def write (f : X → Ty K) := render f (fun _ => defaultTy K)

variable {f : X → Ty K} {b : Nat → Ty K} {T : Tree X}

theorem render.fits (ff : ∀ x, (f x).Fits 0) (fb : ∀ i, (b i).Fits 0) (T : Tree X) :
    (render f b T).Fits 0 := by
  induction T generalizing K with
  | leaf x => exact ff x
  | idx i => exact fb i
  | arr _ _ a d => exact ⟨a ff fb,d ff fb⟩
  | all _ a =>
    refine ⟨Nat.le_refl _,a (fun x => (ff x).ren _) ?_⟩
    intro i
    cases i with
    | zero => exact Nat.le_refl _
    | succ i => exact (fb i).ren _

theorem write.fits (ff : ∀ x, (f x).Fits 0) (T : Tree X) : (write f T).Fits 0 :=
  render.fits (b := fun _ => defaultTy K) ff (fun _ => ⟨Nat.le_refl _,Nat.le_refl _⟩) T

theorem render.agree {g : X → Ty K} {c : Nat → Ty K}
    (h : Closed n T) (a : f = g) (r : ∀ i, i < n → b i = c i) :
    render f b T = render g c T := by
  subst g
  induction T generalizing K n with
  | leaf => rfl
  | idx i => exact r i h
  | arr _ _ u v => rw [render,render,u h.1 r,v h.2 r]
  | all _ u =>
    rw [render,render]
    congr 1
    apply u (n := n+1) h
    intro i e
    cases i with
    | zero => rfl
    | succ i => rw [deeper,deeper,r _ (by omega)]

theorem render.closed (f : X → Ty K) (b : Nat → Ty K) (e : Closed 0 T) :
    render f b T = write f T :=
  render.agree e rfl (fun _ h => (Nat.not_lt_zero _ h).elim)

end TLCA12.Offset.SpanTest
