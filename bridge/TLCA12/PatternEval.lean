import TLCA12.PatternBound

/-! Unfold an arrow at any linked time, stopping at a boundary name.
An unconstrained value away from the boundary can be a fixed closed type. -/
namespace TLCA12.Offset.Pattern
variable {V X Y : Type}
namespace Graph
variable {G : Graph V} {x y z a b c d : V} {i j k : Int}
variable {M : Nat} {t u w : Int}

def ForkAt (G : Graph V) (x : V) (t : Int) (a b : V) (u : Int) :=
  ∃ y, G.Link x (u-t) y ∧ G.fork y a b

theorem ForkAt.move (e : G.Link x (u-t) y) (a₁ : G.ForkAt x t a b w) :
    G.ForkAt y u a b w := by
  obtain ⟨z,h,f⟩ := a₁
  exact ⟨z,e.back.next h,f⟩

theorem ForkAt.matching (e : G.ForkAt x t a b u) (f : G.ForkAt x t c d w) :
    G.Link a (w-u) c ∧ G.Link b (w-u) d := by
  obtain ⟨v,h,r⟩ := e
  obtain ⟨z,g,s⟩ := f
  exact ⟨.left (h.back.next g) r s,.right (h.back.next g) r s⟩

theorem ForkAt.down (e : G.ForkAt x t a b u) :
    G.Down x (u-t) a ∧ G.Down x (u-t) b := by
  obtain ⟨y,h,f⟩ := e
  exact ⟨by simpa using Down.pre h (.left f),by simpa using Down.pre h (.right f)⟩

inductive Eval (G : Graph V) (M : Nat) : V → Int → Shape (G.Token M) → Prop
  | cut {x : V} {t : Int} (e : ∃ p, G.Cut M x t p) :
      Eval G M x t (.var e.choose)
  | base {x : V} {t : Int} : G.Free M x t → (∀ a b u, ¬G.ForkAt x t a b u) →
      Eval G M x t .base
  | arr {x a b : V} {t u : Int} {A B : Shape (G.Token M)} :
      G.Free M x t → G.ForkAt x t a b u → Eval G M a u A → Eval G M b u B →
      Eval G M x t (.arr A B)

variable {A B : Shape (G.Token M)}

theorem Eval.move (h : G.Eval M x t A) (e : G.Link x (u-t) y) : G.Eval M y u A := by
  cases h with
  | cut a =>
    have b : ∃ p, G.Cut M y u p := by rwa [← e.cuts]
    have g : a.choose = b.choose := by simp only [Exists.choose,e.cuts]
    rw [g]
    exact .cut b
  | base a f => exact .base (e.free.mp a) (fun _ _ _ r => f _ _ _ (r.move e.back))
  | arr a b f g => exact .arr (e.free.mp a) (b.move e) f g

end Graph
end TLCA12.Offset.Pattern
