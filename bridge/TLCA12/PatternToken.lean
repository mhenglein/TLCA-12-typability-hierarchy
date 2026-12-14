import TLCA12.PatternReach

/-! Stop at a shifted representative on a strict cycle once its
position is beyond the common threshold in the direction of that cycle. -/
namespace TLCA12.Offset.Pattern
variable {V X Y : Type}
namespace Graph
variable {G : Graph V} {x y z a b c d : V} {i j k : Int}
variable {M : Nat} {t u w : Int}

def Out (G : Graph V) (M : Nat) (x : V) (t : Int) :=
  ∃ i, G.Down x i x ∧ ((0 < i ∧ M < t) ∨ (i < 0 ∧ t < -(M : Int)))

structure Token (G : Graph V) (M : Nat) where
  v : V
  time : Int
  stop : G.Out M v time

def Token.sign (p : G.Token M) : Bool := decide (0 < p.time)

theorem Token.info (p : G.Token M) :
    ∃ i, G.Down p.v i p.v ∧ (p.sign = true ↔ 0 < i) := by
  obtain ⟨i,h,f⟩ := p.stop
  exact ⟨i,h,by simp only [Token.sign,decide_eq_true_eq]; omega⟩

def Token.prev (p : G.Token M) : Int :=
  if p.sign then p.time - 1 else p.time + 1

def Cut (G : Graph V) (M : Nat) (x : V) (t : Int) (p : G.Token M) :=
  G.Link x (p.time-t) p.v

def Free (G : Graph V) (M : Nat) (x : V) (t : Int) := ¬∃ p, G.Cut M x t p

theorem Free.inside (h : G.Free M x t) (e : G.Down x i x) :
    (0 < i → t ≤ M) ∧ (i < 0 → -(M : Int) ≤ t) := by
  apply Classical.byContradiction
  intro g
  have a : G.Out M x t := ⟨_,e,by omega⟩
  exact h ⟨⟨x,t,a⟩,by change G.Link x (t-t) x; rw [Int.sub_self]; exact .same x⟩

theorem Link.back (h : G.Link x (u-t) y) : G.Link y (t-u) x := by
  rw [show t-u = -(u-t) by omega]
  exact h.rev

theorem Link.next (h : G.Link x (u-t) y) (e : G.Link y (w-u) z) : G.Link x (w-t) z := by
  rw [show w-t = (u-t)+(w-u) by omega]
  exact h.add e

theorem Link.cuts (h : G.Link x (u-t) y) : G.Cut M x t = G.Cut M y u := by
  funext p
  exact propext ⟨fun a => h.back.next a,fun a => h.next a⟩

theorem Link.free (h : G.Link x (u-t) y) : G.Free M x t ↔ G.Free M y u := by
  unfold Free
  rw [h.cuts]

end Graph
end TLCA12.Offset.Pattern
