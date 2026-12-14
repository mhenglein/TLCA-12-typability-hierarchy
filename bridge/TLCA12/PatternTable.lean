import TLCA12.PatternTotal
import TLCA12.PatternFragment

/-! Evaluation gives one rule for each admissible stopping position. -/
namespace TLCA12.Offset.Pattern
variable {V X Y : Type}
namespace Graph
variable {G : Graph V} {x y z a b c d : V} {i j k : Int}
variable {M : Nat} {t u w : Int}
variable {A B : Shape (G.Token M)}

structure Table (G : Graph V) (M : Nat) where
  val : V → Int → Shape (G.Token M)
  eval : ∀ x t, G.Eval M x t (val x t)

theorem Safe.table (s : G.Safe) {xs : List V} (fin : ∀ v, v ∈ xs) (M : Nat) :
    Nonempty (G.Table M) :=
  ⟨⟨fun x t => (s.total fin M x t).choose,fun x t => (s.total fin M x t).choose_spec⟩⟩

namespace Table
variable (T : G.Table M)

theorem equal (e : G.Link x (u-t) y) : T.val x t = T.val y u :=
  ((T.eval x t).move e).unique (T.eval y u)

theorem arrow (a₁ : G.Free M x t) (f : G.ForkAt x t a b u) :
    T.val x t = .arr (T.val a u) (T.val b u) :=
  (T.eval x t).unique (.arr a₁ f (T.eval a u) (T.eval b u))

def rules : Rules (G.Token M) :=
  ⟨Token.sign,fun p => T.val p.v p.prev⟩

theorem reaches (T : G.Table M) (p : G.Token M) :
    (T.rules.rhs p).All (fun q => G.Reaches p.v q.v) := by
  refine mapAll ?_ ((T.eval p.v p.prev).leaves)
  intro q h
  obtain ⟨_,a,_⟩ := p.info
  exact h.step a

theorem levels (s : G.Safe) {xs : List V} (fin : ∀ v, v ∈ xs) :
    Levels T.rules (fun p => G.height xs p.v) := by
  intro p
  refine mapAll ?_ (T.reaches p)
  rintro q ⟨k,h⟩
  obtain ⟨_,a,hp⟩ := p.info
  obtain ⟨_,b,hq⟩ := q.info
  have u := height.le (xs := xs) h
  by_cases e : G.Reaches q.v p.v
  · obtain ⟨j,v⟩ := e
    have w := height.le (xs := xs) v
    have eq := hp.trans ((s.back a b h ⟨j,v⟩).trans hq.symm)
    exact Or.inr ⟨Nat.le_antisymm u w,Bool.eq_iff_iff.mpr eq.symm⟩
  · exact Or.inl (height.lt h a e (fin _))

theorem flat (s : G.Aligned) : T.rules.Flat := by
  intro p
  refine mapAll ?_ (T.reaches p)
  rintro q ⟨k,h⟩
  obtain ⟨_,a,hp⟩ := p.info
  obtain ⟨_,b,hq⟩ := q.info
  exact Bool.eq_iff_iff.mpr (hp.trans ((s a h b).trans hq.symm)).symm

end Table

end Graph
end TLCA12.Offset.Pattern
