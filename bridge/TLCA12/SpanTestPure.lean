import TLCA12.SpanTestTotal

/-! When one bias holds, every cut below is on that side. The opposite time and names are immaterial. -/
namespace TLCA12.Offset.SpanTest.Tree

variable {X Y Z : Type}

variable {w : Pair X} {A B C : Tree X} {p q : Path} {k l : Int} {M i j : Int}

variable {U V : Tree (Name X)}

theorem Bias.down (d : Bias w A) (h : Same w A k B) (e : At B p C) : Bias w C :=
  (d.pass h).pass (e.loc w)

theorem Eval.onlyFree (v : Eval w M A i j U) (d : Bias w.rev A) (j' : Int)
    (s : Action (Name X)) (f : ∀ x, s (.inl x) = leaf (.inl x)) :
    Eval w M A i j' U ∧ act s U = U := by
  induction v generalizing j' with
  | free c => exact ⟨.free c,f _⟩
  | bind c => exact (c.excludes d).elim
  | base e h => exact ⟨.base ⟨e.1,fun c => c.excludes d⟩ h,rfl⟩
  | index e h => exact ⟨.index ⟨e.1,fun c => c.excludes d⟩ h,rfl⟩
  | arrow e h _ _ a b =>
    obtain ⟨l,u⟩ := a (d.down h.flip (.left .root)) (j'+_)
    obtain ⟨r,v⟩ := b (d.down h.flip (.right .root)) (j'+_)
    exact ⟨.arrow ⟨e.1,fun c => c.excludes d⟩ h l r,by rw [act,u,v]⟩
  | quant e h _ a =>
    obtain ⟨l,u⟩ := a (d.down h.flip (.under .root)) (j'+_)
    exact ⟨.quant ⟨e.1,fun c => c.excludes d⟩ h l,by rw [act,u]⟩

theorem Eval.onlyBound (v : Eval w M A i j U) (d : Bias w A) (i' : Int)
    (s : Action (Name X)) (f : ∀ x, s (.inr x) = leaf (.inr x)) :
    Eval w M A i' j U ∧ act s U = U := by
  induction v generalizing i' with
  | bind c => exact ⟨.bind c,f _⟩
  | free c => exact (c.excludes d).elim
  | base e h => exact ⟨.base ⟨fun c => c.excludes d,e.2⟩ h,rfl⟩
  | index e h => exact ⟨.index ⟨fun c => c.excludes d,e.2⟩ h,rfl⟩
  | arrow e h _ _ a b =>
    obtain ⟨l,u⟩ := a (d.down h (.left .root)) (i'+_)
    obtain ⟨r,v⟩ := b (d.down h (.right .root)) (i'+_)
    exact ⟨.arrow ⟨fun c => c.excludes d,e.2⟩ h l r,by rw [act,u,v]⟩
  | quant e h _ a =>
    obtain ⟨l,u⟩ := a (d.down h (.under .root)) (i'+_)
    exact ⟨.quant ⟨fun c => c.excludes d,e.2⟩ h l,by rw [act,u]⟩

end TLCA12.Offset.SpanTest.Tree
