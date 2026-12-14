import TLCA12.SpanTestHeads

/-! Changing the spelling of a node cannot change a successful evaluation. -/
namespace TLCA12.Offset.SpanTest.Tree

variable {X Y Z : Type}

variable {w : Pair X} {A B C : Tree X} {p q : Path} {k l : Int} {M i j : Int}

variable {U V : Tree (Name X)}

theorem Eval.matchChild {L R : Tree X} (h : Same w A k B) (g : Same w A l C)
    (b : At B p L) (c : At C p R) (v : Eval w M R (i+l) (j+l) V) :
    Eval w M L (i+k) (j+k) V := by
  have e : Loc w A k p L := by simpa using h.add (b.loc w)
  have f : Loc w A l p R := by simpa using g.add (c.loc w)
  have a := v.pass (f.drop (q := []) (by simpa using e))
  rwa [show i+l+(k-l) = i+k by omega,show j+l+(k-l) = j+k by omega] at a

theorem Eval.agree (u : Eval w M A i j U) (v : Eval w M A i j V) : U = V := by
  induction u generalizing V with
  | free c =>
    cases v with
    | free => rfl
    | bind d => exact (d.excludes c.bias).elim
    | base e _ | index e _ | arrow e _ _ _ | quant e _ _ => exact (e.1 c).elim
  | bind c =>
    cases v with
    | free d => exact (c.excludes d.bias).elim
    | bind => rfl
    | base e _ | index e _ | arrow e _ _ _ | quant e _ _ => exact (e.2 c).elim
  | base e f =>
    cases v with
    | free c => exact (e.1 c).elim
    | bind c => exact (e.2 c).elim
    | base => rfl
    | index _ h | arrow _ h _ _ | quant _ h _ => exact (f.no h trivial).elim
  | index e h =>
    cases v with
    | free c => exact (e.1 c).elim
    | bind c => exact (e.2 c).elim
    | base _ f => exact (f.no h trivial).elim
    | index _ g | arrow _ g _ _ | quant _ g _ =>
      have a := h.topEq g trivial trivial
      simp [top] at a
      all_goals rw [a]
  | arrow e h _ _ left right =>
    cases v with
    | free c => exact (e.1 c).elim
    | bind c => exact (e.2 c).elim
    | base _ f => exact (f.no h trivial).elim
    | index _ g | quant _ g _ => have a := h.topEq g trivial trivial; simp [top] at a
    | arrow _ g a b =>
      rw [left (matchChild h g (.left .root) (.left .root) a),
        right (matchChild h g (.right .root) (.right .root) b)]
  | quant e h _ inner =>
    cases v with
    | free c => exact (e.1 c).elim
    | bind c => exact (e.2 c).elim
    | base _ f => exact (f.no h trivial).elim
    | index _ g | arrow _ g _ _ => have a := h.topEq g trivial trivial; simp [top] at a
    | quant _ g a => rw [inner (matchChild h g (.under .root) (.under .root) a)]

end TLCA12.Offset.SpanTest.Tree
