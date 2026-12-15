import TLCA12.DecisionSeed

/-! Saturation neither creates spurious witnesses nor misses a
derivable link weight. -/
namespace TLCA12.Offset.Pattern.Decision
variable {V : Type} {x y z a b c d v u : V} {i j k l : Int}
namespace Input
variable [DecidableEq V] {D : Input V} {T : Tags V}

def Sound (D : Input V) (T : Tags V) :=
  ∀ x y, Tag.Sound (fun k => D.graph.Link x k y) (T x y)

theorem base_sound (D : Input V) : D.Sound D.base := by
  intro x y
  unfold base
  apply Tag.Sound.merge
  · split
    · subst y;exact Graph.Link.same _
    · trivial
  · split
    · rename_i e
      exact Graph.Link.edge (G := D.graph) e
    · trivial

theorem Sound.descend (s : D.Sound T) : D.Sound (D.descend T) := by
  intro x y
  apply Tag.Sound.collect
  rintro ⟨u,a,b⟩ h
  apply Tag.Sound.collect
  rintro ⟨v,c,d⟩ g
  have f : D.graph.fork u a b := h
  have q : D.graph.fork v c d := g
  unfold projects
  split
  · apply (s u v).le
    intro k z
    rename_i e
    rcases e with e|e
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      exact z.left f q
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      exact z.right f q
  · trivial

theorem Sound.more (s : D.Sound T) : D.Sound (D.more T) := by
  intro x y
  refine (D.base_sound x y).merge (((s y x).neg (fun _ e => e.rev)).merge
    ((s.descend x y).merge ?_))
  apply Tag.Sound.collect
  intro v _
  exact (s x v).plus (s v y) (fun _ _ h g => h.add g)

theorem link_sound (fin : D.Full) : D.Sound D.links := by
  suffices ∀ n, D.Sound (run D.round n) from this _
  intro n
  induction n with
  | zero => exact fun _ _ => trivial
  | succ n ih =>
    rw [run,round,store.eq fin]
    exact fun x y => (ih x y).merge (ih.more x y)

theorem covers (fin : D.Full) (h : D.graph.Link x k y) : (D.links x y).allows k := by
  induction h with
  | same v =>
    apply D.closed fin
    apply Tag.left
    apply Tag.left
    simp [Tag.allows]
  | edge e =>
    apply D.closed fin
    apply Tag.left
    apply Tag.right
    change (_,_) ∈ D.requests at e
    simp [e,Tag.allows]
  | rev _ ih =>
    apply D.closed fin
    exact Tag.right _ (Tag.left (Tag.rev ih) _)
  | @add x i v j y _ _ ih jh =>
    apply D.closed fin
    refine Tag.right _ (Tag.right _ (Tag.right _ ?_))
    exact Tag.found (fin v) (Tag.add ih jh)
  | left _ f g ih | right _ f g ih =>
    apply D.closed fin
    refine Tag.right _ (Tag.right _ (Tag.left ?_ _))
    apply Tag.found (show (_,_,_) ∈ D.forks from f)
    apply Tag.found (show (_,_,_) ∈ D.forks from g)
    simpa [projects] using ih

end Input
end TLCA12.Offset.Pattern.Decision
