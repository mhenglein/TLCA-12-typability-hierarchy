import TLCA12.SpectrumLabels

/-! Realizing closed outputs requires agreement on compatible
words, at the actual kind of each coordinate. -/
namespace TLCA12.Offset.Spectrum
open FomegaCollapse Scheme LiftSite Mismatch

variable {X C : Type} {W K : List Kind} {j : Kind} {r : Nat}
  {D : Alphabet X} {ts : List (List X × C)} {f : C → KSub K []}

def Equivalent (f g : KSub K []) := ∀ ⦃j⦄ (x : KVar K j), (f x).Conv (g x)

def Agrees [DecidableEq X] (D : Alphabet X) (ts : List (List X × C)) (f : C → KSub K []) :=
  ∀ u c, (u,c) ∈ ts → ∀ v d, (v,d) ∈ ts → Compatible D u v → Equivalent (f c) (f d)

def Interpolates (D : Alphabet X) (r : Nat) (ts : List (List X × C)) (f : C → KSub K []) :=
  ∃ (W : List Kind) (S : Action D r W) (g : KSub K W), KSub.Fits r g ∧
    ∀ u c, (u,c) ∈ ts → ∀ ⦃j⦄ (x : KVar K j),
      ((g x).sub (S.seq u)).Conv ((f c x).ren (fromEmpty W))

private theorem append (S : Action D r W) (u v : List X) (A : Con W j) :
    (A.sub (S.seq u)).sub (S.seq v) = A.sub (S.seq (u ++ v)) := by
  induction u generalizing j with
  | nil => rw [Action.seq,Con.sub_id,List.nil_append]
  | cons a u ih =>
    simp only [List.cons_append,Action.seq,Con.sub_sub]
    congr 1
    funext _ x
    simpa only [Con.sub_sub] using ih (S.op a x)

theorem necessary [DecidableEq X] (h : Interpolates D r ts f) : Agrees D ts f := by
  obtain ⟨W,S,g,_,read⟩ := h
  intro u c hu v d hv ok j x
  obtain ⟨a,b,eq,_⟩ := Return.join ok
  have l := (read u c hu x).sub (S.seq a)
  have m := (read v d hv x).sub (S.seq b)
  rw [closedFixedAt,append] at l m
  have e := l.symm.trans ((Con.sub_congr (a := g x) (fun _ y => images S eq y)).trans m)
  let δ : KSub W [] := fun ⦃k⦄ _ => Con.dummy [] k
  have back (T : Con [] j) : (T.ren (fromEmpty W)).sub δ = T := by
    rw [Con.ren_sub]
    refine Eq.trans ?_ (Con.sub_id T)
    congr 1
    funext _ z
    cases z
  simpa only [back] using e.sub δ

/-- Choose a single index for each pointwise conversion class. -/
theorem representatives (f : C → KSub K []) :
    ∃ p : C → C, (∀ c, Equivalent (f (p c)) (f c)) ∧
      ∀ c d, Equivalent (f c) (f d) → p c = p d := by
  let rel := fun c d => Equivalent (f d) (f c)
  have inhabited (c) : ∃ d, rel c d := ⟨c,fun ⦃_⦄ _ => .refl _⟩
  refine ⟨fun c => Classical.choose (inhabited c), fun c => Classical.choose_spec (inhabited c),?_⟩
  intro c d h
  have eq : rel c = rel d := by
    funext e
    exact propext ⟨fun g ⦃_⦄ x => (g x).trans (h x),fun g ⦃_⦄ x => (g x).trans (h x).symm⟩
  exact (show ∀ (p q : C → Prop) (a : ∃ x, p x) (b : ∃ x, q x),
      p = q → Classical.choose a = Classical.choose b from
      by intro p q a b same; cases same; rfl) _ _ (inhabited c) (inhabited d) eq

end TLCA12.Offset.Spectrum
