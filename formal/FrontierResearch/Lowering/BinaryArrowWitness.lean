import FrontierResearch.Lowering.BinaryRepresentations

/-! Check the two constructors themselves on fresh proper variables. The test
accepts arrows, argument occurrences, and subtrees independent of both arguments. -/
namespace FrontierResearch.Lowering.BinaryArrowWitness
open Problem5 Problem5.Omega ArrowObservationAlgebra BinaryRepresentations GenericInterfaceSelectors
open FiniteClients OpenObservations

private abbrev U := Rigid.unitTy

private def dropTwo (t : Ty) := t.subst (prefixSub [U,U])

private theorem drop_kind (h : HasKind (.star :: .star :: d) t k) : HasKind d (dropTwo t) k := by
  apply LocalKinding.kind_subst h
  intro i j hi
  cases i with
  | zero => cases hi; exact .all (.arr (.var rfl) (.var rfl))
  | succ i => cases i with
    | zero => cases hi; exact .all (.arr (.var rfl) (.var rfl))
    | succ i => exact .var hi

/-- A non-arrow leaf can be stored as one proper type exactly when shifting
back the candidate coefficient recovers that leaf. -/
def accepts : Ty → Bool
  | .arr a b => accepts a && accepts b
  | t => t == .var 0 || t == .var 1 || (dropTwo t).rename (2 + ·) == t

private theorem shift_fill (t : Ty) (v : Fin 2 → Ty) :
    (t.rename (2 + ·)).subst (prefixSub [v 0,v 1]) = t := by
  rw [ConversionCore.tySR]
  have tail : (fun i => prefixSub [v 0,v 1] (2 + i)) = Ty.var := by
    funext i; rw [Nat.add_comm]; rfl
  rw [tail, ConversionCore.tyIdentity]

private theorem leaf (h : HasKind (.star :: .star :: d) t .star)
    (ok : t = .var 0 ∨ t = .var 1 ∨ (dropTwo t).rename (2 + ·) = t) :
    ∃ f : Form d 2, ∀ v : Fin 2 → Ty, Conv (t.subst (prefixSub [v 0,v 1])) (f.run v) := by
  rcases ok with rfl | rfl | eq
  · exact ⟨.arg 0,fun _ => .refl⟩
  · exact ⟨.arg 1,fun _ => .refl⟩
  · refine ⟨.coeff (ofKind (drop_kind h)),?_⟩
    intro v
    have back := congrArg (fun z : Ty => z.subst (prefixSub [v 0,v 1])) eq
    rw [shift_fill] at back
    exact back ▸ toNormal (drop_kind h)

private theorem sound (h : HasKind (.star :: .star :: d) t .star) (ok : accepts t = true) :
    ∃ f : Form d 2, ∀ v : Fin 2 → Ty, Conv (t.subst (prefixSub [v 0,v 1])) (f.run v) := by
  induction t with
  | arr a b ia ib =>
    cases h with
    | arr ha hb =>
      obtain ⟨la,lb⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨fa,ea⟩ := ia ha la
      obtain ⟨fb,eb⟩ := ib hb lb
      exact ⟨.arr fa fb,fun v => .arr (ea v) (eb v)⟩
  | var | abs | app | all =>
    apply leaf h
    simpa only [accepts, Bool.or_eq_true, beq_iff_eq, or_assoc] using ok

/-- Apply the original constructor to two distinct fresh variables, before inspecting its normal form. -/
def probe (g : Ty) : Ty := BinaryProbes.eval (g.rename (2 + ·)) (.var 1,.var 0)

theorem probe_kind (kind : HasKind ctx g BinaryProbes.binary) :
    HasKind (.star :: .star :: ctx) (probe g) .star :=
  .app (.app (ProducersSyntax.omega_rename kind (fun {_ _} h => by simpa [Nat.add_comm] using h))
    (.var rfl)) (.var rfl)

/-- The check is made once on a fresh symbolic input. Every later input
uses the same expression, including inputs with higher-order quantification. -/
theorem represents (kind : HasKind ctx g BinaryProbes.binary)
    (ok : accepts (ofKind (probe_kind kind)).raw = true) :
    ∃ f : Form ctx 2, ∀ v : Fin 2 → Ty, Conv (applyVector g v) (f.run v) := by
  obtain ⟨f,rep⟩ := sound (ofKind (probe_kind kind)).kind ok
  refine ⟨f,fun v => ?_⟩
  have cv := Rigid.raw_sub (toNormal (probe_kind kind)) (prefixSub [v 0,v 1])
  change Conv (.app (.app ((g.rename (2 + ·)).subst (prefixSub [v 0,v 1])) (v 1)) (v 0)) _ at cv
  rw [shift_fill] at cv
  exact cv.trans (rep v)

/-- Test actual witnesses to the source equations. When both tests succeed,
one closed F₁ declaration for the identical E serves every caller. -/
theorem from_observations {v : Fin 14 → Ty} (proper : ∀ i, HasKind outer (v i) .star)
    (kg : HasKind outer g BinaryProbes.binary) (ky : HasKind outer y BinaryProbes.binary)
    (gok : accepts (ofKind (probe_kind kg)).raw = true)
    (yok : accepts (ofKind (probe_kind ky)).raw = true)
    (ac : Conv (BinaryProbes.eval g (v 0,v 1)) (BinaryProbes.eval y (v 4,v 5)))
    (bd : Conv (BinaryProbes.eval g (v 2,v 3)) (BinaryProbes.eval y (v 6,v 7)))
    (px : Conv (BinaryProbes.eval g (v 8,v 9)) (v 12))
    (qz : Conv (BinaryProbes.eval g (v 10,v 11)) (v 13)) :
    ∃ p, F1.HasType [] [] (F1.Q010.numeral 1) p ∧
      HasType [] [p] (.var 0) (quantify outer (body v)) ∧
      ∀ {d t}, F1.FirstContext d → F1.HasKind d t .star →
        HasType d [quantify outer (body v)] (.var 0) t → F1.HasType d [p] (.var 0) t := by
  obtain ⟨fg,eg⟩ := represents kg gok
  obtain ⟨fy,ey⟩ := represents ky yok
  apply uniform proper (g := fg) (y := fy)
  exact ⟨(eg (inputs v 0 1)).sym.trans (ac.trans (ey (inputs v 4 5))),
    (eg (inputs v 2 3)).sym.trans (bd.trans (ey (inputs v 6 7))),
    (eg (inputs v 8 9)).sym.trans px,(eg (inputs v 10 11)).sym.trans qz⟩

end FrontierResearch.Lowering.BinaryArrowWitness
