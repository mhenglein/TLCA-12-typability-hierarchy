import FomegaCollapse

/-! Finite gluing of environments and positive/negative points along one
coordinate.  The recursive construction leaves one face for the head of the
list and nests the remainder behind the other face. -/
namespace TLCA12.Offset.Faces
open FomegaCollapse

noncomputable section

private def envGlue {K : List Kind} (ρ τ : Env Form K) : Env Form K :=
  fun ⦃j⦄ x => (model.space j).glue Dim.id 0 (ρ x) (τ x)

private theorem envGlue_ok {K : List Kind} {ρ τ : Env Form K}
    (hρ : model.EnvOk ρ) (hτ : model.EnvOk τ) :
    model.EnvOk (envGlue ρ τ) := by
  intro j x
  apply (model.valid j).tr.glue_ok Dim.id 0
  · exact (model.ok_at j (Dim.face 0 false) (ρ x)).mpr (hρ x)
  · exact (model.ok_at j (Dim.face 0 true) (τ x)).mpr (hτ x)

private theorem envGlue_face_false {K : List Kind} {ρ τ : Env Form K}
    (hρ : model.EnvOk ρ) (hτ : model.EnvOk τ) :
    model.actEnv (envGlue ρ τ) (Dim.face 0 false) = ρ := by
  funext j x
  exact (model.valid j).laws.face Dim.id 0 false
    ((model.ok_at j (Dim.face 0 false) (ρ x)).mpr (hρ x))
    ((model.ok_at j (Dim.face 0 true) (τ x)).mpr (hτ x))

private theorem envGlue_face_true {K : List Kind} {ρ τ : Env Form K}
    (hρ : model.EnvOk ρ) (hτ : model.EnvOk τ) :
    model.actEnv (envGlue ρ τ) (Dim.face 0 true) = τ := by
  funext j x
  exact (model.valid j).laws.face Dim.id 0 true
    ((model.ok_at j (Dim.face 0 false) (ρ x)).mpr (hρ x))
    ((model.ok_at j (Dim.face 0 true) (τ x)).mpr (hτ x))

private theorem den_pos_face {K : List Kind} {T : Con K .star}
    {ρ τ : Env Form K} (hσ : model.EnvOk (envGlue ρ τ))
    (hρ : model.EnvOk ρ) (hτ : model.EnvOk τ) (u : Bool) :
    (model.den T (envGlue ρ τ)).pos.pull (Dim.face 0 u) =
      if u then (model.den T τ).pos else (model.den T ρ).pos := by
  have e := model.den_nat T hσ (Dim.face 0 u)
  cases u with
  | false =>
      rw [envGlue_face_false hρ hτ] at e
      simpa [Form.pull_pos] using congrArg Form.pos e
  | true =>
      rw [envGlue_face_true hρ hτ] at e
      simpa [Form.pull_pos] using congrArg Form.pos e

private theorem den_neg_face {K : List Kind} {T : Con K .star}
    {ρ τ : Env Form K} (hσ : model.EnvOk (envGlue ρ τ))
    (hρ : model.EnvOk ρ) (hτ : model.EnvOk τ) (u : Bool) :
    (model.den T (envGlue ρ τ)).neg.pull (Dim.face 0 u) =
      if u then (model.den T τ).neg else (model.den T ρ).neg := by
  have e := model.den_nat T hσ (Dim.face 0 u)
  cases u with
  | false =>
      rw [envGlue_face_false hρ hτ] at e
      simpa [Form.pull_neg] using congrArg Form.neg e
  | true =>
      rw [envGlue_face_true hρ hτ] at e
      simpa [Form.pull_neg] using congrArg Form.neg e

private theorem den_pos_pt_ok {K : List Kind} (T : Con K .star)
    (ρ : Env Form K) (hρ : model.EnvOk ρ) :
    (model.den T ρ).pos.ok Dim.id ((model.den T ρ).pos.pt Dim.id) := by
  obtain ⟨_, h⟩ := model.den_ok T hρ
  exact h.pos.tr.pt_ok Dim.id

private theorem den_neg_pt_ok {K : List Kind} (T : Con K .star)
    (ρ : Env Form K) (hρ : model.EnvOk ρ) :
    (model.den T ρ).neg.ok Dim.id ((model.den T ρ).neg.pt Dim.id) := by
  obtain ⟨_, h⟩ := model.den_ok T hρ
  exact h.neg.tr.pt_ok Dim.id

private theorem glueList {C E V : Type} {K : List Kind} (cs : List C)
    (A : V → Con K .star) (B : E → Con K .star)
    (ρ : C → Env Form K) (p : C → E → Point) (t : C → V → Point)
    (he : ∀ c, model.EnvOk (ρ c))
    (hp : ∀ c e, (model.den (B e) (ρ c)).pos.ok Dim.id (p c e))
    (ht : ∀ c v, (model.den (A v) (ρ c)).neg.ok Dim.id (t c v)) :
    ∃ (σ : Env Form K) (x : E → Point) (y : V → Point) (δ : C → Dim),
      model.EnvOk σ ∧
      (∀ e, (model.den (B e) σ).pos.ok Dim.id (x e)) ∧
      (∀ v, (model.den (A v) σ).neg.ok Dim.id (y v)) ∧
      ∀ c, c ∈ cs → model.actEnv σ (δ c) = ρ c ∧
        (∀ e, (model.den (B e) σ).pos.act Dim.id (δ c) (x e) = p c e) ∧
        (∀ v, (model.den (A v) σ).neg.act Dim.id (δ c) (y v) = t c v) := by
  classical
  induction cs with
  | nil =>
      let σ : Env Form K := model.baseEnv K
      let x : E → Point := fun e => (model.den (B e) σ).pos.pt Dim.id
      let y : V → Point := fun v => (model.den (A v) σ).neg.pt Dim.id
      refine ⟨σ, x, y, (fun _ => Dim.id), model.baseOk K, ?_, ?_, ?_⟩
      · intro e
        exact den_pos_pt_ok (B e) σ (model.baseOk K)
      · intro v
        exact den_neg_pt_ok (A v) σ (model.baseOk K)
      · intro c hc
        simp at hc
  | cons c cs ih =>
      obtain ⟨τ, xs, ys, δs, hτ, hxs, hys, hs⟩ :=
        ih
      let σ : Env Form K := envGlue (ρ c) τ
      let x : E → Point := fun e =>
        (model.den (B e) σ).pos.glue Dim.id 0 (p c e) (xs e)
      let y : V → Point := fun v =>
        (model.den (A v) σ).neg.glue Dim.id 0 (t c v) (ys v)
      let δ : C → Dim := fun d =>
        if d = c then Dim.face 0 false else Dim.face 0 true ≫ᵈ δs d
      have hσ : model.EnvOk σ := by
        exact envGlue_ok (he c) hτ
      have hpos (e : E) (u : Bool) :
          (model.den (B e) σ).pos.ok (Dim.face 0 u)
            (if u then xs e else p c e) := by
        have ef := den_pos_face (T := B e) hσ (he c) hτ u
        have hside :
            ((model.den (B e) σ).pos.pull (Dim.face 0 u)).ok Dim.id
              (if u then xs e else p c e) := by
          cases u with
          | false =>
              rw [ef]
              exact hp c e
          | true =>
              rw [ef]
              exact hxs e
        simpa only [Fam.pull_ok, Dim.comp_id] using hside
      have hneg (v : V) (u : Bool) :
          (model.den (A v) σ).neg.ok (Dim.face 0 u)
            (if u then ys v else t c v) := by
        have ef := den_neg_face (T := A v) hσ (he c) hτ u
        have hside :
            ((model.den (A v) σ).neg.pull (Dim.face 0 u)).ok Dim.id
              (if u then ys v else t c v) := by
          cases u with
          | false =>
              rw [ef]
              exact ht c v
          | true =>
              rw [ef]
              exact hys v
        simpa only [Fam.pull_ok, Dim.comp_id] using hside
      have hposL (e : E) :
          (model.den (B e) σ).pos.ok (Dim.face 0 false) (p c e) := by
        simpa using hpos e false
      have hposR (e : E) :
          (model.den (B e) σ).pos.ok (Dim.face 0 true) (xs e) := by
        simpa using hpos e true
      have hnegL (v : V) :
          (model.den (A v) σ).neg.ok (Dim.face 0 false) (t c v) := by
        simpa using hneg v false
      have hnegR (v : V) :
          (model.den (A v) σ).neg.ok (Dim.face 0 true) (ys v) := by
        simpa using hneg v true
      refine ⟨σ, x, y, δ, hσ, ?_, ?_, ?_⟩
      · intro e
        obtain ⟨_, h⟩ := model.den_ok (B e) hσ
        exact h.pos.tr.glue_ok Dim.id 0 (hposL e) (hposR e)
      · intro v
        obtain ⟨_, h⟩ := model.den_ok (A v) hσ
        exact h.neg.tr.glue_ok Dim.id 0 (hnegL v) (hnegR v)
      · intro d
        intro hd
        by_cases hdc : d = c
        · subst d
          refine ⟨?_, ?_, ?_⟩
          · simpa [σ, δ] using envGlue_face_false (he c) hτ
          · intro e
            obtain ⟨_, h⟩ := model.den_ok (B e) hσ
            simpa [x, δ] using h.pos.laws.face Dim.id 0 false (hposL e) (hposR e)
          · intro v
            obtain ⟨_, h⟩ := model.den_ok (A v) hσ
            simpa [y, δ] using h.neg.laws.face Dim.id 0 false (hnegL v) (hnegR v)
        · have hdTail : d ∈ cs := (List.mem_cons.mp hd).resolve_left hdc
          have htailPos (e : E) :
              ((model.den (B e) σ).pos.pull (Dim.face 0 true)).act Dim.id
                  (δs d) (xs e) = p d e := by
            have ef := den_pos_face (T := B e) hσ (he c) hτ true
            have ef' :
                (model.den (B e) σ).pos.pull (Dim.face 0 true) =
                  (model.den (B e) τ).pos := by
              simpa [σ] using ef
            have h := (hs d hdTail).2.1 e
            rw [ef']
            simpa only [Fam.pull_act, Dim.comp_id, Dim.id_comp] using h
          have htailNeg (v : V) :
              ((model.den (A v) σ).neg.pull (Dim.face 0 true)).act Dim.id
                  (δs d) (ys v) = t d v := by
            have ef := den_neg_face (T := A v) hσ (he c) hτ true
            have ef' :
                (model.den (A v) σ).neg.pull (Dim.face 0 true) =
                  (model.den (A v) τ).neg := by
              simpa [σ] using ef
            have h := (hs d hdTail).2.2 v
            rw [ef']
            simpa only [Fam.pull_act, Dim.comp_id, Dim.id_comp] using h
          refine ⟨?_, ?_, ?_⟩
          · have ec := (hσ.act_comp (Dim.face 0 true) (δs d)).symm
            have ef :
                model.actEnv (model.actEnv σ (Dim.face 0 true)) (δs d) = ρ d := by
              rw [show σ = envGlue (ρ c) τ by rfl,
                envGlue_face_true (he c) hτ]
              exact (hs d hdTail).1
            simpa [δ, hdc] using ec.trans ef
          · intro e
            obtain ⟨_, h⟩ := model.den_ok (B e) hσ
            have hf := h.pos.laws.face Dim.id 0 true (hposL e) (hposR e)
            have hcpt := h.pos.laws.comp (u := Dim.id) (Dim.face 0 true) (δs d)
              (x := x e) (h.pos.tr.glue_ok Dim.id 0 (hposL e) (hposR e))
            simp only [δ, hdc, ↓reduceIte]
            have hf' :
                (model.den (B e) σ).pos.act Dim.id (Dim.face 0 true) (x e) = xs e := by
              simpa [x] using hf
            rw [← hcpt, hf']
            simpa only [Fam.pull_act, Dim.comp_id, Dim.id_comp] using htailPos e
          · intro v
            obtain ⟨_, h⟩ := model.den_ok (A v) hσ
            have hf := h.neg.laws.face Dim.id 0 true (hnegL v) (hnegR v)
            have hcpt := h.neg.laws.comp (u := Dim.id) (Dim.face 0 true) (δs d)
              (x := y v) (h.neg.tr.glue_ok Dim.id 0 (hnegL v) (hnegR v))
            simp only [δ, hdc, ↓reduceIte]
            have hf' :
                (model.den (A v) σ).neg.act Dim.id (Dim.face 0 true) (y v) = ys v := by
              simpa [y] using hf
            rw [← hcpt, hf']
            simpa only [Fam.pull_act, Dim.comp_id, Dim.id_comp] using htailNeg v

theorem glue {C E V : Type} {K : List Kind} (cs : List C)
    (all : ∀ c, c ∈ cs) (A : V → Con K .star) (B : E → Con K .star)
    (ρ : C → Env Form K) (p : C → E → Point) (t : C → V → Point)
    (he : ∀ c, model.EnvOk (ρ c))
    (hp : ∀ c e, (model.den (B e) (ρ c)).pos.ok Dim.id (p c e))
    (ht : ∀ c v, (model.den (A v) (ρ c)).neg.ok Dim.id (t c v)) :
    ∃ (σ : Env Form K) (x : E → Point) (y : V → Point) (δ : C → Dim),
      model.EnvOk σ ∧
      (∀ e, (model.den (B e) σ).pos.ok Dim.id (x e)) ∧
      (∀ v, (model.den (A v) σ).neg.ok Dim.id (y v)) ∧
      ∀ c, model.actEnv σ (δ c) = ρ c ∧
        (∀ e, (model.den (B e) σ).pos.act Dim.id (δ c) (x e) = p c e) ∧
        (∀ v, (model.den (A v) σ).neg.act Dim.id (δ c) (y v) = t c v) := by
  obtain ⟨σ, x, y, δ, hσ, hx, hy, h⟩ :=
    glueList cs A B ρ p t he hp ht
  exact ⟨σ, x, y, δ, hσ, hx, hy, fun c => h c (all c)⟩

end
end TLCA12.Offset.Faces
