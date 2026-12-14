import TLCA12.NetworkGraph

/-! Solve local equations on a finite DAG, in either direction.
Outside the solved portion the vector always stays valid. -/
namespace TLCA12.Offset.Faces
open Network

variable {Z P : Type} {d : Z → List Z}
  {past todo : List Z} {ok : Z → P → Prop} {F : (Z → P) → Z → P}

private theorem fill (plan : Plan d past todo)
    (step : ∀ x, (∀ z, ok z (x z)) → ∀ z, ok z (F x z))
    (dep : ∀ x y z, (∀ w ∈ d z, x w = y w) → F x z = F y z)
    (x : Z → P) (hx : ∀ z, ok z (x z)) :
    ∃ y, (∀ z, ok z (y z)) ∧ (∀ z ∈ past, y z = x z) ∧
      ∀ z ∈ todo, y z = F y z := by
  classical
  induction todo generalizing x past with
  | nil => exact ⟨x,hx,by simp⟩
  | cons a tail ih =>
    obtain ⟨fresh,ready,next⟩ := plan
    let u z := if z = a then F x a else x z
    have hu : ∀ z, ok z (u z) := by
      intro z
      unfold u
      split
      next eq => exact eq.symm ▸ step x hx a
      next => exact hx z
    obtain ⟨y,hy,keep,done⟩ := ih next u hu
    have same (z) (hz : z ∈ past) : y z = x z := by
      rw [keep z (List.mem_cons_of_mem _ hz)]
      exact ite_eq_right (by rintro rfl; contradiction)
    refine ⟨y,hy,same,?_⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl | mem
    · rw [dep y x z (fun w h => same w (ready w h)),keep z List.mem_cons_self]
      exact ite_eq_left rfl
    · exact done _ mem

private theorem drain (plan : Plan d past todo)
    (step : ∀ x, (∀ z, ok z (x z)) → ∀ z, ok z (F x z))
    (dep : ∀ x y z, (∀ w, z ∈ d w → x w = y w) → F x z = F y z)
    (cover : ∀ z, z ∈ past ∨ z ∈ todo)
    (x : Z → P) (hx : ∀ z, ok z (x z)) :
    ∃ y, (∀ z, ok z (y z)) ∧ ∀ z ∈ todo, y z = F y z := by
  classical
  induction todo generalizing past with
  | nil => exact ⟨x,hx,by simp⟩
  | cons a tail ih =>
    obtain ⟨fresh,ready,next⟩ := plan
    have cov : ∀ z, z ∈ a :: past ∨ z ∈ tail := by
      intro z
      rcases cover z with e | e
      · exact .inl (List.mem_cons_of_mem _ e)
      · rcases List.mem_cons.mp e with e | e
        · exact .inl (List.mem_cons.mpr (.inl e))
        · exact .inr e
    obtain ⟨y,hy,done⟩ := ih next cov
    let u z := if z = a then F y a else y z
    have hu : ∀ z, ok z (u z) := by
      intro z
      unfold u
      split
      next eq => exact eq.symm ▸ step y hy a
      next => exact hy z
    have disjoint {xs ys : List Z} (p : Plan d xs ys) : ∀ z ∈ ys, z ∉ xs := by
      clear ih
      induction ys generalizing xs with
      | nil => simp
      | cons b bs rec =>
        obtain ⟨h,_,p⟩ := p
        intro z hz
        rcases List.mem_cons.mp hz with rfl | mem
        · exact h
        · exact fun e => rec p _ mem (List.mem_cons_of_mem _ e)
    refine ⟨u,hu,?_⟩
    intro z hz
    have ne : z ∉ past := disjoint (xs := past) (ys := a::tail) ⟨fresh,ready,next⟩ z hz
    rw [dep u y z (fun w h => ite_eq_right (by rintro rfl; exact ne (ready _ h)))]
    rcases List.mem_cons.mp hz with rfl | mem
    · exact ite_eq_left rfl
    · have no : z ≠ a := by
        rintro rfl
        exact disjoint next _ mem List.mem_cons_self
      exact (ite_eq_right no).trans (done _ mem)

theorem forward (fin : FiniteGraph Z) (ac : Acyclic d)
    (seed : ∃ x : Z → P, ∀ z, ok z (x z))
    (step : ∀ x, (∀ z, ok z (x z)) → ∀ z, ok z (F x z))
    (dep : ∀ x y z, (∀ w ∈ d z, x w = y w) → F x z = F y z) :
    ∃ x, (∀ z, ok z (x z)) ∧ ∀ z, x z = F x z := by
  obtain ⟨todo,plan,all⟩ := schedule fin ac
  obtain ⟨x,hx⟩ := seed
  obtain ⟨y,hy,_,done⟩ := fill plan step dep x hx
  exact ⟨y,hy,fun z => done z (all z)⟩

theorem backward (fin : FiniteGraph Z) (ac : Acyclic d)
    (seed : ∃ x : Z → P, ∀ z, ok z (x z))
    (step : ∀ x, (∀ z, ok z (x z)) → ∀ z, ok z (F x z))
    (dep : ∀ x y z, (∀ w, z ∈ d w → x w = y w) → F x z = F y z) :
    ∃ x, (∀ z, ok z (x z)) ∧ ∀ z, x z = F x z := by
  obtain ⟨todo,plan,all⟩ := schedule fin ac
  obtain ⟨x,hx⟩ := seed
  obtain ⟨y,hy,done⟩ := drain plan step dep (fun z => .inr (all z)) x hx
  exact ⟨y,hy,fun z => done z (all z)⟩

end TLCA12.Offset.Faces
