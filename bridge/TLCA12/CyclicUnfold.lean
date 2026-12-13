import TLCA12.CyclicPair

/-! Why the paired instrument works in an arbitrary ordinary solution.
No inversion of an alleged product type is involved. All unfoldings are
finite substitutions into ordinary open judgments. -/
namespace TLCA12.Offset.Cyclic
open FomegaCollapse Network Rejoin

variable {V : Type} {d : V → List V} {t : V → Nat} {n : Nat}
  {f c : V → Tm} {v : V}

def labels (n : Nat) (f c : V → Tm) (v : V) :=
  some (test (pair (f v) (badTerm n)) (c v))

/-- Which projection to use. Only a left projection needs a rank check. -/
def Feed (d : V → List V) (t : V → Nat) (n : Nat) (f : V → Tm) :=
  ∀ v, f v = badTerm n ∨ ∃ i u, (d v)[i]? = some u ∧
    (f v = right (.var i) ∨ t u < t v ∧ f v = left (.var i))

def Challenge (d : V → List V) (n : Nat) (c : V → Tm) (v : V) :=
  ∃ i u, (d v)[i]? = some u ∧
    (c v = .ap (left (.var i)) (badTerm n) ∨
      ∃ j w, (d v)[j]? = some w ∧ c v = .ap (left (.var i)) (left (.var j)))

private def inputs (d : V → List V) (y : V → Tm) (v : V) (i : Nat) :=
  ((d v)[i]?.map y).getD Fan.delta

private theorem localCut {K : List Kind} {A : V → Con K .star} {Γ : OCtx K}
    {B : Con K .star} {y : V → Tm} {m : Tm} {r : Nat}
    (h : Ranked r ((d v).map A) m B) (hy : ∀ u, Ranked r Γ (y u) (A u)) :
    Ranked r Γ (m.sub (inputs d y v)) B := by
  apply h.cut
  intro i T get _
  rw [List.getElem?_map] at get
  obtain ⟨u,hu,rfl⟩ := Option.map_eq_some_iff.mp get
  simpa only [inputs,hu,Option.map_some,Option.getD_some] using hy u

private theorem atRight (n : Nat) (x w : Tm) (σ : Nat → Tm) :
    Steps (right ((test (pair x (badTerm n)) w).sub σ)) (badTerm n) := by
  rw [testCut,pairCut,badSub]
  exact (Steps.ap (testSteps ..) (.refl _)).trans (rightSteps ..)

private theorem atLeft (n : Nat) (x w : Tm) (σ : Nat → Tm) :
    Steps (left ((test (pair x (badTerm n)) w).sub σ)) (x.sub σ) := by
  rw [testCut,pairCut,badSub]
  exact (Steps.ap (testSteps ..) (.refl _)).trans (leftSteps ..)

private theorem expand {K : List Kind} {A : V → Con K .star} {r : Nat} {Γ : OCtx K}
    (feed : Feed d t n f) (sol : ∀ u, Node r d (labels n f c) A u)
    (init : ∃ z : V → Tm, ∀ u, Ranked r Γ (z u) (A u)) (k : Nat) :
    ∃ y : V → Tm, ∀ u, Ranked r Γ (y u) (A u) ∧ Steps (right (y u)) (badTerm n) ∧
      (t u < k → Steps (left (y u)) (badTerm n)) := by
  let next (z : V → Tm) (u : V) := (test (pair (f u) (badTerm n)) (c u)).sub (inputs d z u)
  have typed (z : V → Tm) (hz : ∀ u, Ranked r Γ (z u) (A u)) (u : V) :
      Ranked r Γ (next z u) (A u) := localCut ((sol u).2 _ rfl) hz
  induction k with
  | zero =>
    obtain ⟨z,hz⟩ := init
    exact ⟨next z,fun u => ⟨typed z hz u,atRight ..,fun h => False.elim (Nat.not_lt_zero _ h)⟩⟩
  | succ k ih =>
    obtain ⟨z,hz⟩ := ih
    refine ⟨next z,fun u => ⟨typed z (fun w => (hz w).1) u,atRight ..,?_⟩⟩
    intro rank
    apply (atLeft n (f u) (c u) (inputs d z u)).trans
    rcases feed u with eq|⟨i,w,hw,eq|⟨lt,eq⟩⟩
    · rw [eq,badSub]
      exact .refl _
    · rw [eq]
      change Steps (right (inputs d z u i)) _
      simpa only [inputs,hw,Option.map_some,Option.getD_some] using (hz w).2.1
    · rw [eq]
      change Steps (left (inputs d z u i)) _
      simpa only [inputs,hw,Option.map_some,Option.getD_some] using (hz w).2.2 (by omega)

/-- Inversion retains the erased test. Two chosen projections would
give a typing of a closed, nonnormalizing self-application. -/
theorem impossible (fin : FiniteGraph V) (feed : Feed d t n f) (bad : Challenge d n c v) :
    ¬ Unbounded d (labels n f c) := by
  classical
  intro full
  obtain ⟨r,K,A,sol⟩ := (finiteOrder fin).mp full
  obtain ⟨xs,_,cover⟩ := fin
  let Γ := xs.map A
  have init : ∃ z : V → Tm, ∀ u, Ranked r Γ (z u) (A u) := by
    refine ⟨fun u => .var (xs.idxOf u),fun u => .var ?_ (sol u).1⟩
    have h := List.idxOf_lt_length_iff.mpr (cover u)
    simp [Γ,h,List.getElem_idxOf h]
  have done (k : Nat) (hk : ∀ w ∈ d v, t w < k) : False := by
    obtain ⟨y,hy⟩ := expand feed sol init k
    have read (i : Nat) (w : V) (h : (d v)[i]? = some w) :
        Steps ((left (.var i)).sub (inputs d y v)) (badTerm n) := by
      change Steps (left (inputs d y v i)) _
      simpa only [inputs,h,Option.map_some,Option.getD_some] using
        (hy w).2.2 (hk w (List.mem_of_getElem? h))
    have wrong : Steps ((c v).sub (inputs d y v)) (.ap (badTerm n) (badTerm n)) := by
      rcases bad with ⟨i,u,hu,eq|⟨j,w,hw,eq⟩⟩
      · rw [eq,Tm.sub,badSub]
        exact .ap (read i u hu) (.refl _)
      · rw [eq,Tm.sub]
        exact .ap (read i u hu) (read j w hw)
    have main : Ranked r ((d v).map A) (test (pair (f v) (badTerm n)) (c v)) (A v) :=
      (sol v).2 _ rfl
    obtain ⟨B,_,_,arg⟩ := main.inv_ap
    have gg := wrong.ranked (localCut arg (fun u => (hy u).1))
    apply forbidden n (r := r) (T := B)
    apply Ranked.unrename (Γ := Γ) (fun _ => Γ.length)
    · simpa only [Tm.ren,badRen] using gg
    · intro i T h
      simp at h
  have cap (ys : List V) : ∃ k, ∀ w ∈ ys, t w < k := by
    induction ys with
    | nil => exact ⟨0,by simp⟩
    | cons w ws ih =>
      obtain ⟨k,h⟩ := ih
      exact ⟨max (t w + 1) k,List.forall_mem_cons.mpr
        ⟨by omega,fun u hu => Nat.lt_of_lt_of_le (h u hu) (Nat.le_max_right ..)⟩⟩
  obtain ⟨k,hk⟩ := cap (d v)
  exact done k hk

end TLCA12.Offset.Cyclic
