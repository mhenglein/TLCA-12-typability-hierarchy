import TLCA12.Network

/-!
At order zero an edge already matters. Split D D K into the normal
producer D and the normal client x D K, keeping the declaration shared.
-/
namespace TLCA12.Network
open FomegaCollapse Tm

variable {V : Type} {d : V → List V} {u v : V} {r : Nat}

def Edgeless (d : V → List V) := ∀ v, d v = []

def Realizes (d : V → List V) (r : Nat) :=
  ∃ t : V → Tm, (∀ v, (t v).Normal) ∧
    ∀ i, AtOrder i d (fun v => some (t v)) ↔ r ≤ i

private theorem inScope {K : List Kind} {Γ : OCtx K} {A} {t : Tm}
    (h : Omega Γ t A) : t.Below Γ.length := by
  induction h with
  | var e => exact (List.getElem?_eq_some_iff.mp e).choose
  | ap _ _ hf hx => exact ⟨hf,hx⟩
  | lam _ h => exact h
  | gen _ h => simpa [OCtx.wk] using h
  | inst _ _ h | conv _ _ h => exact h

theorem independent (empty : Edgeless d) {t : V → Tm}
    (normal : ∀ v, (t v).Normal) (h : Unbounded d (fun v => some (t v))) :
    AtOrder 0 d (fun v => some (t v)) := by
  obtain ⟨K,A,hA⟩ := h
  have each (v) : ∃ B : Con [] .star, Ranked 0 [] (t v) B := by
    have ht := hA v _ rfl
    rw [empty v] at ht
    exact normal_typable (inScope ht) (normal v)
  obtain ⟨B,hB⟩ := Classical.axiomOfChoice each
  refine ⟨[],B,fun v => ⟨(hB v).fits,?_⟩⟩
  intro m he
  cases he
  rw [empty v]
  exact hB v

/-- Factor the first D without losing any quantification above the inner call.
In the generalization case the producer takes the binder too. -/
private theorem factor {W : World} {Γ : Ctx W} {B : Ty W} (h : Has Γ (.ap D D) B) :
    ∃ T, Has [] D T ∧ Has [T] (.ap (.var 0) D) B := by
  generalize eq : Tm.ap D D = t at h
  induction h with
  | var | lam => contradiction
  | ap hf hx _ _ =>
    cases eq
    have hd := hf.crop (n := 0) (by simp [D,Below] : D.Below 0)
    have hx' := hx.crop (n := 0) (by simp [D,Below] : D.Below 0)
    rw [List.take_zero] at hd hx'
    exact ⟨_,hd,.ap (.var rfl) (hx'.rename Nat.succ (by simp))⟩
  | inst C _ ih =>
    obtain ⟨T,ht,hf⟩ := ih eq
    exact ⟨T,ht,.inst C hf⟩
  | @gen W Δ t k A _ ih =>
    obtain ⟨T,ht,hf⟩ := ih eq
    let U := Ty.all k T
    have use : Has (Ctx.wk [U] k) (.var 0) T := Has.expand (Has.var rfl (A := U))
    refine ⟨U,.gen ht,.gen ?_⟩
    rw [← Tm.sub_id (.ap (.var 0) D)]
    apply hf.cut
    intro i C hc
    cases i with
    | zero =>
      have e : T = C := by simpa using hc
      exact e ▸ use
    | succ i => simp at hc

def client : Tm := .ap (.ap (.var 0) D) Tm.K

private theorem splitDDK :
    ∃ (K : List Kind) (A B : Con K .star), Ranked 1 [] D A ∧ Ranked 1 [A] client B := by
  obtain ⟨_,_,hf,hk⟩ := TwoExample.DDK.has.inv_ap
  obtain ⟨T,hD,hf'⟩ := factor hf
  have hc := Has.ap hf' (hk.rename Nat.succ (by simp))
  exact ⟨_,_,_,hD.toRanked Target.singletonNames,hc.toRanked Target.singletonNames⟩

private theorem joinDDK {K : List Kind} {A B : Con K .star}
    (hd : Ranked 0 [] D A) (hc : Ranked 0 [A] client B) : False :=
  Ranked.no_DDK (hc.beta hd)

section
variable [DecidableEq V]

private def pair (d : V → List V) (u v w : V) :=
  if w = v then client.ren (slots [u] (d v)) else D

theorem edge (e : u ∈ d v) (ne : u ≠ v) : Realizes d 1 := by
  have ready : ∀ a ∈ [u], a ∈ d v := by simpa using e
  have high : AtOrder 1 d (fun w => some (pair d u v w)) := by
    obtain ⟨K,A,B,ha,hb⟩ := splitDDK
    let T (w) := if w = v then B else A
    refine ⟨K,T,fun w => ?_⟩
    by_cases ew : w = v
    · subst w
      have hctx : [u].map T = [A] := by simp [T,ne]
      rw [← hctx] at hb
      have ht := hb.rename (slots [u] (d v)) (Δ := (d v).map T)
        (fun i _ hi => (lookup T ready i).trans hi)
      exact ⟨by simpa [T] using hb.fits, by simpa [pair,T] using ht⟩
    · have ht : Ranked 1 ((d w).map T) D A := ha.rename Nat.succ (by simp)
      exact ⟨by simpa [T,ew] using ha.fits, by simpa [pair,T,ew] using ht⟩
  have low : ¬ AtOrder 0 d (fun w => some (pair d u v w)) := by
    rintro ⟨K,T,hT⟩
    have hu := (hT u).2 _ rfl
    have hv := (hT v).2 _ rfl
    simp only [pair,ne,↓reduceIte] at hu hv
    have hd : Ranked 0 [] D (T u) := by
      apply Ranked.unrename (t := D) (Γ := (d u).map T) (fun _ => (d u).length)
      · exact hu
      · simp
    have hc : Ranked 0 ([u].map T) client (T v) :=
      Ranked.unrename (slots [u] (d v)) hv (fun i _ hi => (lookup T ready i).symm.trans hi)
    exact joinDDK hd hc
  refine ⟨pair d u v,?_,?_⟩
  · intro w
    unfold pair
    split
    · simp [client, Tm.ren, Tm.Normal, D, Tm.K]
    · exact num_normal 2
  · intro i
    constructor
    · intro hi
      cases i with
      | zero => exact False.elim (low hi)
      | succ => omega
    · exact high.mono

end

theorem zero (d : V → List V) : Realizes d 0 := by
  let A := Con.dummy [] .star
  refine ⟨fun _ => identity,fun _ => trivial,fun i => ⟨fun _ => Nat.zero_le _,fun _ => ?_⟩⟩
  have ha : A.Fits i := Con.dummy_fits [] (Nat.zero_le _)
  refine ⟨[],fun _ => .arr A A,fun _ => ⟨⟨ha,ha⟩,?_⟩⟩
  intro t e
  cases e
  exact .lam (.var rfl ha) ha

/-- The complete spectrum for normal definitions is {0}, {0,1} or ℕ.
'Realizes' specifies the least order by quantifying over all finite orders. -/
theorem spectrum (fin : FiniteGraph V) :
    Realizes d r ↔ r = 0 ∨ (r = 1 ∧ ¬ Edgeless d) ∨ ¬ Acyclic d := by
  classical
  constructor
  · rintro ⟨t,normal,cut⟩
    have h := ((cut r).mpr (Nat.le_refl _)).omega
    by_cases ac : Acyclic d
    · have le := (cut 1).mp ((classification fin (Nat.le_refl 1)).mpr ac _ h)
      by_cases he : Edgeless d
      · have := (cut 0).mp (independent he normal h)
        exact .inl (by omega)
      · exact (show r = 0 ∨ r = 1 by omega).imp_right (fun e => .inl ⟨e,he⟩)
    · exact .inr (.inr ac)
  · intro h
    by_cases eq : r = 0
    · subst r
      exact zero d
    by_cases ac : Acyclic d
    · obtain ⟨rfl,ne⟩ := (h.resolve_left eq).resolve_right (fun nc => nc ac)
      obtain ⟨v,hv⟩ := Classical.not_forall.mp ne
      obtain ⟨u,hu⟩ := List.exists_mem_of_ne_nil _ hv
      exact edge hu (fun e => ac v ⟨0,.snoc .nil (e ▸ hu)⟩)
    · obtain ⟨t,hn,cut⟩ := hierarchy ac (r-1)
      exact ⟨t,hn,fun i => (cut i).trans (by omega)⟩

/-- With redexes allowed, replace "has an edge" by "has a vertex".
An isolated vertex can carry the entire D D K. -/
theorem unrestrictedSpectrum (fin : FiniteGraph V) :
    (∃ t : V → Tm, ∀ i, AtOrder i d (fun v => some (t v)) ↔ r ≤ i) ↔
      r = 0 ∨ (r = 1 ∧ Nonempty V) ∨ ¬ Acyclic d := by
  classical
  constructor
  · rintro ⟨t,cut⟩
    by_cases ac : Acyclic d
    · have h := ((cut r).mpr (Nat.le_refl _)).omega
      have le := (cut 1).mp ((classification fin (Nat.le_refl 1)).mpr ac _ h)
      by_cases hn : Nonempty V
      · exact (show r = 0 ∨ r = 1 by omega).imp_right (fun e => .inl ⟨e,hn⟩)
      · have h₀ : AtOrder 0 d (fun v => some (t v)) :=
          ⟨[],fun _ => Con.dummy [] .star,fun v => False.elim (hn ⟨v⟩)⟩
        have := (cut 0).mp h₀
        exact .inl (by omega)
    · exact .inr (.inr ac)
  · intro h
    by_cases easy : r = 0 ∨ ¬ Acyclic d
    · obtain ⟨t,_,cut⟩ := (spectrum (d := d) (r := r) fin).mpr
        (easy.imp_right (fun e => .inr e))
      exact ⟨t,cut⟩
    obtain ⟨rfl,⟨v⟩⟩ := (h.resolve_left (fun e => easy (.inl e))).resolve_right
      (fun e => easy (.inr e))
    let t := Tm.ap (.ap D D) Tm.K
    have ht := TwoExample.DDK.has.toRanked Target.singletonNames
    have full : AtOrder 1 d (fun _ => some t) := by
      refine ⟨[.star],fun _ => _,fun w => ⟨ht.fits,?_⟩⟩
      intro m e
      cases e
      exact ht.rename Nat.succ (by simp)
    refine ⟨fun _ => t,fun i => ⟨?_,full.mono⟩⟩
    rintro ⟨K,T,hT⟩
    cases i with
    | zero => exact False.elim (Ranked.no_DDK ((hT v).2 _ rfl))
    | succ => omega

end TLCA12.Network
