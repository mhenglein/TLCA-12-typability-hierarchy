import TLCA12.SchemeWords

/-!
An ordered list of paths describes the input types. The result has
one further path. All paths use the same root and the same substitutions.
-/
namespace TLCA12.Scheme
open FomegaCollapse

variable {X : Type} {r n : Nat} {D : Alphabet X} {us : List (List X)} {v : List X}
  {t : Tm}

def Pattern (D : Alphabet X) (r : Nat) (us : List (List X)) (v : List X) (t : Tm) :=
  ∃ (V : List Kind) (S : Action D r V) (P : Con V .star), P.Fits r ∧
    Ranked r (us.map (fun u => S.run u P)) t (S.run v P)

def Ordinary (r n : Nat) (t : Tm) :=
  ∃ (V : List Kind) (Γ : OCtx V) (A : Con V .star), Γ.length = n ∧ Ranked r Γ t A

def AnyOrder (n : Nat) (t : Tm) :=
  ∃ (V : List Kind) (Γ : OCtx V) (A : Con V .star), Γ.length = n ∧ Omega Γ t A

theorem forget (h : Pattern D r us v t) : Ordinary r us.length t := by
  obtain ⟨V,S,P,_,f⟩ := h
  exact ⟨V,_,_,List.length_map _,f⟩

theorem descend (h : AnyOrder n t) (hr : 1 ≤ r) : Ordinary r n t := by
  obtain ⟨V,Γ,A,len,f⟩ := h
  obtain ⟨Δ,B,e,g⟩ := collapse f
  exact ⟨_,_,_,(List.length_map _).trans (e.trans len),(g.toRanked Target.singletonNames).mono hr⟩

/-- At fixed order we can leave all inputs interchangeable if their
types are unconstrained. The result can be chosen closed. -/
theorem inputs (h : Ordinary r n t) :
    ∃ A : Con [] .star, Ranked r (List.replicate n (bot [])) t A := by
  obtain ⟨V,Γ,A,rfl,f⟩ := h
  let s : KSub V [] := fun ⦃j⦄ _ => Con.dummy [] j
  have g := f.sub s (fun ⦃_⦄ _ hj => Con.dummy_fits [] hj)
  refine ⟨A.sub s,?_⟩
  rw [← Tm.sub_id t]
  apply g.cut
  intro i B hget hb
  have idx : i < Γ.length := by
    obtain ⟨e,_⟩ := List.getElem?_eq_some_iff.mp hget
    rwa [List.length_map] at e
  have ht : Ranked r (List.replicate Γ.length (bot [])) (.var i) (bot []) :=
    .var (by simp [idx]) botFits
  exact .inst B ht hb

private def select (i n : Nat) : Nat → Nat
  | 0 => i
  | _+1 => n

private theorem slot {V : List Kind} {A : Con V .star} {Γ : OCtx V}
    {i : Nat} (h : Γ[i]? = some A) (j : Nat) :
    Γ[select i Γ.length j]? = [A][j]? := by
  cases j with
  | zero => exact h
  | succ j => simp [select]

private theorem normal {m : Tm} (f : Nat → Nat) (h : m.Normal) : (m.ren f).Normal := by
  induction m generalizing f with
  | var => trivial
  | lam _ ih => exact ih _ h
  | ap a b ih jh =>
    refine ⟨ih f h.1,jh f h.2.1,?_⟩
    cases a with
    | lam t => exact (h.2.2 _ rfl).elim
    | _ => simp [Tm.ren]

/-- A single compatible input suffices. All other declarations may
even be repetitions of that slot or of the result path. -/
theorem hard [DecidableEq X] {u : List X} (mem : u ∈ us) (h : Compatible D u v)
    (j : Nat) : ∃ b, Tm.Normal b ∧ Ordinary 0 us.length b ∧
      ∀ r, Pattern D r us v b ↔ j < r := by
  obtain ⟨i,e⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨b,hb⟩ : ∃ b, Tm.witness j = .lam b := ⟨_,rfl⟩
  have hn := Tm.witness_normal j
  rw [hb] at hn
  have move {V : List Kind} (f : List X → Con V .star) (l : Nat) :
      (us.map f)[select i us.length l]? = [f u][l]? := by
    have hget : (us.map f)[i]? = some (f u) := by simp [e]
    simpa only [List.length_map] using slot hget l
  refine ⟨b.ren (select i us.length),normal _ hn,?_,?_⟩
  · obtain ⟨A,ht⟩ := witness_order_zero j
    rw [hb] at ht
    obtain ⟨P,B,body⟩ := ht.body.forget
    let f := fun _ : List X => P
    exact ⟨[],us.map f,B,List.length_map _,body.rename _
      (fun l _ hl => (move f l).trans hl)⟩
  · intro r
    rw [← exactOrder h r j,hb]
    constructor
    · rintro ⟨V,S,P,p,typed⟩
      let f := fun w => S.run w P
      have one : Ranked r [f u] b (f v) :=
        Ranked.unrename _ typed (fun l _ hl => (move f l).symm.trans hl)
      exact ⟨V,S,P,p,.lam one (S.fit _ p)⟩
    · rintro ⟨V,S,P,p,typed⟩
      exact ⟨V,S,P,p,typed.inv_lam.rename _
        (fun l _ hl => (move (fun w => S.run w P) l).trans hl)⟩

end TLCA12.Scheme
