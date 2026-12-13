import TLCA12.InterfaceOrder

/-!
Relate Peng's observations to the network criterion. Positive points flow
forward. Negative challenges are chosen by the backward lemma. A vertex
with a constant observation can supply that tree in either direction.
-/
namespace TLCA12.Interface
open FomegaCollapse Network

variable {V : Type} {K : List Kind} {A : V → Con K .star}
  {F : V → Form} {P Q : V → Point} {ρ : Env Form K}
  {d g : V → List V} {p : V → Option Tm} {past todo xs : List V}

noncomputable def forms (ρ : Env Form K) (A : V → Con K .star) (v : V) :=
  model.den (A v) ρ

def Rigid (F : Form) :=
  ∀ x y z w, F.observe Dim.id x y = F.observe Dim.id z w

def Values (F : V → Form) (P : V → Point) :=
  ∀ v, (F v).pos.ok Dim.id (P v)

def Offers (F : V → Form) (P : V → Point) (v : V) (X : Tree) :=
  ∃ n, (F v).neg.ok Dim.id n ∧ (F v).observe Dim.id (P v) n = X

theorem rigidUnique {v : V} (h : Rigid (F v)) : Unique (Offers F P) v := by
  rintro _ _ ⟨x,_,rfl⟩ ⟨y,_,rfl⟩
  exact h _ _ _ _

theorem directed (ok : ∀ v, (F v).Ok) (val : Values F P) :
    Directed (Offers F P) := by
  rintro v _ _ ⟨n,hn,rfl⟩ ⟨m,hm,rfl⟩
  obtain ⟨a,h⟩ := ok v
  let q := (F v).core.joinN Dim.id n m
  exact ⟨_,⟨q,h.core.joinN_ok hn hm,rfl⟩,fun _ _ => h.good_join false (val v) hn hm,
    fun _ _ => h.good_join true (val v) hn hm⟩

private theorem inputs (val : Values F P) (xs : List V) :
    Gam.pOk (xs.map F) (xs.map P) := by
  induction xs with
  | nil => simp
  | cons v xs ih => exact Gam.pOk_cons.mpr ⟨val v,ih⟩

private theorem needsView {ns : List Point} (hn : Gam.nOk (xs.map F) ns) :
    Needs (Offers F P) xs (Gam.view (xs.map F) (xs.map P) ns) := by
  induction xs generalizing ns with
  | nil => simp [Needs]
  | cons v xs ih =>
    cases ns with
    | nil => simp at hn
    | cons n ns =>
      obtain ⟨hv,ht⟩ := Gam.nOk_cons.mp hn
      intro i X h
      cases i with
      | zero =>
        cases h
        exact ⟨v,rfl,n,hv,rfl⟩
      | succ i => exact ih ht i X h

/-- Compute the value at one output from an earlier choice of input values.
Only the sets of input observations must survive the later choices. -/
private theorem chooseOutput (src : Solves d p A) (he : model.EnvOk ρ)
    (val : Values (forms ρ A) P) (v : V) :
    ∃ x, (forms ρ A v).pos.ok Dim.id x ∧
      ∀ Q, Q v = x → (∀ u ∈ d v, P u = Q u ∨ Rigid (forms ρ A u)) →
        Supports (Offers (forms ρ A) Q) d p v := by
  cases e : p v with
  | none => exact ⟨_, val v, by simp [Supports,e]⟩
  | some t =>
    obtain ⟨s,win⟩ := (src v t e).interpret
    have ctx : model.ctx ((d v).map A) ρ = (d v).map (forms ρ A) := by
      simp only [Frame.ctx, List.map_map, Function.comp_def]
      rfl
    have hp : Gam.pOk (model.ctx ((d v).map A) ρ) ((d v).map P) :=
      ctx.symm ▸ inputs val (d v)
    refine ⟨_,win.fwd_ok he hp,?_⟩
    intro Q hq keep t' eq X hx
    rw [e] at eq
    cases eq
    obtain ⟨n,hn,rfl⟩ := hx
    rw [hq]
    refine ⟨_,?_,win.sound he hp hn⟩
    have hneg := win.bwd_ok he hp hn
    rw [ctx] at hneg ⊢
    intro i T ht
    obtain ⟨u,hu,y,hy,ey⟩ := needsView (P := P) hneg i T ht
    refine ⟨u,hu,y,hy,?_⟩
    rcases keep u (List.mem_of_getElem? hu) with same | constant
    · rwa [← same]
    · exact (constant _ _ _ _).trans ey

theorem forward (src : Solves d p A) (he : model.EnvOk ρ)
    (cut : ∀ v u, u ∈ d v → u ∈ g v ∨ Rigid (forms ρ A u))
    (plan : Network.Plan g past todo) (val : Values (forms ρ A) P) :
    ∃ Q, Values (forms ρ A) Q ∧ (∀ u ∈ past, Q u = P u) ∧
      ∀ v ∈ todo, Supports (Offers (forms ρ A) Q) d p v := by
  classical
  induction todo generalizing past P with
  | nil => exact ⟨P,val,by simp⟩
  | cons v todo ih =>
    obtain ⟨fresh,ready,next⟩ := plan
    obtain ⟨x,hx,step⟩ := chooseOutput src he val v
    let P' (u) := if u = v then x else P u
    have val' : Values (forms ρ A) P' := by
      intro u
      unfold P'
      split
      · subst u; exact hx
      · exact val u
    obtain ⟨Q,hQ,agree,rest⟩ := ih next val'
    have old (u) (hu : u ∈ past) : Q u = P u := by
      have ne : u ≠ v := fun e => fresh (e ▸ hu)
      exact (agree _ (List.mem_cons_of_mem _ hu)).trans (ite_eq_right ne)
    refine ⟨Q,hQ,old,?_⟩
    intro w hw
    rcases List.mem_cons.mp hw with rfl | e
    · exact step Q ((agree _ (by simp)).trans (ite_eq_left rfl))
        (fun u hu => (cut w u hu).imp_left (fun e => (old _ (ready u e)).symm))
    · exact rest _ e

/-- All declared types come from a single compatible choice of observations. -/
theorem observeNetwork (fin : FiniteGraph V) (src : Solves d p A)
    (he : model.EnvOk ρ) (dag : Acyclic g)
    (cut : ∀ v u, u ∈ d v → u ∈ g v ∨ Rigid (forms ρ A u)) :
    ∃ T, (∀ v, ∃ x n, (forms ρ A v).observe Dim.id x n = T v) ∧
      ∀ v, Solved d p T v := by
  obtain ⟨todo,plan,all⟩ := schedule fin dag
  have ok (v) : (forms ρ A v).Ok := model.den_ok (A v) he
  have val : Values (forms ρ A) (fun v => (forms ρ A v).pos.pt Dim.id) := by
    intro v
    obtain ⟨_,hr⟩ := ok v
    exact hr.pos.tr.pt_ok _
  obtain ⟨P,hP,_,hs⟩ := forward src he cut plan val
  have init (v) : Offers (forms ρ A) P v
      ((forms ρ A v).observe Dim.id (P v) ((forms ρ A v).neg.pt Dim.id)) := by
    obtain ⟨_,hr⟩ := ok v
    exact ⟨_,hr.neg.tr.pt_ok _,rfl⟩
  obtain ⟨T,hT,sol⟩ := backward (directed ok hP) (fun v => hs v (all v))
    (fun v u e => (cut v u e).imp_right rigidUnique) plan init
  refine ⟨T,?_,fun v => sol v (all v)⟩
  intro v
  obtain ⟨n,_,e⟩ := hT v
  exact ⟨P v,n,e⟩

end TLCA12.Interface
