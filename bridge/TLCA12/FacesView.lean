import TLCA12.FacesNode

/-! What a single valuation displays. The declaration of a port is
the join of all requests made at its occurrences, across all vertices. -/
namespace TLCA12.Offset.Faces
open FomegaCollapse
noncomputable section

variable {K : List Kind} {V E X : Type} {G : Diagram V E X} {p : V → Option Tm}
  {A : V → Con K .star} {B : E → Con K .star}

namespace Nodes
variable (s : Nodes G p A B) (vs : List V) (ρ : Env Form K)
  (x : E → Point) (t : V → Point)

def output (v : V) := (see A ρ v).observe Dim.id (value s ρ x v) (t v)

variable [DecidableEq E]

def batch (e : E) := vs.flatMap fun v => requests e (G.slots v) (query s ρ x t v)
def need (e : E) := join (see B ρ e) (batch s vs ρ x t e)
def input (e : E) := (see B ρ e).observe Dim.id (x e) (need s vs ρ x t e)

variable {ρ x t}

theorem batch_ok (he : model.EnvOk ρ) (hp : ∀ e, (see B ρ e).pos.ok Dim.id (x e))
    (ht : ∀ v, (see A ρ v).neg.ok Dim.id (t v)) (e : E) :
    ∀ y ∈ batch s vs ρ x t e, (see B ρ e).neg.ok Dim.id y := by
  intro y mem
  obtain ⟨v,_,hy⟩ := List.mem_flatMap.mp mem
  exact requests_ok (query_ok s he hp ht v) e y hy

theorem need_ok (he : model.EnvOk ρ) (hp : ∀ e, (see B ρ e).pos.ok Dim.id (x e))
    (ht : ∀ v, (see A ρ v).neg.ok Dim.id (t v)) (e : E) :
    (see B ρ e).neg.ok Dim.id (need s vs ρ x t e) :=
  join_ok (model.den_ok (B e) he) (batch_ok s vs he hp ht e)

theorem need_dep {t' : V → Point} (e : E)
    (eq : ∀ v, e ∈ G.slots v → t v = t' v) :
    need s vs ρ x t e = need s vs ρ x t' e := by
  unfold need batch
  congr 2
  funext v
  by_cases h : e ∈ G.slots v
  · simp only [query,eq v h]
  · rw [requests_missing h,requests_missing h]

theorem good (all : ∀ v, v ∈ vs)
    (he : model.EnvOk ρ) (hp : ∀ e, (see B ρ e).pos.ok Dim.id (x e))
    (ht : ∀ v, (see A ρ v).neg.ok Dim.id (t v))
    (v : V) (a : Tm) (ha : p v = some a) :
    Good ((G.slots v).map (input s vs ρ x t)) a (output s ρ x t v) := by
  have h := (s v).sound ha he (by rw [context]; exact inputs hp _) (ht v)
  rw [context] at h
  apply h.mono
  intro i T atIndex
  obtain ⟨e,y,mem,hreq,rfl⟩ := lookup atIndex
  have inBatch : y ∈ batch s vs ρ x t e :=
    List.mem_flatMap.mpr ⟨v,all v,hreq⟩
  apply read_join (model.den_ok (B e) he) (hp e) (batch_ok s vs he hp ht e) inBatch
  exact Good.var (by simp only [List.getElem?_map,mem,Option.map_some,input,need,see])

variable {σ : Env Form K} {x' : E → Point} {t' : V → Point}

omit [DecidableEq E] in
theorem output_act (he : model.EnvOk ρ) (hp : ∀ e, (see B ρ e).pos.ok Dim.id (x e))
    (ht : ∀ v, (see A ρ v).neg.ok Dim.id (t v)) (u : Dim)
    (env : model.actEnv ρ u = σ)
    (pos : ∀ e, (see B ρ e).pos.act Dim.id u (x e) = x' e)
    (neg : ∀ v, (see A ρ v).neg.act Dim.id u (t v) = t' v) (v : V) :
    (output s ρ x t v).act u = output s σ x' t' v := by
  obtain ⟨_,a⟩ := model.den_ok (A v) he
  have lift := (s v).give_nat u he (by rw [context]; exact inputs hp _)
  rw [context,inputs_act,env] at lift
  have epos : (fun e => (see B ρ e).pos.act Dim.id u (x e)) = x' := funext pos
  rw [epos] at lift
  have obs := a.observe_nat u (value_ok s he hp v) (ht v)
  rw [Dim.id_comp,neg v] at obs
  change (model.den (A v) ρ).pos.act Dim.id u (value s ρ x v) = value s σ x' v at lift
  rw [lift] at obs
  unfold output see
  rw [← env,← model.den_nat (A v) he,env,Form.pull_observe,Dim.comp_id]
  exact obs

theorem need_act (he : model.EnvOk ρ) (hp : ∀ e, (see B ρ e).pos.ok Dim.id (x e))
    (ht : ∀ v, (see A ρ v).neg.ok Dim.id (t v)) (u : Dim)
    (env : model.actEnv ρ u = σ)
    (pos : ∀ e, (see B ρ e).pos.act Dim.id u (x e) = x' e)
    (neg : ∀ v, (see A ρ v).neg.act Dim.id u (t v) = t' v) (e : E) :
    (see B ρ e).neg.act Dim.id u (need s vs ρ x t e) = need s vs σ x' t' e := by
  have act (v : V) :
      (requests e (G.slots v) (query s ρ x t v)).map ((see B ρ e).neg.act Dim.id u) =
      requests e (G.slots v) (query s σ x' t' v) := by
    rw [← requests_act,← context]
    have h := (s v).ask_nat u he (by rw [context]; exact inputs hp _) (ht v)
    have epos : (fun e => (see B ρ e).pos.act Dim.id u (x e)) = x' := funext pos
    rw [context,inputs_act,env,epos,neg v] at h
    rw [context,h]
  unfold need
  rw [join_act (model.den_ok (B e) he) (batch_ok s vs he hp ht e)]
  have out : (see B ρ e).pull u = see B σ e := by
    unfold see
    rw [model.den_nat _ he,env]
  rw [out]
  unfold batch
  simp only [List.map_flatMap,act]

theorem input_act (he : model.EnvOk ρ) (hp : ∀ e, (see B ρ e).pos.ok Dim.id (x e))
    (ht : ∀ v, (see A ρ v).neg.ok Dim.id (t v)) (u : Dim)
    (env : model.actEnv ρ u = σ)
    (pos : ∀ e, (see B ρ e).pos.act Dim.id u (x e) = x' e)
    (neg : ∀ v, (see A ρ v).neg.act Dim.id u (t v) = t' v) (e : E) :
    (input s vs ρ x t e).act u = input s vs σ x' t' e := by
  obtain ⟨_,a⟩ := model.den_ok (B e) he
  have obs := a.observe_nat u (hp e) (need_ok s vs he hp ht e)
  rw [Dim.id_comp,pos e,need_act s vs he hp ht u env pos neg e] at obs
  unfold input see
  rw [← env,← model.den_nat (B e) he,env,Form.pull_observe,Dim.comp_id]
  exact obs

end Nodes
end
end TLCA12.Offset.Faces
