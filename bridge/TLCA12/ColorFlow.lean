import TLCA12.ColorRead

/-!
Partially prescribed interfaces in one fixed kind context. Prescription
labels can repeat. Two different definitions with the same prescription
receive literally the same new type.
-/
namespace TLCA12.Color
open FomegaCollapse Network Interface

variable {V : Type} {K : List Kind} {A : V → Con K .star}
  {d : V → List V} {p : V → Option Tm} {S : V → Option (Simple K)}
  {v : V} {t : Tm} {T : V → Tree} {s : Simple K}

def accepts (S : V → Option (Simple K)) (A : V → Con K .star) :=
  ∀ v s, S v = some s → (A v).Conv s.source

def partialGraph (d : V → List V) (S : V → Option (Simple K)) (v : V) :=
  (d v).filter (fun u => (S u).isNone)

def fixAt (S : V → Option (Simple K)) (T : V → Tree) (v : V) :=
  match S v with
  | none => T v
  | some s => s.paint

private theorem changeInputs (e : ∀ v s, S v = some s → T v = coat s.paint)
    (h : Good ((d v).map T) t (T v)) :
    Good ((d v).map (fixAt S T)) t (fixAt S T v) := by
  have move : Good ((d v).map (fixAt S T)) t (T v) := by
    apply h.mono
    intro i X hx
    rw [List.getElem?_map] at hx
    obtain ⟨u,hu,rfl⟩ := Option.map_eq_some_iff.mp hx
    have hv : Good ((d v).map (fixAt S T)) (.var i) (fixAt S T u) :=
      Good.var (by simp [hu])
    cases hs : S u with
    | none => simpa only [fixAt,hs] using hv
    | some a =>
      rw [e _ _ hs,coat]
      apply Good.gen
      apply Good.var
      simp [List.map_map,hu,fixAt,hs]
  cases hs : S v with
  | none => simpa only [fixAt,hs] using move
  | some a =>
    rw [e _ _ hs] at move
    simpa only [fixAt,hs] using Good.vac move

theorem choose (fin : FiniteGraph V) (src : Solves d p A)
    (marks : accepts S A) (ok : Acyclic (partialGraph d S)) :
    ∃ Y, (∀ v s, S v = some s → Y v = s.paint) ∧ ∀ v, Solved d p Y v := by
  have seen (v a) (e : S v = some a) :
      forms (named K) A v = model.den a.source (named K) :=
    model.den_conv (marks v a e) (namedOk K)
  have cut (v u) (e : u ∈ d v) :
      u ∈ partialGraph d S v ∨ Rigid (forms (named K) A u) := by
    cases h : S u with
    | none => exact Or.inl (by simp [partialGraph,h,e])
    | some a => exact Or.inr (by rw [seen _ _ h]; exact a.rigid)
  obtain ⟨T,obs,sol⟩ := observeNetwork fin src (namedOk K) ok cut
  have eq (v a) (h : S v = some a) : T v = coat a.paint := by
    obtain ⟨x,y,z⟩ := obs v
    rw [← z,seen v a h,a.seen,Tree.act_id]
  exact ⟨fixAt S T,fun _ _ e => by simp [fixAt,e],
    fun v m hm => changeInputs eq (sol v m hm)⟩

theorem common (fin : FiniteGraph V) (sol : ∀ v, Solved d p T v) (K : List Kind) :
    ∃ b, ∀ k ≥ b, ∀ v, Node 1 d p (fun v => decode K k (T v)) v := by
  let holds (v : V) (k : Nat) := Node 1 d p (fun v => decode K k (T v)) v
  have one (v : V) : ∃ b, ∀ k ≥ b, holds v k := by
    cases e : p v with
    | none => exact ⟨0,fun _ _ => ⟨Target.read_fits ..,by simp [e]⟩⟩
    | some m =>
      obtain ⟨b,hb⟩ := realize (sol v m e) K
      refine ⟨b,fun k hk => ⟨Target.read_fits ..,?_⟩⟩
      intro t et
      rw [e] at et
      cases et
      simpa only [List.map_map,Function.comp_def] using hb k hk
  obtain ⟨vs,_,all⟩ := fin
  have enough (xs : List V) : ∃ b, ∀ k ≥ b, ∀ v ∈ xs, holds v k := by
    induction xs with
    | nil => exact ⟨0,by simp⟩
    | cons v xs ih =>
      obtain ⟨a,ha⟩ := one v
      obtain ⟨b,hb⟩ := ih
      refine ⟨max a b,fun k hk w hw => ?_⟩
      rcases List.mem_cons.mp hw with rfl | h
      · exact ha k (Nat.max_le.mp hk).1
      · exact hb k (Nat.max_le.mp hk).2 w h
  obtain ⟨b,h⟩ := enough vs
  exact ⟨b,fun k hk v => h k hk v (all v)⟩

theorem preserve (fin : FiniteGraph V) (src : Solves d p A)
    (marks : accepts S A) (ok : Acyclic (partialGraph d S)) :
    ∃ b, ∀ k ≥ b, ∃ B : V → Con K .star,
      (∀ v, Node 1 d p B v) ∧ ∀ v s, S v = some s → B v = s.target k := by
  obtain ⟨T,eq,sol⟩ := choose fin src marks ok
  obtain ⟨b,hb⟩ := common fin sol K
  exact ⟨b,fun k hk => ⟨_,hb k hk,fun v s e => by rw [eq v s e,decode_tree]⟩⟩

end TLCA12.Color
