import FomegaCollapse

/-! Merge the challenges for distinct occurrences of a single declaration.
Peng's private coordinate for negative points lets one reopen every request. -/
namespace TLCA12.Offset.Faces
open FomegaCollapse

variable {E : Type} {A : Form} {xs : List Point} {p t : Point}
  {U : E → Form} {f : E → Point} {es : List E} {u : Dim}

def join (A : Form) : List Point → Point
  | [] => A.neg.pt Dim.id
  | x :: xs => A.core.joinN Dim.id x (join A xs)

theorem join_ok (ha : A.Ok) (ok : ∀ x ∈ xs, A.neg.ok Dim.id x) :
    A.neg.ok Dim.id (join A xs) := by
  obtain ⟨_,a⟩ := ha
  induction xs with
  | nil => exact a.neg.tr.pt_ok Dim.id
  | cons x xs ih =>
    exact a.core.joinN_ok (ok x List.mem_cons_self)
      (ih (fun y h => ok y (List.mem_cons_of_mem _ h)))

theorem read_join (ha : A.Ok) (hp : A.pos.ok Dim.id p)
    (ok : ∀ x ∈ xs, A.neg.ok Dim.id x) (mem : t ∈ xs) {Γ : List Tree} {m : Tm}
    (g : Good Γ m (A.observe Dim.id p (join A xs))) :
    Good Γ m (A.observe Dim.id p t) := by
  obtain ⟨_,a⟩ := ha
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    have hx := ok x List.mem_cons_self
    have rest : ∀ y ∈ xs, A.neg.ok Dim.id y := fun y h => ok y (List.mem_cons_of_mem _ h)
    have hr := join_ok ⟨_,a⟩ rest
    rcases List.mem_cons.mp mem with rfl | mem
    · exact a.good_join false hp hx hr g
    · exact ih rest mem (a.good_join true hp hx hr g)

theorem join_act (ha : A.Ok) (ok : ∀ x ∈ xs, A.neg.ok Dim.id x) (u : Dim) :
    A.neg.act Dim.id u (join A xs) =
      join (A.pull u) (xs.map (A.neg.act Dim.id u)) := by
  obtain ⟨_,a⟩ := ha
  induction xs with
  | nil =>
    simpa only [join,List.map_nil,Form.pull_neg,Fam.pull_pt,Dim.comp_id,Dim.id_comp]
      using a.neg.laws.pt Dim.id u
  | cons x xs ih =>
    have hx := ok x List.mem_cons_self
    have rest : ∀ y ∈ xs, A.neg.ok Dim.id y := fun y h => ok y (List.mem_cons_of_mem _ h)
    have hr := join_ok ⟨_,a⟩ rest
    simp only [join,List.map_cons,← ih rest,Form.pull_core,Fam.joinN_pull,Dim.comp_id]
    simpa only [Form.neg,Dim.id_comp] using a.core.joinN_act u hx hr

variable [DecidableEq E]

def requests (e : E) : List E → List Point → List Point
  | a::as, x::xs => if a = e then x :: requests e as xs else requests e as xs
  | _, _ => []

theorem requests_missing {e : E} (no : e ∉ es) (xs : List Point) :
    requests e es xs = [] := by
  induction es generalizing xs with
  | nil => cases xs <;> rfl
  | cons a es ih =>
    have neq : a ≠ e := by rintro rfl; exact no List.mem_cons_self
    cases xs with
    | nil => rfl
    | cons x xs =>
      rw [requests,ite_eq_right neq]
      exact ih (fun h => no (List.mem_cons_of_mem _ h)) _

theorem requests_ok (h : Gam.nOk (es.map U) xs) (e : E) :
    ∀ y ∈ requests e es xs, (U e).neg.ok Dim.id y := by
  induction es generalizing xs with
  | nil => cases xs <;> simp [requests]
  | cons a es ih =>
    cases xs with
    | nil => simp [requests]
    | cons x xs =>
      obtain ⟨hx,hr⟩ := Gam.nOk_cons.mp h
      intro y hy
      rw [requests] at hy
      split at hy
      next eq =>
        subst a
        rcases List.mem_cons.mp hy with rfl | mem
        · exact hx
        · exact ih hr _ mem
      next => exact ih hr _ hy

theorem requests_act (u : Dim) (e : E) (es : List E) (xs : List Point) :
    requests e es (Gam.nAct (es.map U) u xs) =
      (requests e es xs).map ((U e).neg.act Dim.id u) := by
  induction es generalizing xs with
  | nil => cases xs <;> rfl
  | cons a es ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      by_cases eq : a = e
      · subst a
        simp only [List.map_cons,Gam.nAct,requests,ite_true,ih]
      · simp only [List.map_cons,Gam.nAct,requests,ite_eq_right eq,ih]

theorem lookup {i : Nat} {T : Tree}
    (h : (Gam.view (es.map U) (es.map f) xs)[i]? = some T) :
    ∃ e y, es[i]? = some e ∧ y ∈ requests e es xs ∧ T = (U e).observe Dim.id (f e) y := by
  induction es generalizing i xs with
  | nil => simp at h
  | cons a es ih =>
    cases xs with
    | nil => simp at h
    | cons x xs =>
      cases i with
      | zero =>
        simp only [List.map_cons,Gam.view,List.getElem?_cons_zero,Option.some.injEq] at h
        exact ⟨a,x,rfl,by simp [requests],h.symm⟩
      | succ i =>
        obtain ⟨e,y,eq,mem,out⟩ := ih (i := i) (xs := xs) (by simpa using h)
        exact ⟨e,y,by simpa using eq,by rw [requests]; split <;> simp [mem],out⟩

end TLCA12.Offset.Faces
