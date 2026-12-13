import TLCA12.PaletteInvert
import TLCA12.PaletteProgram

/-! Invert the scheduled calls, preserving the association of each
projection with its actual earlier declaration. -/
namespace TLCA12.Offset.Palette
open FomegaCollapse Scheme Network Fold Adapter

variable {C : Type} {b k n : Nat} {past todo : List (Site C b)}
  {w : Wiring C b k n} {ts : Fin b → Fin n → Tm}
  {F : Fin b → Con [] .star} {Z R : Con [] .star}

structure Template (k : Nat) (ts : Fin n → Tm) (F : Con [] .star) where
  W : List Kind
  P : Con W .star
  Q : Con W .star
  fit : P.Fits 1
  joint : JointRange 1 P Q F
  typed : Ranked 1 [P] (body k ts) Q

abbrev Templates (k : Nat) (ts : Fin b → Fin n → Tm) (F : Fin b → Con [] .star) :=
  ∀ g, Template k (ts g) (F g)

def Result (w : Wiring C b k n) (L : Templates k ts F)
    (T : Site C b → Con [] .star) (z : Site C b) :=
  ∃ (a : Instance (L z.1).W) (U : Fin k → Con [] .star),
    Ranked 1 [a.ty (L z.1).Q] (.var 0) (T z) ∧
    Ranked 1 (List.ofFn U) (pack k) (a.ty (L z.1).P) ∧
    ∀ i y j, w z i = some (y,j) → Ranked 1 [T y] (project j.val (.var 0)) (U i)

variable [DecidableEq C]

private theorem runBack (L : Templates k ts F) {T : Site C b → Con [] .star}
    (plan : Plan (deps w) past todo)
    (h : Ranked 1 (context past T F Z) (calls w past todo) R) :
    ∃ U, (∀ z ∈ past, U z = T z) ∧ ∀ z ∈ todo, Result w L U z := by
  induction todo generalizing past T with
  | nil => exact ⟨T,fun _ _ => rfl,by simp⟩
  | cons z zs ih =>
    obtain ⟨B,first,rest⟩ := Fold.split h
    let T' := fun y => if y = z then B else T y
    have fresh := plan.1
    have old (y) (hy : y ∈ past) : T' y = T y :=
      ite_eq_right (by rintro rfl; exact fresh hy)
    have ctx : context (z::past) T' F Z = B :: context past T F Z := by
      have same : past.map T' = past.map T := List.map_congr_left old
      simp only [context,List.map_cons,same,List.cons_append]
      simp [T']
    obtain ⟨U,eq,done⟩ := ih (T := T') plan.2.2 (by rw [ctx]; exact rest)
    have earlier (y) (hy : y ∈ past) : U y = T y :=
      (eq y (List.mem_cons_of_mem _ hy)).trans (old y hy)
    refine ⟨U,earlier,List.forall_mem_cons.mpr ⟨?_,done⟩⟩
    have now : U z = B := (eq z List.mem_cons_self).trans (ite_eq_left rfl)
    obtain ⟨a,argt,out⟩ := recoverCall first (atFn z.1) (L z.1).joint
      (L z.1).fit (L z.1).typed.fits
    obtain ⟨_,parts,packt⟩ := tuple_split argt
    obtain ⟨V,rfl,fields⟩ := unpack parts
    refine ⟨a,V,by rw [now]; exact out,by simpa only [List.length_ofFn] using packt,?_⟩
    intro i y j e
    have hy := plan.2.1 y (dependency.mpr ⟨i,j,e⟩)
    rw [earlier y hy]
    have ty := fields i
    rw [arg,e] at ty
    exact oneProjection (atPast hy) ty

theorem decodeCalls (plan : Plan (deps w) [] todo) (all : ∀ z, z ∈ todo)
    (h : Ordinary 1 1 (program w ts todo)) :
    ∃ (F : Fin b → Con [] .star) (L : Templates k ts F) (T : Site C b → Con [] .star),
      ∀ z, Result w L T z := by
  obtain ⟨_,g⟩ := inputs h
  obtain ⟨_,funcs,rest⟩ := lets_iff.mp g
  obtain ⟨F,rfl,f⟩ := unpack funcs
  have get (a : Fin b) : Nonempty (Template k (ts a) (F a)) := by
    have hf := source_iff.mp (f a)
    obtain ⟨W,_,P,Q,fit,joint,typed⟩ := JointRange.templates hf.body
    exact ⟨⟨W,P,Q,fit,joint,typed⟩⟩
  let L := fun a => Classical.choice (get a)
  obtain ⟨T,_,hT⟩ := runBack L (T := fun _ => bot []) (Z := bot []) plan rest
  exact ⟨F,L,T,fun z => hT z (all z)⟩

end TLCA12.Offset.Palette
