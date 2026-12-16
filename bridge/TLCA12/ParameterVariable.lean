import TLCA12.ParameterDecision

/-! A bare name on the left may use universal elimination. A bare name
on the right cannot conceal a recursive occurrence in the left arrow. -/
namespace TLCA12.Offset.Pattern.Parameter
open FomegaCollapse Spine Scheme SpanTest
variable {K : List Kind} {s t : KSub K K}

variable {X : Type} {a b : Form X} {r : Nat}

theorem prefix_height {A B : Ty K} (h : Ranked.VacPrefix A B) :
    height A ≤ height B := by
  induction h with
  | base => exact Nat.le_refl _
  | add h ih =>
    rw [ren_height] at ih
    exact Nat.le_succ_of_le ih

variable [DecidableEq X]

theorem smaller (f : X → Ty K) (x : X) (T : Ty K) (a : Form X)
    (h : height (nf (a.read f)) < height (nf (f x))) :
    a.read (fun y => if y = x then T else f y) = a.read f := by
  induction a with
  | hole y =>
    have e : y ≠ x := by
      rintro rfl
      exact Nat.lt_irrefl _ h
    exact ite_eq_right e
  | arr a b u v =>
    rw [Form.read,nf_arr,height] at h
    rw [Form.read,Form.read,u (by omega),v (by omega)]

theorem usage_empty {c : Form X} (v : Usage (.arr a b) c r []) :
    Equations [(.arr a b,c)] r [] := by
  obtain ⟨f,s,t,d,u,fs,ft,g,h⟩ := v
  cases c with
  | arr y z =>
    refine ⟨f,s,t,d,u,fs,ft,g,?_⟩
    intro l m e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp e)
    exact .arr (arrows h).1 (arrows h).2
  | hole x =>
    rw [vacant s,vacant t,Con.sub_id,Con.sub_id,Form.read,Form.read] at h
    have q := prefix_height (Ranked.var_core h (P := .arr (a.read f) (b.read f)) rfl
      (A := .arr (nf (a.read f)) (nf (b.read f))) (by trivial)
      (by rw [nf_arr]; exact .base _))
    rw [height] at q
    let A := Con.arr (a.read f) (b.read f)
    refine ⟨fun y => if y = x then A else f y,s,t,d,?_,fs,ft,g,?_⟩
    · intro y
      dsimp only
      split
      · exact ⟨Form.read.ok u a,Form.read.ok u b⟩
      · exact u _
    · intro l m e
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp e)
      rw [Pairs.Holds,vacant s,vacant t,Con.sub_id,Con.sub_id,Form.read,Form.read,
        ite_eq_left rfl,smaller f x A a (by omega),smaller f x A b (by omega)]
      exact .refl _

omit [DecidableEq X] in
theorem bare (x : X) (b : Form X) (r : Nat) :
    Usage (.hole x) b r [] := by
  refine ⟨fun _ => bot [],KSub.identity,KSub.identity,
    by simp [Bounded],fun _ => botFits,fun ⦃_⦄ _ h => h,
    fun ⦃_⦄ _ h => h,id_commutes,?_⟩
  rw [Con.sub_id,Con.sub_id]
  exact .inst _ (.var rfl botFits) (Form.read.ok (fun _ => botFits) b)

end TLCA12.Offset.Pattern.Parameter
