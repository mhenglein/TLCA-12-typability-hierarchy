import TLCA12.ParameterSharp

/-! Closed solutions. Echoing the right side of every equation
forces agreement under a single action. Only arrow skeleton matters
after ordinary unification, even at unbounded internal order. -/
namespace TLCA12.Offset.Pattern.Parameter
open FomegaCollapse Spine Scheme SpanTest
variable {K : List Kind} {s t : KSub K K}

variable {X : Type} {ps : Pairs X} {r : Nat}

def echo (ps : Pairs X) : Pairs X :=
  ps ++ ps.map (fun p => (p.2,p.2))

def skeleton : {V : List Kind} → {i : Kind} → Con V i → Ty []
  | _, _, .arr A B => .arr (skeleton A) (skeleton B)
  | _, _, _ => bot []

theorem skeleton_ok {i : Kind} (A : Con K i) : (skeleton A).Fits 0 := by
  induction A with
  | arr _ _ u v => exact ⟨u,v⟩
  | _ => exact botFits

theorem read_skeleton (f : X → Ty []) (a : Form X) :
    a.read (fun x => skeleton (nf (f x))) = skeleton (nf (a.read f)) := by
  induction a with
  | hole => rfl
  | arr a b u v => rw [Form.read,Form.read,nf_arr,skeleton,u,v]

theorem vacant (s : KSub [] []) : s = KSub.identity := by
  funext i x
  exact nomatch x

theorem id_commutes : Commute (KSub.identity (V := K)) KSub.identity :=
  fun _ => .refl _

theorem Equations.echoed (w : Equations ps r []) : (echo ps).Solvable 0 := by
  obtain ⟨f,s,t,_,_,_,_,_,h⟩ := w
  rw [vacant s,vacant t] at h
  refine ⟨[],fun x => skeleton (nf (f x)),KSub.identity,KSub.identity,
    by simp [Bounded],fun x => skeleton_ok _,fun ⦃_⦄ _ q => q,
    fun ⦃_⦄ _ q => q,id_commutes,?_⟩
  intro a b e
  rw [Con.sub_id,Con.sub_id,read_skeleton,read_skeleton]
  rcases List.mem_append.mp e with z|z
  · have p := h a b z
    rw [Pairs.Holds,Con.sub_id,Con.sub_id] at p
    rw [nf_eq p]
    exact .refl _
  · obtain ⟨⟨_,y⟩,_,q⟩ := List.mem_map.mp z
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj q
    exact .refl _

theorem close_echo (w : (echo ps).Solvable r) : Equations ps r [] := by
  obtain ⟨V,f,s,t,_,u,fs,_,_,h⟩ := w
  let close : KSub V [] := fun ⦃i⦄ _ => Con.dummy [] i
  have ok : KSub.Fits r close := fun ⦃_⦄ _ q => Con.dummy_fits [] q
  refine ⟨fun x => ((f x).sub s).sub close,KSub.identity,KSub.identity,
    by simp [Bounded],fun x => ((u x).sub fs).sub ok,fun ⦃_⦄ _ q => q,
    fun ⦃_⦄ _ q => q,id_commutes,?_⟩
  intro a b e
  have l := h a b (List.mem_append_left _ e)
  have q := h b b (List.mem_append_right _
    (List.mem_map.mpr ⟨(a,b),e,rfl⟩))
  rw [Pairs.Holds,Con.sub_id,Con.sub_id,read_sub,read_sub,read_sub,read_sub]
  exact (Con.Conv.trans l (Con.Conv.symm q)).sub close

theorem empty_iff (ps : Pairs X) (r : Nat) :
    Equations ps r [] ↔ (echo ps).Solvable 0 :=
  ⟨Equations.echoed,fun h => (close_echo h).raise (Nat.zero_le _)⟩

end TLCA12.Offset.Pattern.Parameter
