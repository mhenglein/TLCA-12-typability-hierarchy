import TLCA12.PatternPairs
import TLCA12.SpanTestRigid

/-! A single use of a variable. The two visible arrow patterns share
their parameters. No equation on the hidden types is assumed. -/
namespace TLCA12.Offset.Pattern
open FomegaCollapse Scheme SpanTest
variable {V X : Type} {K W : List Kind} {i : Kind} {xs : List V}
namespace Pairs
variable {ps : Pairs X} {r : Nat} {a b : Form X}

def Test (a b : Form X) (r : Nat) :=
  ∃ (K : List Kind) (f : X → Ty K) (s t : KSub K K),
    Bounded r K ∧ (∀ x, (f x).Fits r) ∧ KSub.Fits r s ∧ KSub.Fits r t ∧
    Commute s t ∧
    Ranked r [(a.read f).sub s] (.var 0) ((b.read f).sub t)

theorem literal (h : Solvable [(a,b)] r) : Test a b r := by
  obtain ⟨K,f,s,t,d,u,fs,ft,c,h⟩ := h
  exact ⟨K,f,s,t,d,u,fs,ft,c,(Ranked.var rfl ((Form.read.ok u a).sub fs)).conv
    (h _ _ List.mem_cons_self) ((Form.read.ok u b).sub ft)⟩

theorem exposed {c d : Form X} :
    Test (.arr a b) (.arr c d) r ↔ Solvable [(.arr a b,.arr c d)] r := by
  refine ⟨?_,literal⟩
  rintro ⟨K,f,s,t,h,u,fs,ft,g,v⟩
  refine ⟨K,f,s,t,h,u,fs,ft,g,?_⟩
  intro l m e
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp e)
  exact .arr (arrows v).1 (arrows v).2

theorem flip (h : Solvable [(a,b)] r) : Solvable [(b,a)] r := by
  obtain ⟨K,f,s,t,d,u,fs,ft,c,h⟩ := h
  refine ⟨K,f,t,s,d,u,ft,fs,fun x => (c x).symm,?_⟩
  intro l m e
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp e)
  exact (h _ _ List.mem_cons_self).symm

theorem hole (x : X) (a : Form X) (r : Nat) : Solvable [(a,.hole x)] r := by
  let f : X → Ty [.star] := fun _ => .var .top
  let s : KSub [.star] [.star] := fun ⦃_⦄ v =>
    match v with
    | .top => a.read f
    | .old z => nomatch z
  have u : ∀ v, (f v).Fits r := fun _ => Nat.zero_le _
  refine ⟨_,f,KSub.identity,s,?_,u,fun ⦃_⦄ _ h => h,?_,?_,?_⟩
  · intro j h
    obtain rfl := List.mem_singleton.mp h
    exact Nat.zero_le _
  · intro j v _
    cases v with
    | top => exact Form.read.ok u _
    | old z => cases z
  · intro Z
    rw [Con.sub_id,Con.sub_id]
    exact .refl _
  · intro l m e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp e)
    rw [Con.sub_id]
    exact .refl _

theorem test : Test a b r ↔ Solvable [(a,b)] r := by
  cases a with
  | hole x => exact ⟨fun _ => flip (hole x b r),literal⟩
  | arr a e =>
    cases b with
    | hole x => exact ⟨fun _ => hole x _ r,literal⟩
    | arr c d => exact exposed

end Pairs
end TLCA12.Offset.Pattern
