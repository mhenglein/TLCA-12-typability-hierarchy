import TLCA12.PairSplitCount

/-! The same declarations, substitutions and wiring can accompany
opposite answers. On this loop every step is strict at every order. -/
namespace TLCA12.Offset.PairSplit
open FomegaCollapse Scheme PairShape Network

variable {K : List Kind} {r : Nat} {s t : KSub K K}
  {X V E : Type} {G : Diagram V E X} {p : V → Option Tm}
  {A : V → Con K .star} {B : E → Con K .star}
  {P Q : Con K .star} {S : V → Prop} {v : V} {e : E} {i j n : Nat}

private abbrev L := Return.loop ([] : List Unit) [()]
private abbrev K₀ := [Kind.star]
private def x : Con K₀ .star := .var .top
private def grow : KSub K₀ K₀
  | _, .top => .arr x x
  | _, .old y => nomatch y

theorem sameTypes (r : Nat) :
    ∃ (t : KSub [.star] [.star]) (A B : Unit → Con [.star] .star),
      Commute KSub.identity t ∧
      Common (Return.loop [] [()]) (fun _ => some delay) r KSub.identity t A B ∧
      Common (Return.loop [] [()]) (fun _ => some Network.identity) r KSub.identity t A B ∧
      ¬ AtOrder r (Return.loop [] [()]).d (fun _ => some delay) ∧
      AtOrder r (Return.loop [] [()]).d (fun _ => some Network.identity) ∧
      (∀ n, Drop r t (A ()) n) ∧
      ¬ ∃ k, Timed (Return.loop [] [()]) r t A k := by
  have hx : x.Fits r := Nat.zero_le _
  have c : Commute KSub.identity grow := by
    intro P
    simp only [Con.sub_id]
    exact .refl _
  let Y (_ : Unit) := Con.arr x x
  have h : Common L (fun _ => some delay) r KSub.identity grow Y (fun _ => x) := by
    refine ⟨?_,fun ⦃_⦄ _ h => h,?_,fun _ => ⟨hx,hx⟩,fun _ => hx,?_,?_⟩
    · intro j hj
      obtain rfl : j = .star := by simpa [K₀] using hj
      exact Nat.zero_le _
    · intro j z _
      cases z with
      | top => exact ⟨hx,hx⟩
      | old y => cases y
    · intro v m he
      cases he
      exact .lam (.var rfl hx) hx
    · exact fun _ => .var rfl ⟨hx,hx⟩
  have no : ¬ AtOrder r (Return.loop [] [()]).d (fun _ => some delay) := no_delay [] [()] r
  refine ⟨grow,Y,fun _ => x,c,h,⟨h.bounded,h.first,h.second,h.out,h.input,?_,h.edge⟩,
    no,⟨[],fun _ => Fan.name [],?_⟩,?_,?_⟩
  · intro v m he
    cases he
    exact .lam (.var rfl hx) hx
  · intro v
    refine ⟨Fan.good _ _,?_⟩
    intro m he
    cases he
    exact .gen (.lam (.var rfl (Nat.zero_le _)) (Nat.zero_le _)) (Nat.zero_le _)
  · intro n
    obtain ⟨_,u,_,d⟩ := every h c no n
    exact d
  · rintro ⟨k,ok⟩
    exact no ⟨[],_,PairSplit.ordinary h c ok⟩

end TLCA12.Offset.PairSplit
