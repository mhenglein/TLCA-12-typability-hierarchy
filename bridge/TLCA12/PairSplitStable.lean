import TLCA12.PairSplitClock

/-! The declaration may stabilize after a different number of steps
at every designated vertex. None of the other types has to stabilize. -/
namespace TLCA12.Offset.PairSplit
open FomegaCollapse Scheme PairShape Network

variable {K : List Kind} {r : Nat} {s t : KSub K K}
  {X V E : Type} {G : Diagram V E X} {p : V → Option Tm}
  {A : V → Con K .star} {B : E → Con K .star}
  {P Q : Con K .star} {S : V → Prop} {v : V} {e : E} {i j n : Nat}

def Marked (G : Diagram V E X) (p : V → Option Tm) (r : Nat) (S : V → Prop) :=
  ∃ (K : List Kind) (s t : KSub K K), ∃ A B,
    Common G p r s t A B ∧ Commute s t ∧ ∀ v, S v → Stable r t (A v)

theorem lower (ok : After G S) (g : Common G p r s t A B) (c : Commute s t)
    (st : ∀ v, S v → Stable r t (A v)) :
    ∃ k : V → Nat, ∀ v, Node r G.d p (fun u => decl t (A u) (k u + 1)) v := by
  have pick (v) : ∃ b, S v → ∀ i j, b ≤ j → Supplies r (decl t (A v) i) (decl t (A v) j) := by
    by_cases m : S v
    · obtain ⟨b,h⟩ := settle g.bounded g.second (g.out v) (st v m)
      exact ⟨b,fun _ => h⟩
    · exact ⟨0,fun h => False.elim (m h)⟩
  obtain ⟨b,sel⟩ := Classical.axiomOfChoice pick
  obtain ⟨k,enough⟩ := times ok b
  refine ⟨k,PairSplit.ordinary g c ?_⟩
  intro v e he
  rcases enough v (G.src e) (List.mem_map.mpr ⟨e,he,rfl⟩) with ⟨m,h⟩|⟨_,lt⟩
  · exact sel _ m _ _ h
  · exact chain g.bounded g.second (g.out _) lt

theorem ordinary_iff (ok : After G S) : Marked G p r S ↔ AtOrder r G.d p := by
  constructor
  · rintro ⟨K,s,t,A,B,g,c,h⟩
    obtain ⟨_,proof⟩ := lower ok g c h
    exact ⟨[],_,proof⟩
  · intro h
    obtain ⟨K,A,n⟩ := h
    obtain ⟨W,δ,_,b,f,_⟩ := restrict r K
    let F (v) := (A v).sub δ
    have fit (v) : (F v).Fits r := (n v).1.sub f
    refine ⟨W,KSub.identity,KSub.identity,F,fun e => F (G.src e),
      ⟨b,fun ⦃_⦄ _ hx => hx,fun ⦃_⦄ _ hx => hx,fit,fun _ => fit _,?_,?_⟩,?_,?_⟩
    · intro v x hx
      simpa only [Diagram.d,F,List.map_map,Function.comp_def] using ((n v).2 _ hx).sub _ f
    · intro e
      rw [Con.sub_id]
      exact .var rfl (fit _)
    · intro P
      exact .refl _
    · intro v _
      have fixed (i : Nat) : steps KSub.identity i (F v) = F v := by
        induction i with
        | zero => rfl
        | succ i ih => rw [steps,Con.sub_id,ih]
      refine ⟨0,fun j _ => ?_⟩
      rw [decl,decl,fixed,fixed]
      exact .var rfl (close_fits b (fit _))

end TLCA12.Offset.PairSplit
