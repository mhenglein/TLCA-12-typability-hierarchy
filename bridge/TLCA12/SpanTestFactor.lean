import TLCA12.SpanTestLocal

/-! Factor the two ends after one further substitution. The
auxiliary substitution and instantiation may vary with the port. -/
namespace TLCA12.Offset.SpanTest
open FomegaCollapse Scheme Network PairShape

variable {P Q K W : List Kind} {r : Nat} {i : Kind}
  {X V E : Type} {G : Diagram V E X} {p : V → Option Tm} {s t : KSub K K}
  {A : V → Con K .star} {B : E → Con K .star}

variable {d : KSub P P} {f : KSub K (Q ++ P)}

def Through (r : Nat) (P Q : List Kind) (s t : KSub K K) (f : KSub K (Q ++ P))
    (d : KSub P P) (U T : Con K .star) :=
  ∃ (h : KSub K (Q ++ P)) (u : KSub (Q ++ P) (Q ++ P)),
    KSub.Fits r h ∧ KSub.Fits r u ∧ Fixes P Q u ∧
    ((U.sub s).sub h).Conv ((U.sub f).sub u) ∧
    ((T.sub t).sub h).Conv ((T.sub f).sub (extend d Q))

theorem Through.apply {U T : Con K .star} (a : Through r P Q s t f d U T)
    (h : Ranked r [U.sub s] (.var 0) (T.sub t))
    (hs : KSub.Fits r s) (fd : KSub.Fits r d) (ff : KSub.Fits r f) (fs : U.Fits r) (ft : T.Fits r) :
    Instance P Q r d (U.sub f) (T.sub f) := by
  obtain ⟨b,u,fb,fu,keep,l,z⟩ := a
  have acted := h.sub b fb
  rw [List.map_cons,List.map_nil] at acted
  refine ⟨u,fu,keep,?_⟩
  apply changeInput _ (acted.conv z ((ft.sub ff).sub (extendFits fd Q)))
  exact .conv (.var rfl ((fs.sub ff).sub fu)) l.symm ((fs.sub hs).sub fb)

theorem perPort (g : Common G p r s t A B) (op : Bounded r P) (oq : Bounded r Q)
    (fd : KSub.Fits r d) (ff : KSub.Fits r f)
    (a : ∀ e, Through r P Q s t f d (A (G.src e)) (B e)) : One G p r :=
  one g op oq fd ff (fun e => (a e).apply (g.edge e) g.first fd ff (g.out _) (g.input _))

def Factors (r : Nat) (s t : KSub K K) :=
  ∃ (P Q : List Kind) (d : KSub P P) (f h : KSub K (Q ++ P))
      (u : KSub (Q ++ P) (Q ++ P)),
    Bounded r P ∧ Bounded r Q ∧ KSub.Fits r d ∧ KSub.Fits r f ∧ KSub.Fits r h ∧
    KSub.Fits r u ∧ Fixes P Q u ∧
    (∀ ⦃j⦄ (x : KVar K j), ((s x).sub h).Conv ((f x).sub u)) ∧
    (∀ ⦃j⦄ (x : KVar K j), ((t x).sub h).Conv ((f x).sub (extend d Q)))

theorem eliminateSupplier (g : Common G p r s t A B) (a : Factors r s t) : One G p r := by
  obtain ⟨P,Q,d,f,h,u,op,oq,fd,ff,fh,fu,keep,l,z⟩ := a
  apply perPort g op oq fd ff
  intro e
  refine ⟨h,u,fh,fu,keep,?_,?_⟩
  · rw [Con.sub_sub,Con.sub_sub]
    exact Con.sub_congr _ l
  · rw [Con.sub_sub,Con.sub_sub]
    exact Con.sub_congr _ z

end TLCA12.Offset.SpanTest
