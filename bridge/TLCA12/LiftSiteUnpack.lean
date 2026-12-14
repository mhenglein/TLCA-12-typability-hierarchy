import TLCA12.LiftSiteSink

/-! Recover the actual intermediate type. Its variable use at the
previous declaration transports along every old comparison, including
those in feedback loops. -/
namespace TLCA12.Offset.LiftSite.Sink
open FomegaCollapse Scheme

variable {V E X : Type} {K : List Kind} {i : Nat} {D : Alphabet X}
  {G : Diagram V E X} {u : V} {p : Option V → Option Tm} [DecidableEq V]

private theorem intermediate {S : Action D i K} {A : V → Con K .star} {B : E → Con K .star}
    (f : Realizes G (contract G u p) S A B) (ord : Ordinary i 1 (consumer p)) :
    ∃ P Q, P.Fits i ∧ Ranked i [P] (consumer p) Q ∧ Ranked i [P] (.var 0) (A u) ∧
      ∀ t, p (some u) = some t → Ranked i ((G.slots u).map B) t P := by
  cases hp : p (some u) with
  | none =>
    obtain ⟨Q,h⟩ := inputs ord
    exact ⟨bot K,_,botFits,h.ren (fromEmpty K),Adapter.supply (f.out u) S [],
      fun _ h => by contradiction⟩
  | some m =>
    have sol : Ranked i ((G.slots u).map B)
        (attach ((G.slots u).map B).length m (consumer p)) (A u) :=
      f.term _ _ (by simp [contract,hp])
    obtain ⟨P,Q,t,b,use⟩ := attach_iff.mp sol
    exact ⟨P,Q,t.fits,b,use,fun _ h => by cases h; exact t⟩

theorem unpack (h : At D i G (contract G u p)) (ord : Ordinary i 1 (consumer p)) :
    At D i (extend G u) p := by
  obtain ⟨K,S,A,B,f⟩ := h
  obtain ⟨P,Q,fit,b,use,t⟩ := intermediate f ord
  let out (v : V) := if v = u then P else A v
  have ok (v) : (out v).Fits i := by
    unfold out
    split
    · exact fit
    · exact f.out _
  have link (v) : Ranked i [out v] (.var 0) (A v) := by
    by_cases eq : v = u
    · subst v
      simpa [out] using use
    · exact .var (by simp [out,eq]) (f.out v)
  refine ⟨K,S,fun v => v.elim Q out,fun e => e.elim P B,?_,?_,?_,?_⟩
  · rintro (_|v)
    · exact b.fits
    · exact ok v
  · rintro (_|e)
    · exact fit
    · exact f.input e
  · rintro (_|v) m hm
    · simpa [extend,consumer,hm] using b
    · have g : Ranked i ((G.slots v).map B) m (out v) := by
        by_cases eq : v = u
        · subst v
          simpa [out] using t m hm
        · simpa [out,eq] using f.term v m (by simp [contract,eq,hm])
      simpa [extend,Function.comp_def] using g
  · rintro (_|e)
    · exact .var (by simp [extend,Action.run,out]) fit
    · exact changeInput (act (link (G.src e)) S (G.give e)) (f.edge e)

theorem at_iff :
    At D i (extend G u) p ↔ At D i G (contract G u p) ∧ Ordinary i 1 (consumer p) :=
  ⟨pack,fun h => unpack h.1 h.2⟩

omit [DecidableEq V] in
theorem criterion {r : Nat} (hr : 1 ≤ r) :
    Lowers (fun i => At D i (extend G u)) r ↔ Lowers (fun i => At D i G) r := by
  classical
  constructor
  · rintro down q ⟨i,h⟩
    exact forget (down _ ⟨i,external h⟩)
  · rintro down q ⟨i,h⟩
    obtain ⟨sol,K,Γ,T,len,t⟩ := pack h
    exact unpack (down _ ⟨i,sol⟩) (descend ⟨K,Γ,T,len,t.omega⟩ hr)

end TLCA12.Offset.LiftSite.Sink
