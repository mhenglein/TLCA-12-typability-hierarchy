import TLCA12.SpanTestRead

/-! Reinterpret each local typing and each variable comparison at
the same order. A link may choose its own instance of the supplier. -/
namespace TLCA12.Offset.SpanTest
open FomegaCollapse Scheme Network PairShape

variable {P Q K W : List Kind} {r : Nat} {i : Kind}
  {X V E : Type} {G : Diagram V E X} {p : V → Option Tm} {s t : KSub K K}
  {A : V → Con K .star} {B : E → Con K .star}

theorem term {Γ : OCtx (Q ++ P)} {m : Tm} {T : Con (Q ++ P) .star}
    (ok : Bounded r Q) (a : Ranked r Γ m T) :
    Ranked r (Γ.map (bind P Q)) m (bind P Q T) := by
  apply introAll ok
  rw [← Tm.sub_id m]
  apply a.cut
  intro j Y e h
  exact atSelf ok h (by simp [e])

theorem link {U T : Con (Q ++ P) .star} {u : KSub (Q ++ P) (Q ++ P)}
    {d : KSub P P} (ok : Bounded r Q) (h : U.Fits r)
    (fu : KSub.Fits r u) (keep : Fixes P Q u)
    (a : Ranked r [U.sub u] (.var 0) (T.sub (extend d Q))) :
    Ranked r [bind P Q U] (.var 0) ((bind P Q T).sub d) := by
  rw [subst]
  apply introAll ok
  exact changeInput (atPosition (j := 0) (Γ := [bind P Q U]) ok h rfl fu keep) a

def Instance (P Q : List Kind) (r : Nat) (d : KSub P P)
    (U T : Con (Q ++ P) .star) :=
  ∃ u, KSub.Fits r u ∧ Fixes P Q u ∧
    Ranked r [U.sub u] (.var 0) (T.sub (extend d Q))

theorem one {d : KSub P P} {f : KSub K (Q ++ P)}
    (g : Common G p r s t A B) (op : Bounded r P) (oq : Bounded r Q)
    (fd : KSub.Fits r d) (ff : KSub.Fits r f)
    (edge : ∀ e, Instance P Q r d ((A (G.src e)).sub f) ((B e).sub f)) :
    One G p r := by
  let a v := bind P Q ((A v).sub f)
  let b e := bind P Q ((B e).sub f)
  refine ⟨P,d,a,b,op,fun ⦃_⦄ _ h => h,fd,fun v => fit oq ((g.out v).sub ff),
    fun e => fit oq ((g.input e).sub ff),?_,?_⟩
  · intro v m he
    simpa only [b,List.map_map,Function.comp_def] using
      term oq ((g.term v m he).sub _ ff)
  · intro e
    obtain ⟨u,fu,fix,use⟩ := edge e
    rw [Con.sub_id]
    exact link oq ((g.out _).sub ff) fu fix use

end TLCA12.Offset.SpanTest
