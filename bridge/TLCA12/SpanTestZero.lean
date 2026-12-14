import TLCA12.SpanTestImplement

/-! At order zero every commuting solution has a receiving-only solution, on arbitrary wiring. -/
namespace TLCA12.Offset.SpanTest
open FomegaCollapse Scheme Tree

variable {X Y : Type} {K W P Q : List Kind} {i : Kind} {n : Nat}

open Network PairShape

variable {s t : KSub K K}

theorem substitute (m : X → Ty W) (d : Bounded 0 K)
    {g : Var K → Tree X} (a : ∀ x, Closed 0 (g x)) {b : Action (Var K)}
    (u : Spells s b) (x : Var K) :
    (s x).sub (assign d (fun y => write m (g y))) = write m (Tree.act g (b x)) := by
  rw [← u.2 x,write.sub,write.actTree m a]
  rfl

theorem zeroFactors (d : Bounded 0 K) (us : KSub.Fits 0 s) (ut : KSub.Fits 0 t)
    (c : Commute s t) : Factors 0 s t := by
  obtain ⟨w,a,b⟩ := asTrees d us ut c
  obtain ⟨v⟩ := Tree.factor w
  let xs := support v
  let m := names xs
  let f := assign d (fun x => write m (v.f x))
  let h := assign d (fun x => write m (v.h x))
  refine ⟨older xs,kinds xs,onOlder xs v.ρ,f,h,onNewer xs v.θ,older.ok _,kinds.bound _,
    onOlder.ok _ _,assign.ok d (fun _ => write.fits (names.ok _) _),
    assign.ok d (fun _ => write.fits (names.ok _) _),onNewer.ok _ _,onNewer.fixes _ _,?_,?_⟩
  · intro j x
    obtain rfl := varStar d x
    have e : (s x).sub h = (f x).sub (onNewer xs v.θ) :=
      (substitute m d v.okH a x).trans (boundEq v x).symm
    rw [e]
    exact .refl _
  · intro j x
    obtain rfl := varStar d x
    have e : (t x).sub h = (f x).sub (extend (onOlder xs v.ρ) (kinds xs)) :=
      (substitute m d v.okH b x).trans (freeEq v x).symm
    rw [e]
    exact .refl _

theorem zero {V E : Type} {G : Diagram V E X} {p : V → Option Tm} :
    Two G p 0 ↔ One G p 0 := by
  constructor
  · rintro ⟨K,s,t,A,B,g,c⟩
    exact eliminateSupplier g (zeroFactors g.bounded g.first g.second c)
  · rintro ⟨K,t,A,B,g⟩
    refine ⟨K,KSub.identity,t,A,B,g,fun T => ?_⟩
    simp only [Con.sub_id]
    exact .refl _

end TLCA12.Offset.SpanTest
