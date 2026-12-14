import TLCA12.SpanTestRigid
import TLCA12.SpanTestSpell
import TLCA12.SpanTestPeriod

/-! One use of a variable with two shared holes. -/
namespace TLCA12.Offset.Pattern
open FomegaCollapse Scheme SpanTest

def Turn (r : Nat) :=
  ∃ (K : List Kind) (s t : KSub K K) (A B : Con K .star),
    Bounded r K ∧ KSub.Fits r s ∧ KSub.Fits r t ∧ Commute s t ∧
    A.Fits r ∧ B.Fits r ∧
    Ranked r [.arr (A.sub s) (.arr (B.sub s) (B.sub s))] (.var 0)
      (.arr (.arr (B.sub t) (A.sub t)) (B.sub t))

namespace Turn

abbrev unary := Kind.arr .star .star
abbrev Env := [unary,Kind.star]
def X : Con Env .star := .var (.old .top)
def F : Con Env unary := .var .top

def s : KSub Env Env
  | _, .top =>
      let Z : Con (.star :: Env) .star := .var .top
      let U := Con.arr Z Z
      .lam (.arr U (.ap (.var (.old .top)) U))
  | _, .old z => .var (.old z)

def t : KSub Env Env
  | _, .top => F
  | _, .old .top => .arr X X
  | _, .old (.old z) => nomatch z

theorem independent : Commute s t := by
  intro A
  rw [Con.sub_sub,Con.sub_sub]
  apply Con.sub_congr
  intro j z
  cases z with
  | top => exact .refl _
  | old z =>
    cases z with
    | top => exact .refl _
    | old z => cases z

theorem one : Turn 1 := by
  refine ⟨Env,s,t,.ap F X,X,?_,?_,?_,independent,?_,?_,?_⟩
  · simp [Bounded,Env,unary,Kind.order]
  · intro j z l
    cases z with
    | top => simp [s,Con.Fits,Kind.order]
    | old z => exact l
  · intro j z l
    cases z with
    | top => exact l
    | old z =>
      cases z with
      | top => exact ⟨l,l⟩
      | old z => cases z
  · simp [Con.Fits,F,X,Kind.order,unary]
  · exact Nat.zero_le _
  · refine Ranked.conv (.var rfl ?_) (Con.Conv.arr ?_ (.refl _)) ?_
    · simp [Con.sub,s,X,F,Con.Fits,Kind.order,unary]
    · exact .beta _ _
    · simp [Con.sub,t,X,F,Con.Fits,Kind.order,unary]

open Tree

theorem impossible {D : Type} (w : Pair D) (A B : Tree D)
    (e : Tree.act w.s A = .arr (Tree.act w.t B) (Tree.act w.t A))
    (g : Tree.act w.t B = .arr (Tree.act w.s B) (Tree.act w.s B)) : False := by
  have right : Loc w A 1 [true] A := by
    apply Loc.make (i := 1) (j := 0) (by decide) (by decide) (by decide) (by decide)
    change SpanTest.Tree.At (Tree.act w.s A) _ (Tree.act w.t A)
    rw [e]
    exact .right .root
  have down : Loc w A 1 [false] B := by
    apply Loc.make (i := 1) (j := 0) (by decide) (by decide) (by decide) (by decide)
    change SpanTest.Tree.At (Tree.act w.s A) _ (Tree.act w.t B)
    rw [e]
    exact .left .root
  have back : Loc w B (-1) [true] B := by
    apply Loc.make (i := 0) (j := 1) (by decide) (by decide) (by decide) (by decide)
    change SpanTest.Tree.At (Tree.act w.t B) _ (Tree.act w.s B)
    rw [g]
    exact .right .root
  exact (by decide : ¬ (0 : Int) < -1)
    (right.noOpposite (by decide) (by decide) down back (by decide))

theorem zero : ¬ Turn 0 := by
  rintro ⟨K,u,v,T,U,d,fu,fv,c,a,b,h⟩
  obtain ⟨w,f,g⟩ := asTrees d fu fv c
  obtain ⟨A,ca,ea⟩ := onto a
  obtain ⟨B,cb,eb⟩ := onto b
  obtain ⟨l,r⟩ := arrows h
  have as' := (closed_act f.1 _ _).mpr ca
  have at' := (closed_act g.1 _ _).mpr ca
  have bs := (closed_act f.1 _ _).mpr cb
  have bt := (closed_act g.1 _ _).mpr cb
  apply impossible w A B
  · refine faithful as' ⟨bt,at'⟩ ?_
    change _ = Con.arr (write (put K) (Tree.act w.t B)) (write (put K) (Tree.act w.t A))
    rw [f.apply,g.apply,g.apply,ea,eb]
    exact Spine.normal_unique l (Spine.safe_of_fits (a.sub fu))
      (Spine.safe_of_fits ⟨b.sub fv,a.sub fv⟩)
  · refine faithful bt ⟨bs,bs⟩ ?_
    change _ = Con.arr (write (put K) (Tree.act w.s B)) (write (put K) (Tree.act w.s B))
    rw [g.apply,f.apply,eb]
    exact Spine.normal_unique r.symm (Spine.safe_of_fits (b.sub fv))
      (Spine.safe_of_fits ⟨b.sub fu,b.sub fu⟩)

end Turn
end TLCA12.Offset.Pattern
