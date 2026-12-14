import TLCA12.PatternUniform

/-! A common right or left factor can be realized by a single
substitution without any constructor functions. -/
namespace TLCA12.Offset.Pattern
open FomegaCollapse Scheme SpanTest
variable {V X : Type} {K W : List Kind} {i : Kind} {xs : List V}
namespace Pairs
variable {ps : Pairs X} {r : Nat} {a b : Form X}
namespace Unary
variable {x : X} {U W' : Ty K}

abbrev Ctx := [Kind.star]
def Z : Ty Ctx := .var .top
def points (_ : X) := Z

def expand (q : Form X) : KSub Ctx Ctx
  | _,.top => atType Z q
  | _,.old z => nomatch z

theorem readPlug (q a : Form X) :
    (a.read points).sub (expand q) = atType Z (plug q a) := by
  rw [← comp]
  induction a with
  | hole _ => rfl
  | arr a b i j =>
    rw [Form.read,Con.sub,i,j]
    rfl

theorem enough (p : Factor x ps) (r : Nat) : Solvable ps r := by
  obtain ⟨q,_,h⟩ := p
  have d : Bounded r Ctx := by
    intro i e
    obtain rfl := List.mem_singleton.mp e
    exact Nat.zero_le r
  have ff : ∀ v : X, (points v).Fits r := fun _ => Nat.zero_le _
  have f : KSub.Fits r (expand q) := by
    intro i z _
    cases z with
    | top => exact Form.read.ok ff _
    | old z => cases z
  have e : KSub.Fits r (KSub.identity (V := Ctx)) := fun ⦃_⦄ _ h => h
  have c : Commute (expand q) KSub.identity := by
    intro T
    rw [Con.sub_id,Con.sub_id]
    exact .refl _
  rcases h with h|h
  · refine ⟨_,points,expand q,KSub.identity,d,ff,f,e,c,?_⟩
    intro a b u
    rw [readPlug,Con.sub_id,h _ _ u]
    exact .refl _
  · refine ⟨_,points,KSub.identity,expand q,d,ff,e,f,fun T => (c T).symm,?_⟩
    intro a b u
    rw [readPlug,Con.sub_id,h _ _ u]
    exact .refl _

theorem criterion (h : Common x ps) : Solvable ps r ↔ Factor x ps :=
  ⟨forced h,fun p => enough p r⟩

theorem oneName (g : Only x a) (h : Only x b) (p : Test a b r) : Test a b 0 := by
  have c : Common x [(a,b)] := by
    intro l m e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp e)
    exact ⟨g,h⟩
  exact literal (enough (forced c (test.mp p)) 0)

end Unary

end Pairs
end TLCA12.Offset.Pattern
