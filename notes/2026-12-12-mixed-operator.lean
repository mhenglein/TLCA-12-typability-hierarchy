import FrontierResearch.Lowering.RoundPairSelf

/-! Issue 187. Test the mixed pair in one literal client.
Run from formal with lake env lean -t 0 ../notes/2026-12-12-mixed-operator.lean -/
namespace MixedOperator
open FrontierResearch FrontierResearch.Problem5 FrontierResearch.Lowering
open FrontierResearch.Problem5.Omega
open Subject SingleRedex FixedOperator NormalHead

private abbrev x := Term.var 0
private abbrev y := Term.var 1
private abbrev D := Term.selfApp
private abbrev L := Term.lam (.lam (.app x y))
private abbrev b := Term.app x (.app x y)
private abbrev U := Term.lam b
private abbrev client := Term.app (.app y (.app x D)) (.app x L)
private abbrev program := Term.app (.lam client) U

-- Both inputs finish after substitution. The common free variable z
-- is also the receiver of the two results in the enclosing program.
example : redexes U = 0 ∧ redexes D = 0 ∧ redexes L = 0 ∧
    occurrences 0 b = 2 := by decide

theorem active : Develop (inst b D) (.app (.app x x) (.app x x)) ∧
    redexes (.app (.app x x) (.app x x)) = 0 := by
  have inner : Develop (.app D x) (.app x x) :=
    .beta (.refl (.app x x)) (.refl x) (by decide)
  exact ⟨.beta (.refl (.app x x)) inner (by decide),rfl⟩

private abbrev outL := Term.lam (.app x (.lam (.app x (.var 2))))
theorem returnsLambda : Develop (inst b L) outL ∧ redexes outL = 0 := by
  have inner : Develop (.app L x) (.lam (.app x y)) :=
    .beta (.refl (.lam (.app x y))) (.refl x) (by decide)
  exact ⟨.beta (.refl (.lam (.app x y))) inner (by decide),rfl⟩

private abbrev bot := FreeHeadLowering.bottom
private abbrev unary := Kind.arr .star .star
private abbrev A := Ty.var 0
private abbrev F := Ty.var 1
private abbrev G := Ty.var 0
private abbrev H := Ty.all .star
  (.arr (.app (.var 2) A) (.app (.var 2) (.app (.var 1) A)))
private abbrev result := Ty.app F (.app G (.app G bot))

/-- ∀F G. (∀A.F A → F (G A)) → F (G (G ⊥)). -/
def scheme := Ty.all unary (.all unary (.arr H result))

private theorem kb : F1.HasKind d bot .star := .all (.var rfl)

theorem sharedOperator : F1.HasType [] [bot] U scheme := by
  have kf : F1.HasKind [unary,unary] F unary := .var rfl
  have kg : F1.HasKind [unary,unary] G unary := .var rfl
  have kh : F1.HasKind [unary,unary] H .star :=
    .all (.arr (.app (.var rfl) (.var rfl))
      (.app (.var rfl) (.app (.var rfl) (.var rfl))))
  have op : F1.HasType [unary,unary] [H,bot] x H := .var rfl kh
  have z : F1.HasType [unary,unary] [H,bot] y bot := .var rfl kb
  have start : F1.HasType [unary,unary] [H,bot] y (.app F bot) :=
    .inst z (.app kf kb)
  have inner : F1.HasType [unary,unary] [H,bot] (.app x y) (.app F (.app G bot)) :=
    .app (.inst op kb) start
  exact .gen (.gen (.lam kh (.app (.inst op (.app kg kb)) inner)))

private abbrev identityFamily := Ty.abs .star A
private abbrev B := Ty.abs .star bot
private abbrev J := Ty.abs .star (.arr bot bot)
private abbrev env := [scheme,bot]
private theorem kid : F1.HasKind [] identityFamily unary := .abs (.var rfl)
private theorem d : F1.HasType [] env x scheme :=
  .var rfl (F1.Boundary.typing_is_proper sharedOperator)

-- Δ gets F = constant ⊥ and G = identity.
theorem firstCall : F1.HasType [] env (.app x D) (.app B (.app identityFamily (.app identityFamily bot))) := by
  have constKind : F1.HasKind [] B unary := .abs kb
  have fn := F1.HasType.inst (.inst d constKind) kid
  have delta : F1.HasType [] env D (.all .star (.arr bot bot)) := by
    apply F1.HasType.gen
    apply F1.HasType.lam kb
    exact .app (.inst (.var (a := bot) rfl kb) (.arr kb kb)) (.var rfl kb)
  have ka : F1.HasKind [.star] A .star := .var rfl
  have left : F1.Conv [.star] .star (.app B A) bot := .beta kb ka kb
  have right : F1.Conv [.star] .star (.app B (.app identityFamily A)) bot :=
    .beta kb (.app (.abs (.var rfl)) ka) kb
  have conv := F1.Conv.all (F1.Conv.arr left.sym right.sym)
  exact .app fn (.conv delta conv (F1.conv_wellKinded conv).2)

-- L gets F = identity and G = constant (⊥ → ⊥).
theorem secondCall : F1.HasType [] env (.app x L) (.app identityFamily (.app J (.app J bot))) := by
  have kj : F1.HasKind [] J unary := .abs (.arr kb kb)
  have fn := F1.HasType.inst (.inst d kid) kj
  have ka : F1.HasKind [.star] A .star := .var rfl
  have lam : F1.HasType [] env L (.all .star (.arr A (.arr bot bot))) := by
    apply F1.HasType.gen
    apply F1.HasType.lam ka
    apply F1.HasType.lam kb
    exact .app (.inst (.var (a := bot) rfl kb) (.arr ka kb)) (.var rfl ka)
  have left : F1.Conv [.star] .star (.app identityFamily A) A := .beta (.var rfl) ka ka
  have kja : F1.HasKind [.star] (.app J A) .star := .app (.abs (.arr kb kb)) ka
  have right : F1.Conv [.star] .star (.app identityFamily (.app J A)) (.arr bot bot) :=
    .trans (.beta (.var rfl) kja kja) (.beta (.arr kb kb) ka (.arr kb kb))
  have conv := F1.Conv.all (F1.Conv.arr left.sym right.sym)
  exact .app fn (.conv lam conv (F1.conv_wellKinded conv).2)

theorem both : F1.HasType [] env client bot := by
  have h : F1.HasType [] env y bot := .var rfl kb
  have k1 := F1.Boundary.typing_is_proper firstCall
  have k2 := F1.Boundary.typing_is_proper secondCall
  exact .app (.app (.inst h (.arr k1 (.arr k2 kb))) firstCall) secondCall

theorem checked : F1.HasType [] [bot] program bot :=
  .app (.lam (F1.Boundary.typing_is_proper sharedOperator) both) sharedOperator

-- The same raw program reaches normal form in three developments.
private abbrev pair (f g : Term) := Term.app (.app x f) g
theorem path : ∃ v w n, Develop program v ∧ Develop v w ∧ Develop w n ∧ redexes n = 0 := by
  have first : Develop program (pair (.app U D) (.app U L)) :=
    .beta (.refl client) (.refl U) (by decide)
  have nextD : Develop (.app U D) (inst b D) :=
    .beta (.refl b) (.refl D) (by decide)
  have nextL : Develop (.app U L) (inst b L) :=
    .beta (.refl b) (.refl L) (by decide)
  exact ⟨_,_,_,first,.app (.app (.refl x) nextD) nextL,
    .app (.app (.refl x) active.1) returnsLambda.1,rfl⟩

-- Binding the common free receiver also gives a closed example.
example : freeWidth (.lam program) = 0 := by decide
theorem closed : F1.HasType [] [] (.lam program) (.arr bot bot) := .lam kb checked

#print axioms closed
#print axioms path
#print axioms checked
#print axioms active
#print axioms returnsLambda
end MixedOperator
