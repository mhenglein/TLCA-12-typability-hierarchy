import TLCA12.SpanTestSupport

/-! Make one finite copy of the support for the outer block and another for the quantified prefix. -/
namespace TLCA12.Offset.SpanTest
open FomegaCollapse Scheme Tree

variable {X Y : Type} {K W P Q : List Kind} {i : Kind} {n : Nat}

abbrev older (xs : List X) := kinds xs ++ []

theorem older.ok (xs : List X) : Bounded 0 (older xs) := by
  rw [older,List.append_nil]
  exact kinds.bound _

noncomputable def names (xs : List (Label X)) :
    Name X → Ty (kinds xs ++ older xs)
  | .inl z => (slot [] xs z).ren (outer _ (kinds xs))
  | .inr z => slot (older xs) xs z

theorem names.ok (xs : List (Label X)) (z : Name X) : (names xs z).Fits 0 := by
  cases z with
  | inl z => exact (slot.ok _ _ _).ren _
  | inr z => exact slot.ok _ _ _

def emptyMap (K : List Kind) : KSub [] K := fun ⦃_⦄ x => by cases x

noncomputable def onOlder (xs : List (Label X)) (ρ : Action (Label X)) :
    KSub (older xs) (older xs) :=
  fill (P := []) (emptyMap _) (fun z => write (slot [] xs) (ρ z)) xs

noncomputable def onNewer (xs : List (Label X)) (θ : Action (Label X)) :
    KSub (kinds xs ++ older xs) (kinds xs ++ older xs) :=
  fill (outer (older xs) (kinds xs)).toSub
    (fun z => write (slot (older xs) xs) (θ z)) xs

theorem onOlder.ok (xs : List (Label X)) (ρ : Action (Label X)) :
    KSub.Fits 0 (onOlder xs ρ) :=
  fill.fits (fun ⦃_⦄ x => by cases x) (fun _ => write.fits (slot.ok _ _) _) _

theorem onNewer.ok (xs : List (Label X)) (θ : Action (Label X)) :
    KSub.Fits 0 (onNewer xs θ) :=
  fill.fits (tail := (outer (older xs) (kinds xs)).toSub) (fun ⦃_⦄ _ h => h) (fun _ => write.fits (slot.ok _ _) _) _

theorem onNewer.fixes (xs : List (Label X)) (θ : Action (Label X)) :
    Fixes (older xs) (kinds xs) (onNewer xs θ) := by
  intro j x
  unfold onNewer
  rw [fill.outerVar]
  rfl

theorem Fixes.weaken {u : KSub (Q ++ P) (Q ++ P)} (a : Fixes P Q u) (T : Ty P) :
    (T.ren (outer P Q)).sub u = T.ren (outer P Q) := by
  rw [Con.ren_sub,Con.ren_eq_sub]
  congr 1
  funext i x
  exact a x

end TLCA12.Offset.SpanTest
