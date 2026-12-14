import TLCA12.WalkTestBinary

/-! If every route runs, every labelling reduces to ordinary sharing
on unbranched wirings with heights. This is the exact class of wirings
on which checking each route separately always suffices. -/
namespace TLCA12.Offset.WalkTest
open FomegaCollapse Scheme Return

variable {X V E : Type} {D : Alphabet X} {G : Diagram V E X}
  {s t : List X} {p : List E} {e : E} {v : V} {K : List Kind} {r : Nat}


open Network PairShape.Probe

theorem common_sharing [DecidableEq X] (fin : FiniteGraph V) (ports : FiniteGraph E) :
    (∀ p, At D r G p ↔ AtOrder r G.d p) ↔ Common D G :=
  (Cyclic.criterion (D := D) (G := G) (r := r) fin ports (At D r G)
    (fun _ h => h.test) (fun _ h => h)).trans schedule_iff

theorem allNecessary (fin : FiniteInputs G)
    (remove : ∀ m : V → Tm, (∀ v, (m v).Normal) →
      Dual.Literal D r G (fun v => some (m v)) → AtOrder r G.d (fun v => some (m v))) :
    Full D G := by
  classical
  apply full_iff.mpr
  intro v p l
  cases p with
  | nil => exact ⟨[],[],.refl _⟩
  | cons e p =>
    apply Classical.byContradiction
    intro no
    let tests := [(e::p).reverse]
    have clear : ∀ q ∈ tests, ¬ feasible D G q := by
      intro q h
      obtain rfl := List.mem_singleton.mp h
      rintro ⟨u,w,s,t,_,run⟩
      exact no ⟨t,s,run⟩
    have sol : Dual.Literal D r G (test G tests) := build fin clear
    let ms := tests.map List.reverse
    let f := program G (histories ms) ms
    have old := remove f (normal G _ _) sol
    let H := color G (fun _ => false)
    have again : At (freeLetters Bool) r H (test H tests) := by
      rw [show test H tests = test G tests from fixed G _ _ _]
      exact Offset.free _ old
    have ne : [] ∉ tests := by simp [tests]
    have liveH : live H = live G := by
      funext w q
      induction q generalizing w with
      | nil => rfl
      | cons a q ih => rw [live,live,ih]; rfl
    obtain ⟨u,path⟩ := active.mp (show live H v (e::p) by rw [liveH]; exact l)
    obtain ⟨s,t,run⟩ := colorFull G (fun _ => false) _ _ _ path
    exact avoid ne again _ List.mem_cons_self ⟨u,v,s,t,path,run⟩

def ExactOnRoutes (G : Diagram V E X) (r : Nat) :=
  ∀ (Y : Type) (F : Alphabet Y) (a b : E → List Y),
    let H := Diagram.mk G.slots G.src a b
    FiniteInputs H → ((∀ p, At F r H p ↔ AtOrder r G.d p) ↔ Full F H)

theorem boundary (G : Diagram V E X) (r : Nat) : ExactOnRoutes G r ↔ Shape G := by
  constructor
  · intro h
    apply (binary G r).mp
    intro b m _ sol
    have eq := (h Bool (freeLetters Bool) (fun _ => []) (fun e => [b e])
      (colorFinite G b)).mpr (colorFull G b)
    exact ((eq _).mp sol).omega
  · rintro ⟨k,s⟩ Y F a b H fin
    constructor
    · intro h
      exact allNecessary (r := r) fin (fun m _ g => (h _).mp g.test)
    · exact ordinary_full ⟨k,s⟩

end TLCA12.Offset.WalkTest
