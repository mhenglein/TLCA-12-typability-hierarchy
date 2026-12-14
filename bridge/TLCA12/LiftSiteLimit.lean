import TLCA12.LiftSiteFork
import TLCA12.LiftSiteUnpack

/-! Adding the terminal at the common user forces both colors at the
fork to coincide. There is no site schedule for any consistent local
coloring, although every solution still descends. -/
namespace TLCA12.Offset.LiftSite.Limit
open Scheme

def diagram := Sink.extend Fork.diagram true

theorem used (e : Option Bool) : ∃ v, e ∈ diagram.slots v := by
  cases e with
  | none => exact ⟨none,by decide⟩
  | some e => exact ⟨some true,by cases e <;> decide⟩

theorem descent {r : Nat} (hr : 1 ≤ r) : Lowers (fun i => At (letters Bool) i diagram) r :=
  (Sink.criterion hr).mpr (Fork.descent hr)

theorem noLocal {J C : Type} [DecidableEq C] (t : Tags diagram J) (m : Mark diagram C)
    (ok : t.Agrees m (letters Bool)) : ¬ Schedulable (letters Bool) m.sites := by
  have eq (e : Bool) : m.recv (some e) = m.send none := by
    have h : t.Demand m (t.port (some e)) [] (m.send none) := by
      rw [t.shared (some true) (some e) (by cases e <;> decide)]
      exact .give none
    exact ok (.take (some e)) h (fun _ _ _ => .inr (by simp [watch]))
  have clash := (eq false).trans (eq true).symm
  rintro ⟨s,hs⟩
  obtain ⟨x,_,h,_⟩ := Mark.atPort hs (v := some true) (e := some false) (by decide)
  obtain ⟨y,_,g,_⟩ := Mark.atPort hs (v := some true) (e := some true) (by decide)
  rw [clash] at h
  have diff := (h.symm.trans g).watch_eq (a := false) (b := true) trivial
  simp [watch,diagram,Sink.extend,Fork.diagram] at diff

end TLCA12.Offset.LiftSite.Limit
