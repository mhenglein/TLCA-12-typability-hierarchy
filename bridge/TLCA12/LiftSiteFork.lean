import TLCA12.LiftSiteLocal

/-! A global coloring can miss an acyclic instance of the theorem,
even with just two parallel ports. Use distinct tags for their
supplier and their consumer. -/
namespace TLCA12.Offset.LiftSite.Fork
open Scheme Network

def diagram : Diagram Bool Bool Bool where
  slots v := if v then [false,true] else []
  src _ := false
  give _ := []
  take e := [e]

def mark : Mark diagram Bool := ⟨fun _ => false,id⟩

def tags : Tags diagram Bool := by
  refine ⟨id,fun _ => true,?_⟩
  rintro (_|_) e h
  · simp [diagram] at h
  · rfl

theorem localColors : tags.Agrees mark (letters Bool) := by
  intro j u v c d left right h
  cases left <;> cases right
  · rfl
  · exact mark.separate _ _ h

theorem schedule : Schedulable (letters Bool) mark.sites := by
  refine ⟨fun z => if z.1 then [z.2] else [],?_⟩
  rintro ⟨(_|_),c⟩ e mem
  · simp [Mark.sites,diagram] at mem
  · have eq : e = c := by simpa [mark] using (List.mem_filter.mp mem).2
    subst c
    exact ⟨[],[],.refl _,.refl _⟩

theorem acyclic : Acyclic mark.sites.d := by
  have endpoints {x y n} (w : Walk mark.sites.d x y (n+1)) :
      x.1 = false ∧ y.1 = true := by
    induction n generalizing y with
    | zero =>
      cases w with
      | snoc pre edge =>
        cases pre
        obtain ⟨e,mem,_,rfl⟩ := mark.code.step.mp edge
        refine ⟨rfl,?_⟩
        cases hy : y.1
        · simp [Mark.simple,diagram,hy] at mem
        · rfl
    | succ n ih =>
      cases w with
      | snoc pre edge =>
        obtain ⟨e,_,_,rfl⟩ := mark.code.step.mp edge
        exact Bool.false_ne_true (ih pre).2 |>.elim
  rintro x ⟨n,w⟩
  have e := endpoints w
  exact Bool.false_ne_true (e.1.symm.trans e.2)

theorem descent {r : Nat} (hr : 1 ≤ r) : Lowers (fun i => At (letters Bool) i diagram) r := by
  have fin : FiniteGraph Bool := ⟨[false,true],by decide,by rintro (_|_) <;> simp⟩
  exact (Tags.criterion fin fin fin localColors schedule hr).mpr acyclic

theorem noGlobal {C : Type} [DecidableEq C] (m : Mark diagram C)
    (ok : m.Matches (letters Bool)) : ¬ Schedulable (letters Bool) m.sites := by
  have eq (e : Bool) : m.recv e = m.send e := by
    apply ok [e] [e] _ _ [] _ _ (fun _ _ _ => .inr (by simp [watch]))
    · simp [Mark.demands,diagram]
    · simp [Mark.demands,diagram]
  have same : m.send false = m.send true := by
    apply ok [false,true] [] _ _ [] _ _ (fun _ _ _ => .inl (by simp))
    · simp [Mark.demands,diagram]
    · simp [Mark.demands,diagram]
  have clash := (eq false).trans (same.trans (eq true).symm)
  rintro ⟨s,hs⟩
  obtain ⟨x,_,h,_⟩ := Mark.atPort hs (v := true) (e := false) (by decide)
  obtain ⟨y,_,g,_⟩ := Mark.atPort hs (v := true) (e := true) (by decide)
  rw [clash] at h
  have diff := (h.symm.trans g).watch_eq (a := false) (b := true) trivial
  simp [watch,diagram] at diff

end TLCA12.Offset.LiftSite.Fork
