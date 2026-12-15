import TLCA12.DecisionBounds
import TLCA12.DecisionForms
import TLCA12.WalkCertForms

/-! Optional comparison at the pinned #305 head. With no evidence or
a rejected certificate, the executable decision uses #305 directly. -/
namespace TLCA12.Offset.Pattern.WalkCert
variable {V X : Type} [DecidableEq V]

def answer (e : Evidence V) (r : Nat) : Bool :=
  match e with
  | .zero _ => true
  | .one .. => decide (0 < r)
  | .impossible .. => false

def decideAt (g : Decision.Input V) (e : Option (Evidence V)) (r : Nat) : Bool :=
  match e with
  | none => g.test r
  | some c => if check ⟨g.forks,g.requests⟩ g.vertices.length c then answer c r else g.test r

theorem decideAt_correct {g : Decision.Input V} (h : g.Full) (e : Option (Evidence V))
    (r : Nat) : decideAt g e r = true ↔ g.graph.Solution r := by
  cases e with
  | none => exact Decision.Input.correct h r
  | some c =>
    rw [decideAt]
    split
    · rename_i ok
      have u : g.graph.Solution r ↔ c.allows r := sound h ok r
      rw [u]
      cases c <;> simp [answer,Evidence.allows]
    · exact Decision.Input.correct h r

theorem agrees {g : Decision.Input V} (h : g.Full) (e : Option (Evidence V))
    (r : Nat) : decideAt g e r = g.test r :=
  Bool.eq_iff_iff.mpr ((decideAt_correct h e r).trans (Decision.Input.correct h r).symm)

def onPatterns [DecidableEq X] (ps : Pairs X) (e : Option (Evidence ps.Vertex)) (r : Nat) :=
  decideAt ⟨ps.nodes.attach,(compile ps).forks,(compile ps).asks⟩ e r

theorem onPatterns_correct [DecidableEq X] (ps : Pairs X)
    (e : Option (Evidence ps.Vertex)) (r : Nat) :
    onPatterns ps e r = true ↔ ps.Solvable r := by
  rw [Pairs.equivalent,← compiled]
  exact decideAt_correct (g := ⟨ps.nodes.attach,(compile ps).forks,(compile ps).asks⟩)
    (List.mem_attach _) e r

theorem onSingle [DecidableEq X] (a b : Form X)
    (e : Option (Evidence (Pairs.Vertex [(a,b)]))) (r : Nat) :
    onPatterns [(a,b)] e r = true ↔ Pairs.Test a b r :=
  (onPatterns_correct _ _ _).trans Pairs.test.symm

#guard !onPatterns Pairs.double none 0 && onPatterns Pairs.double none 1
#guard !decideAt (V := Fin 1) ⟨[0],[(0,0,0)],[]⟩
  (some (.zero (fun _ => ⟨⟨0,false,0,false,0,false,false⟩,0⟩))) 1

end TLCA12.Offset.Pattern.WalkCert
