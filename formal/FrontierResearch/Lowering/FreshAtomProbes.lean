import FrontierResearch.Lowering.FreshAtom
import FrontierResearch.Lowering.FreeOperand
import FrontierResearch.Lowering.ObservationSlots

/-! No finite list of extra calls y (K u) with closed, typable u restores
the fresh-atom implication in ordinary F₁. -/
namespace FrontierResearch.Lowering.FreshAtomProbes
open Problem5 Problem5.Omega SingleRedex Subject
open FreshAtom (unary poly linearPayload)
open IdentityOperator (U)
open FixedResultReduction (function_typable argument_typable body_typable)

private def keep (m n : Term) := Term.app (.app Term.kestrel m) n

/-- The extra calls are separate arguments. All use the same y. -/
def calls : List Term → Term
  | [] => keep (.app (.var 0) (.var 0)) (.app (.var 0) Term.selfApp)
  | u :: us => keep (calls us) (.app (.var 0) (.app Term.kestrel u))

private def right := Term.lam (keep (.var 0)
  (keep (.lam (.app (.var 1) (.app (.var 1) (.var 0)))) linearPayload))

def test (us : List Term) := Term.app (.lam (calls us)) right

theorem empty : test [] = FreshAtom.test linearPayload := rfl

private theorem kept (l : F1.HasType d g m a) (r : F1.HasType d g n b) :
    F1.HasType d g (keep m n) a :=
  .app (.app (.lam (F1.Boundary.typing_is_proper l)
    (.lam (F1.Boundary.typing_is_proper r) (.var rfl (F1.Boundary.typing_is_proper l)))) l) r

private abbrev pair (f g : Ty) :=
  Ty.all .star (.arr (.app f (.var 0)) (.app g (.var 0)))
private abbrev S := poly (pair (.var 3) (.var 2))

/-- ∀F G.S → S, with S = ∀b.D → D, D = ∀a.F a → G a. -/
def scheme := Ty.all unary (.all unary (.arr S S))
private abbrev y := Term.var 0
private abbrev T := poly (poly U)

private theorem ky : F1.HasKind d scheme .star := Representability.infer_iff.mp rfl
private theorem ku : F1.HasKind d U .star := .all (.arr (.var rfl) (.var rfl))
private theorem ks : F1.HasKind d (poly U) .star := .all (.arr ku ku)
private theorem kt : F1.HasKind d T .star := .all (.arr ks ks)

private theorem readId : F1.HasType d [scheme] y (.arr (poly U) (poly U)) := by
  have k : F1.HasKind d (.abs .star (.var 0)) unary := .abs (.var rfl)
  have cv : F1.Conv (.star :: .star :: d) .star
      (.app (.abs .star (.var 0)) (.var 0)) (.var 0) := .beta (.var rfl) (.var rfl) (.var rfl)
  have v := F1.Conv.all (q := .star) (.arr (.all (.arr cv cv)) (.all (.arr cv cv)))
  have first : F1.HasType d [scheme] y scheme := .var rfl ky
  exact .conv (.inst (.inst first k) k) (.arr v v) (.arr ks ks)

/-- Each extra call can select its own two endpoints. -/
private theorem readConst (a : F1.HasKind [] l .star) (b : F1.HasKind [] r .star) :
    F1.HasType [] [scheme] y
      (.arr (poly (.all .star (.arr l r))) (poly (.all .star (.arr l r)))) := by
  have f : F1.HasKind [] (.abs .star l) unary := .abs (Shared.closed_kind a)
  have g : F1.HasKind [] (.abs .star r) unary := .abs (Shared.closed_kind b)
  have first : F1.HasType [] [scheme] y scheme := .var rfl ky
  have step := F1.HasType.inst first f
  let j := (((Ty.abs .star l).rename Nat.succ).rename Nat.succ).rename Nat.succ
  change F1.HasType [] [scheme] y (.all unary
    (.arr (poly (pair j (.var 2))) (poly (pair j (.var 2))))) at step
  have rf := ObservationSlots.closed_rename (F1.Embedding.hasKind_embed f)
  have rg := ObservationSlots.closed_rename (F1.Embedding.hasKind_embed g)
  simp only [j,rf] at step
  have result := F1.HasType.inst step g
  let j' := ((Ty.abs .star r).rename Nat.succ).rename Nat.succ
  let i' := (Ty.abs .star l).subst (liftSub (liftSub (fun | 0 => Ty.abs .star r | n+1 => Ty.var n)))
  change F1.HasType [] [scheme] y (.arr (poly (pair i' j')) (poly (pair i' j'))) at result
  simp only [i',j',rg,Shared.closed_sub f] at result
  have reduce {t} (k : F1.HasKind [] t .star) :
      F1.Conv [.star,.star] .star (.app (.abs .star t) (.var 0)) t := by
    have e : instantiate t (.var 0) = t := Shared.closed_sub k _
    have typed : F1.HasKind [.star,.star] (instantiate t (.var 0)) .star :=
      e.symm ▸ Shared.closed_kind k
    have cv := F1.Conv.beta (Shared.closed_kind (d := [.star,.star,.star]) k)
      (F1.HasKind.var (i := 0) (d := [.star,.star]) (k := .star) rfl) typed
    rwa [e] at cv
  have cv := F1.Conv.all (q := .star) (.arr (reduce a) (reduce b))
  have eq := F1.Conv.all (q := .star) (.arr cv cv)
  exact .conv result (.arr eq eq) (F1.conv_wellKinded (.arr eq eq)).2

private theorem old : F1.HasType [] [scheme] (calls []) T := by
  have yy : F1.HasType [] [scheme] (.app y y) T :=
    .app (readConst ku ku) (.gen readId)
  have arg : F1.HasType [] [scheme] Term.selfApp (poly U) := by
    apply F1.HasType.gen
    apply F1.HasType.lam ku
    have z : F1.HasType [.star] [U,scheme] (.var 0) U := .var rfl ku
    exact .app (.inst z ku) z
  exact kept yy (.app readId arg)

private theorem add (sc : freeWidth u = 0) (ok : F1.Typable u)
    (prev : F1.HasType [] [scheme] (calls us) T) :
    F1.HasType [] [scheme] (calls (u :: us)) T := by
  obtain ⟨_,h⟩ := FixedOperator.closed_first ok sc
  obtain ⟨a,b,ab⟩ := FreeOperand.at_arrow h
  have pairKind := F1.Boundary.typing_is_proper ab
  have ⟨ka,kb⟩ : F1.HasKind [] a .star ∧ F1.HasKind [] b .star := by
    cases pairKind with | arr l r => exact ⟨l,r⟩
  let e := Ty.all .star (.arr a b)
  have ke : F1.HasKind [.star] e .star := .all (Shared.closed_kind pairKind)
  have base : F1.HasType [.star,.star] [] u (.arr a b) :=
    CriticalHead.empty_to_kinds (n := 0) ab
  have moved : F1.HasType [.star,.star] [scheme] (rename id u) (.arr a b) :=
    SubjectPreservation.typing_rename base id (by simp)
  rw [rename_id] at moved
  have v : F1.HasType [.star] [scheme] u e := .gen moved
  have fn : F1.HasType [.star] [scheme] Term.kestrel (.arr e (.arr e e)) :=
    .lam ke (.lam ke (.var rfl ke))
  exact kept prev (.app (readConst ka kb) (.gen (.app fn v)))

private abbrev D := pair (.var 2) (.var 1)
private abbrev d := [unary,unary]
private abbrev W := Ty.app (.var 1) U

private theorem supply : F1.HasType [] [] right scheme := by
  have kx : F1.HasKind d S .star := Representability.infer_iff.mp rfl
  have kd : F1.HasKind d D .star := Representability.infer_iff.mp rfl
  have kw : F1.HasKind d W .star := Representability.infer_iff.mp rfl
  have x : F1.HasType d [S] (.var 0) S := .var rfl kx
  have use1 : F1.HasType d [D,S] (.var 1) (.arr D D) := .inst (.var rfl kx) ku
  have twice := F1.HasType.lam kd (.app use1 (.app use1 (.var (i := 0) rfl kd)))
  have use2 : F1.HasType d [W,D,S] (.var 2) (.arr D D) := .inst (.var rfl kx) ku
  have call : F1.HasType d [W,D,S] (.app (.var 2) (.var 1)) (.arr W (.app (.var 0) U)) :=
    .inst (.app use2 (.var rfl kd)) ku
  have m : F1.HasType d [S] linearPayload (.arr D (.arr W (.app (.var 0) U))) :=
    .lam kd (.lam kw (.app call (.var rfl kw)))
  exact .gen (.gen (.lam kx (kept x (kept twice m))))

/-- The scheme and the final result type are independent of the list. -/
theorem accept (all : ∀ u ∈ us, freeWidth u = 0 ∧ F1.Typable u) :
    F1.HasType [] [] (test us) T := by
  have body : F1.HasType [] [scheme] (calls us) T := by
    induction us with
    | nil => exact old
    | cons u us ih =>
      obtain ⟨sc,ok⟩ := all u (by simp)
      exact add sc ok (ih fun v hv => all v (List.mem_cons_of_mem _ hv))
  exact .app (.lam ky body) supply

theorem extract (h : F1.Typable (test us)) : ∀ u ∈ us, F1.Typable u := by
  have body := body_typable (function_typable h)
  clear h
  induction us with
  | nil => simp
  | cons u us ih =>
    intro v mem
    rcases List.mem_cons.mp mem with rfl | tail
    · exact argument_typable (argument_typable (argument_typable body))
    · exact ih (argument_typable (function_typable body)) v tail

theorem probes_iff (sc : ∀ u ∈ us, freeWidth u = 0) :
    F1.Typable (test us) ↔ ∀ u ∈ us, F1.Typable u :=
  ⟨extract,fun h => ⟨[],[],T,trivial,by simp,accept (fun u hu => ⟨sc u hu,h u hu⟩)⟩⟩

end FrontierResearch.Lowering.FreshAtomProbes
