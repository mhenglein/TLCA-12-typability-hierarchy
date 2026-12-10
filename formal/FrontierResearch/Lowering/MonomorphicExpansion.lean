import FrontierResearch.Lowering.MonomorphicObservation
import FrontierResearch.Lowering.ScopeProbe

/-! Apply a closed monomorphic unary constructor to all its occurrences
in a normal type. Each applied occurrence expands to an arrow tree. -/
namespace FrontierResearch.Lowering.MonomorphicExpansion
open Problem5 Problem5.Omega ConversionNormal FiniteClients MonomorphicObservation

private abbrev setting (n : Nat) (t : Ty) := liftSubN n (oneSub (.abs .star t))

private theorem at_slot (ht : ArrowTree t) (n : Nat) : setting n t n = .abs .star t := by
  have e := liftSubN_at n (oneSub (.abs .star t)) 0
  rw [Nat.add_zero] at e
  exact e.trans (closed_renameDepth (Shared.closed_omega_sub (constructor_kind ht)) n)

private theorem away {n i : Nat} (ne : i ≠ n) : ∃ j, ∀ t, setting n t i = .var j := by
  induction n generalizing i with
  | zero =>
    cases i with
    | zero => exact (ne rfl).elim
    | succ i => exact ⟨i,fun _ => rfl⟩
  | succ n ih =>
    cases i with
    | zero => exact ⟨0,fun _ => rfl⟩
    | succ i =>
      obtain ⟨j,h⟩ := ih (fun eq => ne (congrArg Nat.succ eq))
      exact ⟨j+1, fun t => congrArg (Ty.rename Nat.succ) (h t)⟩

/-- The designated unary variable is at de Bruijn index n. -/
def expand (n : Nat) (tree : Ty) : Ty → Ty
  | .var i => setting n tree i
  | .arr a b => .arr (expand n tree a) (expand n tree b)
  | .all k b => .all k (expand (n+1) tree b)
  | .abs k b => .abs k (expand (n+1) tree b)
  | .app f x => if f = .var n then instantiate tree (expand n tree x)
    else .app (expand n tree f) (expand n tree x)

theorem expand_here (t : ArrowTree tree) (n : Nat) :
    expand n tree (.var n) = .abs .star tree := at_slot t n

theorem expand_away {n i : Nat} (off : i ≠ n) :
    ∃ j, ∀ t, expand n t (.var i) = .var j := away off

theorem correct (ht : ArrowTree t) (b : Ty) (n : Nat) :
    Conv (b.subst (setting n t)) (expand n t b) := by
  induction b generalizing n with
  | var => exact .refl
  | arr _ _ l r => exact .arr (l _) (r _)
  | all k b ih => exact .all (ih (n+1))
  | abs k b ih => exact .abs (ih (n+1))
  | app f x l r =>
    by_cases hit : f = .var n
    · subst f
      simp only [Ty.subst,expand,at_slot ht]
      exact (Conv.app .refl (r n)).trans .beta
    · simp only [expand,if_neg hit]
      exact .app (l _) (r _)

private theorem normal_fill (ht : ArrowTree t) (hx : BetaNormal x) :
    BetaNormal (instantiate t x) := by
  induction ht with
  | var => exact hx
  | arr _ _ l r => exact .arr l r

private theorem not_abs (t : Ty) (ks : List Kind)
    (hf : HasKind (ks ++ Rigid.unary :: ctx) f (.arr j k))
    (old : ∀ s b, f ≠ .abs s b) (off : f ≠ .var ks.length) : ∀ s b, expand ks.length t f ≠ .abs s b := by
  cases f with
  | var i =>
    obtain ⟨l,h⟩ := away (n := ks.length) (i := i) (fun eq => off (congrArg Ty.var eq))
    simp [expand,h]
  | arr | all => intro s b eq; cases eq
  | abs s b => exact (old s b rfl).elim
  | app g x =>
    by_cases atG : g = .var ks.length
    · subst g
      cases hf with
      | app kg _ =>
        cases kg with
        | var look =>
          simp at look
    · simp [expand,atG]

theorem normal (ht : ArrowTree t) (ks : List Kind) (hn : BetaNormal b)
    (hb : HasKind (ks ++ Rigid.unary :: ctx) b k) : BetaNormal (expand ks.length t b) := by
  induction hn generalizing ks k with
  | @var i =>
    by_cases hit : i = ks.length
    · subst i
      rw [expand,at_slot ht]
      have nt : BetaNormal t := by
        induction ht with
        | var => exact .var
        | arr _ _ l r => exact .arr l r
      exact .abs nt
    · obtain ⟨j,h⟩ := away hit
      rw [expand,h t]
      exact .var
  | arr _ _ l r => cases hb with | arr ha ht' => exact .arr (l ks ha) (r ks ht')
  | @all _ j _ ih => cases hb with | all h => exact .all (ih (j :: ks) h)
  | @abs _ j _ ih => cases hb with | abs h => exact .abs (ih (j :: ks) h)
  | @app f x _ _ no l r =>
    cases hb with
    | app kf kx =>
      by_cases hit : f = .var ks.length
      · simp only [expand,if_pos hit]
        exact normal_fill ht (r ks kx)
      · simp only [expand,if_neg hit]
        exact .app (l ks kf) (r ks kx) (not_abs t ks kf no hit)

private theorem probe_kind (hh : HasKind ctx h Rigid.high) :
    HasKind (Rigid.unary :: ctx) (UnaryProbe.probe h) .star :=
  .app (ProducersSyntax.omega_rename hh (r := Nat.succ) (fun hi => hi)) (.var rfl)

abbrev body (hh : HasKind ctx h Rigid.high) := (ConversionKeys.key (probe_kind hh)).val

theorem observed (hh : HasKind ctx h Rigid.high) (ht : ArrowTree t) (atTree : Conv g (.abs .star t)) :
    Conv (.app h g) (expand 0 t (body hh)) := by
  have p : instantiate (UnaryProbe.probe h) g = .app h g := by
    change Ty.app ((h.rename Nat.succ).subst (FiniteClients.oneSub g)) g = _
    rw [StateTransition.drop_rename]
  rw [← p]
  exact (LocalKinding.inst_congr (ConversionKeys.key (probe_kind hh)).property.2 atTree).trans
    (correct ht _ 0)

theorem observed_normal (hh : HasKind ctx h Rigid.high) (ht : ArrowTree t) :
    BetaNormal (expand 0 t (body hh)) :=
  normal ht [] (ConversionKeys.key (probe_kind hh)).property.1 (LocalKinding.key_kind (probe_kind hh))

def uses (n : Nat) : Ty → Bool
  | .var i => i == n
  | .arr a b | .app a b => uses n a || uses n b
  | .abs _ b | .all _ b => uses (n+1) b

private theorem off_slot {n i : Nat} (off : i ≠ n) (x y : Ty) :
    liftSubN n (oneSub x) i = liftSubN n (oneSub y) i := by
  induction n generalizing i with
  | zero => cases i with
    | zero => exact (off rfl).elim
    | succ => rfl
  | succ n ih => cases i with
    | zero => rfl
    | succ i => exact congrArg (Ty.rename Nat.succ) (ih (fun eq => off (congrArg Nat.succ eq)))

private theorem absent (p : Ty) (n : Nat) (no : uses n p = false) (x y : Ty) :
    p.subst (liftSubN n (oneSub x)) = p.subst (liftSubN n (oneSub y)) := by
  induction p generalizing n with
  | var i => exact off_slot (by simpa [uses] using no) x y
  | arr a b l r | app a b l r =>
    simp only [uses, Bool.or_eq_false_iff] at no
    simp only [Ty.subst,l n no.1,r n no.2]
  | all k b ih => exact congrArg (Ty.all k) (ih (n+1) no)
  | abs k b ih => exact congrArg (Ty.abs k) (ih (n+1) no)

/-- If the normalized body ignores F, its output is constant even when
the next constructor arguments contain universals or have free variables. -/
theorem constant_of_unused (hh : HasKind ctx h Rigid.high) (no : uses 0 (body hh) = false)
    (x y : Ty) : Conv (.app h x) (.app h y) := by
  have ev (v : Ty) : Conv (.app h v) (instantiate (body hh) v) := by
    have eq : instantiate (UnaryProbe.probe h) v = .app h v := by
      change Ty.app ((h.rename Nat.succ).subst (FiniteClients.oneSub v)) v = _
      rw [StateTransition.drop_rename]
    rw [← eq]
    exact LocalKinding.inst_congr (ConversionKeys.key (probe_kind hh)).property.2 .refl
  have same : instantiate (body hh) x = instantiate (body hh) y := absent _ 0 no x y
  have left := ev x
  rw [same] at left
  exact left.trans (ev y).sym

end FrontierResearch.Lowering.MonomorphicExpansion
