import FrontierResearch.Lowering.TransportTrace
import FrontierResearch.Lowering.LocalConflict

/-! The same returned value is used at different high constructors.
A second family instantiates it at its own scheme repeatedly, so a row of
one instance becomes the complete scheme consumed at the next instance. -/
namespace FrontierResearch.Lowering.TransportExamples

open Problem5 Problem5.Omega OmegaTrace LocalKinding TransportShape TransportTrace
open GrowingObservations ConversionNormal

abbrev s := Ty.all Rigid.high LocalConflict.body
abbrev u := Rigid.unitTy
abbrev a := Ty.arr u (.arr u u)
abbrev result := Ty.arr (.arr a a) a
abbrev carrier := Ty.arr s s

theorem sk : HasKind d s .star := ProducersSyntax.omega_closed (.all LocalConflict.body_kind)
private theorem uk : HasKind d u .star := .all (.arr (.var rfl) (.var rfl))
private theorem ak : HasKind d a .star := .arr uk (.arr uk uk)
private theorem result_kind : HasKind d result .star := .arr (.arr ak ak) ak

private abbrev receiver := Ty.abs Rigid.unary (.app (.var 0) a)
private abbrev argument := Ty.abs Rigid.unary u
private theorem recv_kind : HasKind d receiver Rigid.high := .abs (.app (.var rfl) ak)
private theorem arg_kind : HasKind d argument Rigid.high := .abs uk

private theorem receiver_type : Conv (instantiate LocalConflict.body receiver) (.arr a result) := by
  have i : Conv (.app receiver (input 0)) a := Conv.beta.trans (Conv.beta (k := .star))
  have j : Conv (.app receiver (input 1)) (.arr a a) := Conv.beta.trans (Conv.beta (k := .star))
  exact .arr i (.arr j i)

private theorem argument_type : Conv (instantiate LocalConflict.body argument) a :=
  .arr .beta (.arr .beta .beta)

def two (v : Trace d g m s) : Trace d g (.app m m) result :=
  .app (.conv (.inst v recv_kind) receiver_type (.arr ak result_kind))
    (.conv (.inst v arg_kind) argument_type ak)

private theorem body_normal : BetaNormal LocalConflict.body := (ConversionKeys.isNormal_iff _).mp rfl

private theorem found {v : Trace d g m s} (R : Reader) (h : (R.read s).isSome = true) :
    (atBinder R (LocalTrace.unAll (proper v.typing))).isSome = true := by
  unfold atBinder
  rw [key_of_normal _ body_normal .refl]
  exact h

theorem accept_two (R : Reader) (I : Introduction) (v : Trace d g m s)
    (h : (R.read s).isSome = true) (ok : accepts R I v = true) : accepts R I (two v) = true := by
  simp only [two, accepts, ok, found (v := v) R h, Bool.true_or, Bool.true_and]

/-- If each observed output of the high constructor is S itself, the
instantiated value can take S twice and return S again. -/
private abbrev returnS := Ty.abs Rigid.unary s

private theorem returnS_kind : HasKind d returnS Rigid.high := .abs sk

def triple (v : Trace d g m s) : Trace d g (.app (.app m m) m) s :=
  .app (.app (.conv (.inst v returnS_kind) (.arr .beta (.arr .beta .beta))
    (.arr sk (.arr sk sk))) v) v

def repeatedTerm : Nat → Term → Term
  | 0, m => m
  | n+1, m => let t := repeatedTerm n m; .app (.app t t) t

def repeated (n : Nat) (v : Trace d g m s) : Trace d g (repeatedTerm n m) s :=
  match n with
  | 0 => v
  | k+1 => triple (repeated k v)

theorem accepts_repeated (R : Reader) (I : Introduction) (n : Nat) (v : Trace d g m s)
    (h : (R.read s).isSome = true) (ok : accepts R I v = true) : accepts R I (repeated n v) = true := by
  induction n with
  | zero => exact ok
  | succ n ih =>
    change accepts R I (triple (repeated n v)) = true
    simp only [triple, accepts, ih, found (v := repeated n v) R h, Bool.true_or, Bool.true_and]
    exact Bool.and_eq_true_iff.mpr ⟨ih, ih⟩

def passed : Trace [] [carrier, s] (.app (.var 0) (.var 1)) s :=
  .app (.var rfl (.arr sk sk)) (.var rfl sk)

/-- At depth zero the subject is λp.λf.(f p)(f p). -/
def carried (n : Nat) := Trace.lam sk (Trace.lam (.arr sk sk) (two (repeated n passed)))

theorem accepts_carried (R : Reader) (I : Introduction) (n : Nat) (h : (R.read s).isSome = true) :
    accepts R I (carried n) = true :=
  accept_two R I _ h (accepts_repeated R I n passed h rfl)

end FrontierResearch.Lowering.TransportExamples
