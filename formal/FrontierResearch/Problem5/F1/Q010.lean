import FrontierResearch.Problem5.F1

namespace FrontierResearch.Problem5.F1.Q010
open Omega

abbrev unary := Kind.arr .star .star

private theorem shiftVarKind {q : Kind} {d : List Kind} {i : Nat} {k : Kind}
    (h : HasKind d (.var i) k) :
    HasKind (q :: d) (.var (i+1)) k := by
  cases h with
  | var h => exact .var (by simpa using h)

/-- Apply the constructor f to x exactly n times. -/
def iterTy (f x : Ty) : Nat → Ty
  | 0 => x
  | n+1 => .app f (iterTy f x n)

/-- Given f : * → *, the scheme ∀a. a → fⁿ a. -/
def liftAt (f : Ty) (n : Nat) : Ty :=
  .all .star (.arr (.var 0) (iterTy (f.rename Nat.succ) (.var 0) n))

/-- ∀f : * → *. (∀a. a → fᵐ a) → (∀a. a → fⁿ a). -/
def stage (m n : Nat) : Ty := .all unary (.arr (liftAt (.var 0) m) (liftAt (.var 0) n))

private theorem iterKind (hf : HasKind d f unary) (hx : HasKind d x .star) (n : Nat) :
    HasKind d (iterTy f x n) .star := by
  induction n with
  | zero => exact hx
  | succ _ ih => exact .app hf ih

private theorem varLiftKind (n : Nat) :
    HasKind (unary :: d) (liftAt (.var 0) n) .star :=
  .all (.arr (.var rfl) (iterKind (.var rfl) (.var rfl) n))

private theorem stageKind (m n : Nat) : HasKind d (stage m n) .star :=
  .all (.arr (varLiftKind m) (varLiftKind n))

/-- The body sⁿ x of a literal Church numeral. -/
def iterTerm (s x : Term) : Nat → Term
  | 0 => x
  | n+1 => .app s (iterTerm s x n)

def numeral (n : Nat) : Term := .lam (.lam (iterTerm (.var 1) (.var 0) n))

@[simp] private theorem iterRename (f x : Ty) (n : Nat) (r : Nat → Nat) :
    (iterTy f x n).rename r = iterTy (f.rename r) (x.rename r) n := by
  induction n with
  | zero => rfl
  | succ _ ih => simp [iterTy, Ty.rename, ih]

@[simp] private theorem iterSubst (f x : Ty) (n : Nat) (r : Nat → Ty) :
    (iterTy f x n).subst r = iterTy (f.subst r) (x.subst r) n := by
  induction n with
  | zero => rfl
  | succ _ ih => simp [iterTy, Ty.subst, ih]

@[simp] private theorem renameStage (m n : Nat) (r : Nat → Nat) :
    (stage m n).rename r = stage m n := by
  simp [stage, liftAt, Ty.rename, upRen]

private theorem instStage {m n : Nat} (ht : HasType d g t (stage m n)) (hf : HasKind d f unary) :
    HasType d g t (.arr (liftAt f m) (liftAt f n)) := by
  have typed := HasType.inst (b := .arr (liftAt (.var 0) m) (liftAt (.var 0) n)) ht hf
  simpa [instantiate, liftAt, Ty.rename, Ty.subst, liftSub, upRen] using typed

/-- An n-fold iterator transforms a polymorphic one-step map into an n-step map. -/
theorem numeralStep (n : Nat) : HasType [] [] (numeral n) (stage 1 n) := by
  apply HasType.gen
  apply HasType.lam (varLiftKind 1)
  apply HasType.gen
  apply HasType.lam (.var rfl)
  let ctx := [Ty.var 0, liftAt (.var 1) 1]
  have s : HasType [.star, unary] ctx (.var 1) (liftAt (.var 1) 1) :=
    .var rfl (.all (.arr (.var rfl) (.app (.var rfl) (.var rfl))))
  change HasType [.star, unary] ctx (iterTerm (.var 1) (.var 0) n) (iterTy (.var 1) (.var 0) n)
  induction n with
  | zero => exact .var rfl (.var rfl)
  | succ j ih =>
    have k := iterKind (d := [.star, unary]) (f := .var 1) (x := .var 0)
      (.var rfl) (.var rfl) j
    have step : HasType _ _ (.var 1)
        (.arr (iterTy (.var 1) (.var 0) j) (iterTy (.var 1) (.var 0) (j+1))) := .inst s k
    exact .app step ih

/-- λa. fⁿ a, for f the constructor variable at index i. -/
private def powerAt (i n : Nat) : Ty := .abs .star (iterTy (.var (i+1)) (.var 0) n)

private theorem iterAdd (f x : Ty) (m n : Nat) :
    iterTy f (iterTy f x m) n = iterTy f x (m+n) := by
  induction n with
  | zero => rfl
  | succ _ ih => simp [iterTy, ih]

private theorem powerBeta {d : List Kind} (i n : Nat) (x : Ty)
    (hi : HasKind d (.var i) unary)
    (hx : HasKind d x .star) :
    Conv d .star (.app (powerAt i n) x) (iterTy (.var i) x n) := by
  have body : HasKind (.star :: d)
      (iterTy (.var (i+1)) (.var 0) n) .star :=
    iterKind (d := .star :: d) (f := .var (i+1)) (x := .var 0)
      (shiftVarKind (q := .star) hi) (.var rfl) n
  have reduct : HasKind d (iterTy (.var i) x n) .star :=
    iterKind (d := d) (f := .var i) (x := x) hi hx n
  have reduct' : HasKind d
      (instantiate (iterTy (.var (i+1)) (.var 0) n) x) .star := by
    simpa [instantiate, iterSubst, Ty.subst, liftSub, upRen] using reduct
  have beta := Conv.beta (d := d) (j := .star) body hx reduct'
  simpa [powerAt, instantiate, Ty.subst] using beta

private theorem iterPowerConv {d : List Kind} (i r n : Nat) (x : Ty)
    (hi : HasKind d (.var i) unary) (hx : HasKind d x .star) :
    Conv d .star (iterTy (powerAt i r) x n) (iterTy (.var i) x (n*r)) := by
  induction n with
  | zero => simpa [iterTy] using (Conv.refl hx)
  | succ n ih =>
    have powerKind : HasKind d (powerAt i r) unary :=
      .abs (iterKind (d := .star :: d) (f := .var (i+1)) (x := .var 0)
        (shiftVarKind (q := .star) hi) (.var rfl) r)
    have iterKind' : HasKind d (iterTy (.var i) x (n*r)) .star :=
      iterKind (d := d) (f := .var i) (x := x) hi hx (n*r)
    have red := Conv.trans (Conv.app (Conv.refl powerKind) ih)
      (powerBeta (d := d) i r (iterTy (.var i) x (n*r)) hi iterKind')
    simpa [iterTy, Nat.succ_mul, iterAdd] using red

private theorem liftPowerConv {d : List Kind} (r n : Nat)
    (hf : HasKind d (.var 0) unary) :
    Conv d .star (liftAt (powerAt 0 r) n) (liftAt (.var 0) (n*r)) := by
  apply Conv.all
  apply Conv.arr
  · exact Conv.refl (.var rfl)
  have reduced := iterPowerConv (d := .star :: d) 1 r n (.var 0)
    (shiftVarKind (q := .star) hf) (.var rfl)
  simpa [powerAt, Ty.rename, upRen] using reduced

/-- Iterating at constructor kind multiplies the current exponent by n each time. -/
theorem numeralAtConstructors (m n : Nat) :
    HasType [] [] (numeral m) (.arr (stage 1 n) (stage 1 (n^m))) := by
  apply HasType.lam (stageKind 1 n)
  apply HasType.gen
  simp only [List.map_cons, List.map_nil, renameStage]
  apply HasType.lam (varLiftKind 1)
  let ctx := [liftAt (.var 0) 1, stage 1 n]
  have g : HasType [unary] ctx (.var 1) (stage 1 n) := .var rfl (stageKind 1 n)
  change HasType [unary] ctx (iterTerm (.var 1) (.var 0) m) (liftAt (.var 0) (n^m))
  induction m with
  | zero => exact .var rfl (varLiftKind 1)
  | succ j ih =>
    let e := n^j
    have point : HasKind [unary] (powerAt 0 e) unary := .abs (iterKind (.var rfl) (.var rfl) e)
    have cast : Conv [unary] .star
        (.arr (liftAt (powerAt 0 e) 1) (liftAt (powerAt 0 e) n))
        (.arr (liftAt (.var 0) e) (liftAt (.var 0) (n^(j+1)))) := by
      simpa [e, Nat.pow_succ, Nat.mul_comm] using
        Conv.arr (liftPowerConv (d := [unary]) e 1 (.var rfl))
          (liftPowerConv (d := [unary]) e n (.var rfl))
    have step := HasType.conv (instStage g point) cast (.arr (varLiftKind e) (varLiftKind (n^(j+1))))
    exact .app step ih

/-- A closed domain for the extra arguments introduced by K. -/
def domain : Ty := .all .star (.arr (.var 0) (.var 0))
def prepend : Ty := .abs .star (.arr domain (.var 0))
private theorem domainKind : HasKind d domain .star := .all (.arr (.var rfl) (.var rfl))

/-- Prepend n domain arrows. -/
def arrows (x : Ty) : Nat → Ty
  | 0 => x
  | n+1 => .arr domain (arrows x n)

private theorem prependKind {d : List Kind} :
    HasKind d (prepend.rename Nat.succ) unary := by
  simpa [prepend, domain, Ty.rename, upRen] using
    (HasKind.abs (d := d) (j := .star)
      (HasKind.arr (domainKind (d := .star :: d)) (.var rfl)))

private theorem arrowKind (hx : HasKind d x .star) (n : Nat) : HasKind d (arrows x n) .star := by
  induction n with
  | zero => exact hx
  | succ _ ih => exact .arr domainKind ih

private theorem prependConv {d : List Kind} (n : Nat)
    (hx : HasKind d (.var 0) .star) :
    Conv d .star (iterTy (prepend.rename Nat.succ) (.var 0) n) (arrows (.var 0) n) := by
  induction n with
  | zero => exact Conv.refl hx
  | succ n ih =>
    have argument : HasKind d (arrows (.var 0) n) .star := arrowKind hx n
    have reduct : HasKind d (.arr domain (arrows (.var 0) n)) .star :=
      .arr (domainKind (d := d)) (arrowKind hx n)
    have reduct' : HasKind d
        (instantiate (.arr domain (.var 0))
          (arrows (.var 0) n)) .star := by
      simpa [domain, instantiate, Ty.subst, liftSub, upRen] using reduct
    have beta := Conv.beta (d := d) (j := .star)
      (b := .arr domain (.var 0))
      (a := arrows (.var 0) n)
      (HasKind.arr (domainKind (d := .star :: d)) (.var rfl)) argument reduct'
    exact .trans (.app (Conv.refl (prependKind (d := d))) ih)
      (by simpa [prepend, domain, Ty.rename, upRen, instantiate, Ty.subst, liftSub,
        iterTy, arrows] using beta)

/-- Every literal pair of Church numerals applied to K has this first-order typing. -/
theorem numeralPairKTyping (m n : Nat) :
    HasType [] [] (.app (.app (numeral m) (numeral n)) Term.kestrel)
      (.all .star (.arr (.var 0) (arrows (.var 0) (n^m)))) := by
  have combined := HasType.app (numeralAtConstructors m n) (numeralStep n)
  have use := instStage combined (f := prepend) (.abs (.arr domainKind (.var rfl)))
  have k : HasType [] [] Term.kestrel (liftAt prepend 1) := by
    apply HasType.gen
    apply HasType.lam (.var rfl)
    apply HasType.conv (a := .arr domain (.var 0))
    · exact .lam domainKind (.var rfl (.var rfl))
    · exact .sym (prependConv (d := [Kind.star]) 1 (.var rfl))
    · exact .app (.abs (.arr domainKind (.var rfl))) (.var rfl)
  exact .conv (.app use k)
      (.all (.arr (Conv.refl (.var rfl))
        (prependConv (d := [Kind.star]) (n^m) (.var rfl))))
    (.all (.arr (.var rfl) (arrowKind (.var rfl) (n^m))))


/-- The concrete 2,2 family member remains available as the first-order control. -/
theorem twoTwoKTyping :
    HasType [] [] Term.twoTwoK (.all .star (.arr (.var 0) (arrows (.var 0) 4))) := numeralPairKTyping 2 2

end FrontierResearch.Problem5.F1.Q010
