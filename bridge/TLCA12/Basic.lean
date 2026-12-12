import FrontierResearch.Problem5.Omega
import FomegaCollapse.Source

/-! The same indices and binders in two presentations of Curry-style Fω.
An intrinsic constructor carries a kind in its Lean type. Reading it forgets
this index, but retains every annotation in the repository's raw syntax. -/
namespace TLCA12
open FrontierResearch.Problem5 FrontierResearch.Problem5.Omega
open FomegaCollapse (KVar KRen KSub Con OCtx)

def encodeTerm : Term → FomegaCollapse.Tm
  | .var i => .var i
  | .lam t => .lam (encodeTerm t)
  | .app f x => .ap (encodeTerm f) (encodeTerm x)

def readTerm : FomegaCollapse.Tm → Term
  | .var i => .var i
  | .lam t => .lam (readTerm t)
  | .ap f x => .app (readTerm f) (readTerm x)

theorem read_encode (m : Term) : readTerm (encodeTerm m) = m := by
  induction m <;> simp_all [readTerm, encodeTerm]

def encodeKind : Kind → FomegaCollapse.Kind
  | .star => .star
  | .arr a b => .arr (encodeKind a) (encodeKind b)

def readKind : FomegaCollapse.Kind → Kind
  | .star => .star
  | .arr a b => .arr (readKind a) (readKind b)

theorem read_encodeKind (k : Kind) : readKind (encodeKind k) = k := by
  induction k <;> simp_all [readKind, encodeKind]

theorem encode_readKind (k : FomegaCollapse.Kind) : encodeKind (readKind k) = k := by
  induction k <;> simp_all [readKind, encodeKind]

variable {V W : List FomegaCollapse.Kind} {j k : FomegaCollapse.Kind}

def idx : {V : List FomegaCollapse.Kind} → {k : FomegaCollapse.Kind} → KVar V k → Nat
  | _, _, .top => 0
  | _, _, .old x => idx x + 1

theorem idx_lookup (x : KVar V k) : (V.map readKind)[idx x]? = some (readKind k) := by
  induction x with
  | top => rfl
  | old _ ih => exact ih

def read : {V : List FomegaCollapse.Kind} → {k : FomegaCollapse.Kind} → Con V k → Ty
  | _, _, .var x => .var (idx x)
  | _, _, .ap f x => .app (read f) (read x)
  | _, .arr j _, .lam a => .abs (readKind j) (read a)
  | _, _, .arr a b => .arr (read a) (read b)
  | _, _, .all j a => .all (readKind j) (read a)

private theorem liftRen (f : KRen V W) (r : Nat → Nat)
    (h : ∀ ⦃k⦄ (x : KVar V k), idx (f x) = r (idx x)) (i : FomegaCollapse.Kind) :
    ∀ ⦃k⦄ (x : KVar (i :: V) k), idx (KRen.lift f i x) = upRen r (idx x) := by
  intro k x
  cases x with
  | top => rfl
  | old y => exact congrArg Nat.succ (h y)

theorem readRen (a : Con V k) (f : KRen V W) (r : Nat → Nat)
    (h : ∀ ⦃i⦄ (x : KVar V i), idx (f x) = r (idx x)) :
    read (a.ren f) = (read a).rename r := by
  induction a generalizing W r with
  | var x => exact congrArg Ty.var (h x)
  | ap _ _ ih jh => exact congr (congrArg Ty.app (ih f r h)) (jh f r h)
  | lam _ ih => exact congrArg (Ty.abs _) (ih _ _ (liftRen f r h _))
  | arr _ _ ih jh => exact congr (congrArg Ty.arr (ih f r h)) (jh f r h)
  | all _ _ ih => exact congrArg (Ty.all _) (ih _ _ (liftRen f r h _))

theorem readWK (Γ : OCtx V) (j : FomegaCollapse.Kind) :
    (OCtx.wk Γ j).map read = (Γ.map read).map (Ty.rename Nat.succ) := by
  simp only [OCtx.wk, List.map_map]
  exact congrArg (fun f => Γ.map f) (funext fun a => readRen a KRen.wk Nat.succ (by intros; rfl))

private theorem liftSubRead (f : KSub V W) (s : Nat → Ty)
    (h : ∀ ⦃k⦄ (x : KVar V k), read (f x) = s (idx x)) (i : FomegaCollapse.Kind) :
    ∀ ⦃k⦄ (x : KVar (i :: V) k), read (KSub.lift f i x) = liftSub s (idx x) := by
  intro k x
  cases x with
  | top => rfl
  | old y =>
    exact (readRen (f y) (W := i :: _) KRen.wk Nat.succ (by intros; rfl)).trans
      (congrArg (Ty.rename Nat.succ) (h y))

theorem readSub (a : Con V k) (f : KSub V W) (s : Nat → Ty)
    (h : ∀ ⦃i⦄ (x : KVar V i), read (f x) = s (idx x)) :
    read (a.sub f) = (read a).subst s := by
  induction a generalizing W s with
  | var x => exact h x
  | ap _ _ ih jh => exact congr (congrArg Ty.app (ih f s h)) (jh f s h)
  | lam _ ih => exact congrArg (Ty.abs _) (ih _ _ (liftSubRead f s h _))
  | arr _ _ ih jh => exact congr (congrArg Ty.arr (ih f s h)) (jh f s h)
  | all _ _ ih => exact congrArg (Ty.all _) (ih _ _ (liftSubRead f s h _))

theorem readOpen (a : Con (j :: V) k) (b : Con V j) :
    read (a.openAt b) = instantiate (read a) (read b) := by
  unfold Con.openAt instantiate
  apply readSub
  intro i x
  cases x <;> rfl

theorem readConv {a b : Con V k} (h : Con.Conv a b) : Conv (read a) (read b) := by
  induction h with
  | refl => exact .refl
  | symm _ ih => exact .sym ih
  | trans _ _ ih jh => exact .trans ih jh
  | ap _ _ ih jh => exact .app ih jh
  | lam _ ih => exact .abs ih
  | arr _ _ ih jh => exact .arr ih jh
  | all _ ih => exact .all ih
  | beta => rw [readOpen]; exact .beta

end TLCA12
