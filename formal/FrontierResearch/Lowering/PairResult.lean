import FrontierResearch.Lowering.PairType

/-! A parameter for the final neutral result. For a called parameter
the input declaration remains ⊥ even when its result is selected at Z. -/
namespace FrontierResearch.Lowering.PairResult
open Problem5 Problem5.Omega Subject SingleRedex FixedOperator
open FreeHeadLowering (bottom)
open UniformArrowOperand (calls)
open RoundPairTyping (fresh extendTypes Head)
open PairType (ren_calls protected_calls rename_id_ty)

def code (e : Nat → Ty) (z : Ty) : Term → Ty
  | .var i => e i
  | .app _ _ => z
  | .lam c =>
    if calls 0 c then .arr bottom (code (extendTypes z e) z c)
    else .all .star (.arr (.var 0) (code (fresh e) (z.rename Nat.succ) c))

theorem rename_code (m : Term) (z : Ty) (r t : Nat → Nat)
    (agree : ∀ i, e (r i) = (v i : Ty).rename t) :
    code e (z.rename t) (rename r m) = (code v z m).rename t := by
  induction m generalizing e v z r t with
  | var j => exact agree j
  | app => rfl
  | lam c ih =>
    have hit : calls 0 (rename (upRen r) c) = true ↔ calls 0 c = true := by
      rw [ren_calls]
      constructor
      · rintro ⟨_|j,_,h⟩
        · exact h
        · contradiction
      · exact fun h => ⟨0,rfl,h⟩
    simp only [rename,code,hit]
    split
    · exact congrArg (Ty.arr bottom) (ih (e := extendTypes (z.rename t) e) (v := extendTypes z v)
        z (upRen r) t (by rintro (_|j); rfl; exact agree j))
    · apply congrArg (fun p => Ty.all .star (.arr (.var 0) p))
      have eq : (z.rename t).rename Nat.succ = (z.rename Nat.succ).rename (upRen t) := by
        rw [ConversionCore.tyRR,ConversionCore.tyRR]; rfl
      rw [eq]
      apply ih (v := fresh v) (e := fresh e) (z.rename Nat.succ) (upRen r) (upRen t)
      rintro (_|j)
      · rfl
      · change Ty.rename Nat.succ (e (r j)) = Ty.rename (upRen t) (Ty.rename Nat.succ (v j))
        rw [agree,ConversionCore.tyRR,ConversionCore.tyRR]
        rfl

theorem subst_code (m : Term) (z : Ty) (s : Nat → Term) (t : Nat → Ty)
    (agree : ∀ i, code e (z.subst t) (s i) = (v i : Ty).subst t) :
    code e (z.subst t) (subst s m) = (code v z m).subst t := by
  induction m generalizing e v z s t with
  | var j => exact agree j
  | app => rfl
  | lam c ih =>
    simp only [subst,code,protected_calls]
    split
    · apply congrArg (Ty.arr bottom)
      apply ih (v := extendTypes z v) (e := extendTypes (z.subst t) e) z (lift s) t
      rintro (_|j)
      · rfl
      · have shift := rename_code (s j) (z.subst t) Nat.succ id (v := e) (e := extendTypes (z.subst t) e)
          (by intro i; exact (rename_id_ty _).symm)
        simp only [rename_id_ty] at shift
        exact shift.trans (agree j)
    · apply congrArg (fun p => Ty.all .star (.arr (.var 0) p))
      have eq : (z.subst t).rename Nat.succ = (z.rename Nat.succ).subst (liftSub t) := by
        rw [ConversionCore.tyRS,ConversionCore.tySR]; rfl
      rw [eq]
      apply ih (v := fresh v) (e := fresh e) (z.rename Nat.succ) (lift s) (liftSub t)
      rintro (_|j)
      · rfl
      · have shift := rename_code (s j) (z.subst t) Nat.succ Nat.succ (v := e) (e := fresh e) (fun i => rfl)
        rw [←eq]
        change code (fresh e) ((z.subst t).rename Nat.succ) (rename Nat.succ (s j)) =
          Ty.subst (liftSub t) (Ty.rename Nat.succ (v j))
        rw [shift,agree,ConversionCore.tyRS,ConversionCore.tySR]
        rfl


def slots (e : Nat → Ty) (z : Ty) : Nat → Ty :=
  fun i => if e i = bottom then z else e i

abbrev result (e : Nat → Ty) (z : Ty) := code (slots e z) z

def raised (e : Nat → Ty) (i : Nat) := (e i).rename Nat.succ

def scheme (e : Nat → Ty) (m : Term) :=
  Ty.all .star (result (raised e) (.var 0) m)

theorem raised_eq (a : Ty) : a.rename Nat.succ = bottom ↔ a = bottom := by
  constructor
  · intro eq
    have drop : instantiate (a.rename Nat.succ) bottom = a := by
      unfold instantiate
      rw [ConversionCore.tySR]
      exact ConversionCore.tyIdentity _
    rw [← drop,eq]
    rfl
  · rintro rfl; rfl

theorem bind (e : Nat → Ty) (z : Ty) :
    slots (extendTypes bottom e) z = extendTypes z (slots e z) := by
  funext i
  cases i with
  | zero => simp [slots,extendTypes]
  | succ j => rfl

theorem protect (e : Nat → Ty) (z : Ty) :
    slots (fresh e) (z.rename Nat.succ) = fresh (slots e z) := by
  funext i
  cases i with
  | zero => simp [slots,fresh,extendTypes,bottom]
  | succ j => by_cases h : e j = bottom <;> simp [slots,fresh,extendTypes,raised_eq,h]

theorem specialize (m : Term) (e : Nat → Ty) (z : Ty) :
    result e z m = instantiate (result (raised e) (.var 0) m) z := by
  let sub : Nat → Ty := fun | 0 => z | i+1 => .var i
  have eq : subst Term.var m = m := (VariableSpine.subst_vars m id).trans (rename_id _)
  have agree : ∀ i, code (slots e z) z (Term.var i) = (slots (raised e) (.var 0) i).subst sub := by
    intro i
    simp only [code,slots,raised,raised_eq]
    split
    · rfl
    · rw [ConversionCore.tySR]
      exact (ConversionCore.tyIdentity _).symm
  have mapped := subst_code m (.var 0) Term.var sub (e := slots e z)
    (v := slots (raised e) (.var 0)) agree
  rw [eq] at mapped
  exact mapped

theorem move (m : Term) (r t : Nat → Nat) (agree : ∀ i, f (r i) = (e i : Ty).rename t)
    (reflect : ∀ a : Ty, a.rename t = bottom ↔ a = bottom) :
    scheme f (rename r m) = (scheme e m).rename t := by
  apply congrArg (Ty.all .star)
  apply rename_code m (.var 0) r (upRen t) (v := slots (raised e) (.var 0))
    (e := slots (raised f) (.var 0))
  intro i
  simp only [slots,raised,raised_eq,agree,reflect]
  split
  · rfl
  · rw [ConversionCore.tyRR,ConversionCore.tyRR]
    rfl

theorem head (ok : Head e a) (z : Ty) : result e z a = z := by
  cases a with
  | var i =>
    change e i = bottom at ok
    simp [result,code,slots,ok]
  | app => rfl
  | lam => contradiction

theorem active (ok : Head e a) (z : Ty) :
    result e z (inst b a) = code (extendTypes z (slots e z)) z b := by
  have eq := subst_code b z (one a) Ty.var (v := extendTypes z (slots e z))
    (e := slots e z)
  simp only [ConversionCore.tyIdentity] at eq
  apply eq
  rintro (_|i)
  · exact head ok z
  · rfl

theorem passive (a b : Term) (e : Nat → Ty) (z : Ty) :
    result e z (inst b a) =
      instantiate (code (fresh (slots e z)) (z.rename Nat.succ) b) (result e z a) := by
  let sub : Nat → Ty := fun | 0 => result e z a | i+1 => .var i
  have drop (p : Ty) : (p.rename Nat.succ).subst sub = p := by
    rw [ConversionCore.tySR]
    exact ConversionCore.tyIdentity p
  have eq := subst_code b (z.rename Nat.succ) (one a) sub (v := fresh (slots e z))
    (e := slots e z)
  rw [drop] at eq
  apply eq
  rintro (_|i)
  · rfl
  · exact (drop _).symm

end FrontierResearch.Lowering.PairResult
