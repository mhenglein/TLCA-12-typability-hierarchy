import FrontierResearch.Lowering.LiveRoles

/-! Choose one declaration for a lambda present before the last round.
The tests are on its developed body, before the caller's input is inserted. -/
namespace FrontierResearch.Lowering.LiveTypes
open Problem5 Problem5.Omega Subject SingleRedex FixedOperator NormalHead
open FreeHeadLowering (bottom)
open LiveRoles LiveRoles.Role

def yieldTy (z : Bool) (y : Ty) := if z then bottom else y

def slot (z : Bool) (x : Ty) (r : Role) (y : Ty) : Ty :=
  match r with
  | free => bottom
  | fixed => y
  | arrow => .arr x (yieldTy z y)

/-- Only a variable can be a marked function. -/
def call (z : Bool) (e : Nat → Role) (t : Nat → Ty) : Term → Ty
  | .var i => if e i = arrow then yieldTy z (t i) else bottom
  | _ => bottom

def Result (z : Bool) (e : Nat → Role) (t : Nat → Ty) (x : Ty) : Term → Ty → Prop
  | .var i, p => p = slot z x (e i) (t i)
  | .app f _, p => p = call z e t f
  | .lam _, _ => True

def raise (t : Nat → Ty) (i : Nat) := (t i).rename Nat.succ
def fresh (t : Nat → Ty) := add (.var 0 : Ty) (raise t)

def mark (z : Bool) (x : Ty) : Ty := .arr (x.rename Nat.succ) (yieldTy z (.var 0))

def Scheme (z : Bool) (e : Nat → Role) (t : Nat → Ty) (x : Ty) (c : Term) (p : Ty) :=
  (Good z (add fixed e) c ∧
    ∃ r, p = .all .star (.arr (.var 0) r) ∧
      Result z (add fixed e) (fresh t) (x.rename Nat.succ) c r) ∨
  (¬ Good z (add fixed e) c) ∧
    ((Good z (add arrow e) c ∧
      ∃ r, p = .all .star (.arr (mark z x) r) ∧
        Result z (add arrow e) (fresh t) (x.rename Nat.succ) c r) ∨
     (¬ Good z (add arrow e) c) ∧
      ∃ r, p = .arr bottom r ∧ Result z (add free e) (add bottom t) x c r)

def Fits (z : Bool) (e : Nat → Role) (t : Nat → Ty) (x : Ty) (n w : Term) (p : Ty) :=
  Result z e t x w p ∧ ∀ b c, n = .lam b → w = .lam c → Scheme z e t x c p

theorem not_arrow (z : Bool) (r : Role) : after z r ≠ arrow := by
  cases r <;> cases z <;> decide

theorem from_free (h : role z e m = free) (res : Result z e t x m p) : p = bottom := by
  cases m with
  | var i =>
    change p = slot z x (e i) (t i) at res
    rw [show e i = free from h] at res
    exact res
  | lam => contradiction
  | app f a =>
    change p = call z e t f at res
    cases f with
    | app | lam => exact res
    | var i =>
      rw [call] at res
      split at res
      · next hi =>
        change after z (e i) = free at h
        rw [hi] at h
        cases z <;> first | contradiction | exact res
      · exact res

private theorem lift_y (z : Bool) (y : Ty) (k : Nat → Nat) :
    yieldTy z (y.rename k) = (yieldTy z y).rename k := by cases z <;> rfl

private theorem lift_slot (z : Bool) (x y : Ty) (r : Role) (k : Nat → Nat) :
    slot z (x.rename k) r (y.rename k) = (slot z x r y).rename k := by
  cases r <;> cases z <;> rfl

private theorem lift_call (m : Term) (r k : Nat → Nat) (ee : ∀ i, f (r i) = e i)
    (et : ∀ i, s (r i) = (t i : Ty).rename k) :
    call z f s (rename r m) = (call z e t m).rename k := by
  cases m with
  | app | lam => rfl
  | var i =>
    simp only [rename,call,ee,et]
    split
    · exact lift_y ..
    · rfl

private theorem move_result (h : Result z e t x w p) (r k : Nat → Nat)
    (ee : ∀ i, f (r i) = e i) (et : ∀ i, s (r i) = (t i).rename k) :
    Result z f s (x.rename k) (rename r w) (p.rename k) := by
  cases w with
  | lam => trivial
  | app m a =>
    change p = call z e t m at h
    exact (congrArg (Ty.rename k) h).trans (lift_call m r k ee et).symm
  | var i =>
    change p = slot z x (e i) (t i) at h
    simp only [Result,rename,h,ee,et,lift_slot]

private theorem commute (k : Nat → Nat) (x : Ty) :
    (x.rename Nat.succ).rename (upRen k) = (x.rename k).rename Nat.succ := by
  rw [ConversionCore.tyRR,ConversionCore.tyRR]; rfl

private theorem lift_mark (z : Bool) (x : Ty) (k : Nat → Nat) :
    (mark z x).rename (upRen k) = mark z (x.rename k) := by
  simp only [mark,Ty.rename,commute]
  cases z <;> rfl

private theorem move_scheme (h : Scheme z e t x c p) (r k : Nat → Nat)
    (ee : ∀ i, f (r i) = e i) (et : ∀ i, s (r i) = (t i).rename k) :
    Scheme z f s (x.rename k) (rename (upRen r) c) (p.rename k) := by
  have er (a : Role) : ∀ i, add a f (upRen r i) = add a e i := by
    rintro (_|j); rfl; exact ee j
  have ok (a : Role) := (rename_role (z := z) c (upRen r) (er a)).2
  have es : ∀ i, fresh s (upRen r i) = (fresh t i).rename (upRen k) := by
    rintro (_|j)
    · rfl
    · simp only [fresh,upRen,add,raise,et,commute]
  rcases h with ⟨good,a,rfl,res⟩|⟨no,⟨good,a,rfl,res⟩|⟨stop,a,rfl,res⟩⟩
  · refine .inl ⟨(ok _).mpr good,_,rfl,?_⟩
    rw [← commute]
    exact move_result res _ _ (er _) es
  · refine .inr ⟨fun yes => no ((ok _).mp yes),.inl ⟨(ok _).mpr good,a.rename (upRen k),?_,?_⟩⟩
    · simp only [Ty.rename,lift_mark]
    · rw [← commute]
      exact move_result res _ _ (er _) es
  · refine .inr ⟨fun yes => no ((ok _).mp yes),.inr ⟨fun yes => stop ((ok _).mp yes),_,rfl,?_⟩⟩
    exact move_result res _ _ (er _) (s := add bottom s) (by rintro (_|j); rfl; exact et j)

theorem move (h : Fits z e t x n w p) (r k : Nat → Nat)
    (ee : ∀ i, f (r i) = e i) (et : ∀ i, s (r i) = (t i).rename k) :
    Fits z f s (x.rename k) (rename r n) (rename r w) (p.rename k) := by
  refine ⟨move_result h.1 r k ee et,?_⟩
  intro b c hn hw
  cases n <;> cases hn
  cases w <;> cases hw
  exact move_scheme (h.2 _ _ rfl rfl) r k ee et

end FrontierResearch.Lowering.LiveTypes
