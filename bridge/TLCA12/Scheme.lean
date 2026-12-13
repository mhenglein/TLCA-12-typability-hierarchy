import TLCA12.SchemePrefix

/-!
A receiver with several calls checks whether one type supports a
finite family of programs at independent instances of that type.
Inversion adapts Xuyang Peng's extraction of two calls and one tail.
-/
namespace TLCA12.Scheme
open FomegaCollapse

variable {r : Nat} {V : List Kind} {P R A : Con V .star} {Γ : OCtx V}
  {m t : Tm}

inductive Item where
  | step (m : Tm)
  | test (m : Tm)

/-- The substitution acts on the result alone. -/
def Step (r : Nat) {V} (P : Con V .star) (m : Tm) :=
  ∃ s : KSub V V, KSub.Fits r s ∧ Ranked r [P] m (P.sub s)

def Demand (r : Nat) {V} (P : Con V .star) : Item → Prop
  | .step x => Step r P x
  | .test x => ∃ B, Ranked r [P] x B

def Solution (r : Nat) (xs : List Item) :=
  ∃ (V : List Kind) (P : Con V .star), Bounded r V ∧ P.Fits r ∧ ∀ x ∈ xs, Demand r P x

/-- Reserve index 1 for the receiver. No scope assumption on the input. -/
def skip : Nat → Nat
  | 0 => 0
  | i+1 => i+2

def send (m : Tm) := Tm.ap (.var 1) (m.ren skip)

def arg : Item → Tm
  | .step m => send m
  | .test t => t.ren skip

def feed : Tm → List Item → Tm
  | f, [] => f
  | f, x::xs => feed (.ap f (arg x)) xs

def term (m : Tm) (xs : List Item) : Tm := .lam (.lam (feed (send m) xs))

def bot (V : List Kind) : Con V .star := .all .star (.var .top)

theorem botFits : (bot V).Fits r := ⟨Nat.zero_le _,Nat.zero_le _⟩

def receiver {V} (P : Con V .star) := close (.arr P (bot V))

private theorem insert (R : Con V .star) (h : Ranked r [P] t A) :
    Ranked r [P,R] (t.ren skip) A := by
  refine h.rename skip ?_
  intro i B hi
  cases i with
  | zero => exact hi
  | succ i => simp at hi

private theorem remove (h : Ranked r [P,R] (t.ren skip) A) : Ranked r [P] t A := by
  refine Ranked.unrename skip h ?_
  intro i B hi
  cases i with
  | zero => exact hi
  | succ i => simp [skip] at hi

private def Raised {V} (P : Con V .star) := (receiver P).ren (fromEmpty V)

theorem call (v : Bounded r V) (p : P.Fits r) (d : Step r P m) :
    Ranked r [P,Raised P] (send m) (bot V) := by
  obtain ⟨s,hs,h⟩ := d
  have ok : (Raised P).Fits r := (close_fits v (A := .arr P (bot V)) ⟨p,botFits⟩).ren _
  have z : Ranked r [P,Raised P] (.var 1) (Raised P) := .var rfl ok
  have f := eliminate (P := .arr P (bot V)) v z s hs
  exact .ap f (insert _ h)

private theorem forward (v : Bounded r V) (p : P.Fits r) (xs : List Item)
    (ok : ∀ x ∈ xs, Demand r P x) (h : Ranked r [P,Raised P] t (bot V)) :
    Ranked r [P,Raised P] (feed t xs) (bot V) := by
  induction xs generalizing t with
  | nil => exact h
  | cons x xs ih =>
    have a : ∃ A, Ranked r [P,Raised P] (arg x) A := by
      have q := ok x List.mem_cons_self
      cases x with
      | step m => exact ⟨_,call v p q⟩
      | test m =>
        obtain ⟨B,b⟩ := q
        exact ⟨B,insert _ b⟩
    obtain ⟨A,ha⟩ := a
    have use : Ranked r [P,Raised P] t (.arr A (bot V)) :=
      .inst _ h ⟨ha.fits,botFits⟩
    exact ih (fun y hy => ok y (List.mem_cons_of_mem _ hy)) (.ap use ha)

/-- Every solution admits a specific closed endomorphism type. -/
theorem pack (v : Bounded r V) (p : P.Fits r) {xs : List Item}
    (ok : ∀ x ∈ Item.step m :: xs, Demand r P x) :
    Ranked r [] (term m xs) (.arr (receiver P) (receiver P)) := by
  have h := forward v p xs (fun y hy => ok y (List.mem_cons_of_mem _ hy))
    (call v p (m := m) (ok _ List.mem_cons_self))
  exact .lam (introduce (A := .arr P (bot V)) v (.lam h p)) (close_fits v ⟨p,botFits⟩)

theorem recover (d : Ranked.Domain r P R) (p : P.Fits r)
    (h : Ranked r [P,R] (send m) A) : Step r P m := by
  obtain ⟨s,hs,hx⟩ := h.arg (i := 1) rfl d p
  exact ⟨s,hs,remove hx⟩

private theorem backward (d : Ranked.Domain r P R) (p : P.Fits r) (xs : List Item)
    (h : Ranked r [P,R] (feed t xs) A) :
    (∃ B, Ranked r [P,R] t B) ∧ ∀ x ∈ xs, Demand r P x := by
  induction xs generalizing t with
  | nil => exact ⟨⟨A,h⟩,by simp⟩
  | cons x xs ih =>
    obtain ⟨⟨_,ht⟩,rest⟩ := ih (t := .ap t (arg x)) h
    obtain ⟨B,C,hf,hx⟩ := ht.inv_ap
    refine ⟨⟨_,hf⟩,List.forall_mem_cons.mpr ⟨?_,rest⟩⟩
    cases x with
    | step n => exact recover d p hx
    | test n => exact ⟨B,remove hx⟩

theorem unpack {xs : List Item} (h : EndAt r (term m xs)) :
    Solution r (.step m :: xs) := by
  obtain ⟨A,h⟩ := ambient h
  obtain ⟨W,ρ,P,_,v,p,d,b⟩ := opening h.inv_lam.body (by simp [Bounded])
  obtain ⟨⟨_,hf⟩,rest⟩ := backward (d.ren ρ) p xs (t := send m) b
  exact ⟨W,P,v,p,List.forall_mem_cons.mpr ⟨recover (d.ren ρ) p hf,rest⟩⟩

theorem iff_solution (r : Nat) (m : Tm) (xs : List Item) :
    EndAt r (term m xs) ↔ Solution r (.step m :: xs) := by
  refine ⟨unpack,?_⟩
  rintro ⟨V,P,v,p,h⟩
  exact ⟨[],_,pack v p h⟩

theorem identity (hp : P.Fits r) : Step r P (.var 0) :=
  ⟨KSub.identity,fun ⦃_⦄ _ h => h,by rw [Con.sub_id]; exact .var rfl hp⟩

/-- The extra step x makes the empty list and test-only lists legal too. -/
theorem compile (r : Nat) (xs : List Item) :
    EndAt r (term (.var 0) xs) ↔ Solution r xs := by
  rw [iff_solution]
  simp only [Solution,List.forall_mem_cons]
  constructor
  · rintro ⟨V,P,v,p,_,h⟩
    exact ⟨V,P,v,p,h⟩
  · rintro ⟨V,P,v,p,h⟩
    exact ⟨V,P,v,p,identity p,h⟩

end TLCA12.Scheme
