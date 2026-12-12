import FrontierResearch.Lowering.LiveSelf

/-! An endpoint can use variables at ⊥, at a protected type, or at an
arrow with a common input. In flat mode the arrow returns ⊥. -/
namespace FrontierResearch.Lowering.LiveRoles
open Problem5 Subject SingleRedex FixedOperator NormalHead

inductive Role where
  | free
  | fixed
  | arrow
  deriving DecidableEq
open Role

def add (a : α) (e : Nat → α) : Nat → α
  | 0 => a
  | i+1 => e i

def after (flat : Bool) : Role → Role
  | arrow => if flat then free else fixed
  | _ => free

def role (flat : Bool) (e : Nat → Role) : Term → Role
  | .var i => e i
  | .lam _ => fixed
  | .app f _ => after flat (role flat e f)

def Can (u v : Role) := u = free ∨ (u = arrow ∧ v = free)

def Good (flat : Bool) (e : Nat → Role) : Term → Prop
  | .var _ => True
  | .lam b => Good flat (add free e) b
  | .app f a => Good flat e f ∧ Good flat e a ∧ Can (role flat e f) (role flat e a)

theorem normal (ok : Good z e m) : redexes m = 0 := by
  induction m generalizing e with
  | var => rfl
  | lam _ ih => exact ih (e := add free e) ok
  | app f a l r =>
    obtain ⟨ofn,oa,use⟩ := ok
    unfold redexes
    rw [l ofn,r oa]
    cases f with
    | var | app => rfl
    | lam => simp [Can,role] at use

theorem rename_role (m : Term) (r : Nat → Nat) (eq : ∀ i, e (r i) = (v i : Role)) :
    role z e (rename r m) = role z v m ∧ (Good z e (rename r m) ↔ Good z v m) := by
  induction m generalizing e v r with
  | var i => exact ⟨eq i,Iff.rfl⟩
  | lam m ih =>
    exact ⟨rfl,(ih (upRen r) (v := add free v) (e := add free e)
      (by rintro (_|j); rfl; exact eq j)).2⟩
  | app f a l h =>
    obtain ⟨ef,ff⟩ := l r eq
    obtain ⟨ea,fa⟩ := h r eq
    simp only [rename,role,Good,ef,ff,ea,fa,and_self]

private theorem relax (m : Term) (ok : Good z e m) (sub : ∀ i, v i = e i ∨ v i = free) :
    Good z v m ∧ (role z v m = role z e m ∨ role z v m = free) := by
  induction m generalizing e v with
  | var i => exact ⟨trivial,sub i⟩
  | lam m ih =>
    exact ⟨(ih (v := add free v) (e := add free e) ok
      (by rintro (_|i); exact .inl rfl; exact sub i)).1,.inl rfl⟩
  | app f a l h =>
    obtain ⟨ofn,oa,use⟩ := ok
    obtain ⟨gf,rf⟩ := l ofn sub
    obtain ⟨ga,ra⟩ := h oa sub
    refine ⟨⟨gf,ga,?_⟩,?_⟩
    · unfold Can at *
      grind
    · rcases rf with eq|eq
      · exact .inl (congrArg (after z) eq)
      · rw [role,eq]; exact .inr rfl

theorem subst_role (m : Term) (s : Nat → Term)
    (eq : ∀ i, role z e (s i) = v i) (ok : Good z e (subst s m)) :
    role z e (subst s m) = role z v m ∧ Good z v m ∧
      ∀ i, 0 < occurrences i m → Good z e (s i) := by
  induction m generalizing s e v with
  | var j =>
    refine ⟨eq j,trivial,?_⟩
    intro i pos
    by_cases h : i = j
    · subst i; exact ok
    simp [occurrences,h] at pos
  | app f a l h =>
    obtain ⟨ofn,oa,can⟩ := ok
    obtain ⟨ef,ff,sf⟩ := l s eq ofn
    obtain ⟨ea,fa,sa⟩ := h s eq oa
    rw [ef,ea] at can
    refine ⟨congrArg (after z) ef,⟨ff,fa,can⟩,?_⟩
    intro i pos
    change 0 < occurrences i f + occurrences i a at pos
    by_cases yes : 0 < occurrences i f
    · exact sf i yes
    · exact sa i (by omega)
  | lam b ih =>
    have shift := fun j => rename_role (z := z) (s j) Nat.succ
      (e := add free e) (v := e) (fun _ => rfl)
    have agree : ∀ i, role z (add free e) (lift s i) = add free v i := by
      rintro (_|i)
      · rfl
      · exact (shift i).1.trans (eq i)
    obtain ⟨_,fb,sb⟩ := ih (lift s) agree ok
    exact ⟨rfl,fb,fun i pos => (shift i).2.mp (sb (i+1) pos)⟩

theorem beta (ok : Good z e (inst b a)) (used : 0 < occurrences 0 b) :
    Good z e (.lam b) ∧ Good z e a ∧ Good z (add (role z e a) e) b := by
  have h := subst_role b (one a) (v := add (role z e a) e) (by rintro (_|i) <;> rfl) ok
  exact ⟨(relax b h.2.1 (v := add free e)
    (by rintro (_|i); exact .inr rfl; exact .inl rfl)).1,h.2.2 0 used,h.2.1⟩

def Safe (z : Bool) (e : Nat → Role) (m : Term) :=
  ∃ w, Develop m w ∧ Good z e w

/-- A one-round finish of a whole application also finishes its parts,
even if the application itself was contracted. -/
theorem parts (h : Safe z e (.app f a)) : Safe z e f ∧ Safe z e a := by
  obtain ⟨w,d,ok⟩ := h
  cases d with
  | app l r =>
    obtain ⟨hl,hr,_⟩ := ok
    exact ⟨⟨_,l,hl⟩,⟨_,r,hr⟩⟩
  | beta l r use =>
    obtain ⟨hl,hr,_⟩ := beta ok use
    exact ⟨⟨_,.lam l,hl⟩,⟨_,r,hr⟩⟩

private theorem back (h : Safe z (add free e) (rename Nat.succ m)) : Safe z e m := by
  obtain ⟨w,d,ok⟩ := h
  have down := RoundPairTyping.dev_rename d Nat.pred
  have cancel : rename Nat.pred (rename Nat.succ m) = m := by
    rw [← VariableSpine.subst_vars _ Nat.pred,TermCandidates.subst_rename]
    exact (VariableSpine.subst_vars m id).trans (rename_id m)
  rw [cancel] at down
  have up := RoundPairTyping.dev_rename down Nat.succ
  have nf : redexes (rename Nat.succ (rename Nat.pred w)) = 0 := by
    simpa only [VariableSpine.redexes_rename] using normal ok
  have eq := Option.some.inj ((normalDevelopment_complete up nf).symm.trans
    (normalDevelopment_complete d (normal ok)))
  refine ⟨_,down,?_⟩
  exact (rename_role (z := z) (rename Nat.pred w) Nat.succ
    (e := add free e) (v := e) (fun _ => rfl)).2.mp (by rwa [eq])

/-- Every used image of a substitution can finish with the same roles. -/
theorem support (m : Term) (s : Nat → Term) (h : Safe z e (subst s m))
    (pos : 0 < occurrences i m) : Safe z e (s i) := by
  induction m generalizing i e s with
  | var j =>
    by_cases eq : i = j
    · subst i; exact h
    simp [occurrences,eq] at pos
  | lam b ih =>
    obtain ⟨w,d,ok⟩ := h
    change Develop (.lam (subst (lift s) b)) w at d
    cases d with
    | lam l => exact back (ih (lift s) (e := add free e) (i := i+1) ⟨_,l,ok⟩ pos)
  | app f a l r =>
    have h' := parts (f := subst s f) (a := subst s a) h
    change 0 < occurrences i f + occurrences i a at pos
    by_cases yes : 0 < occurrences i f
    · exact l s h'.1 yes
    · exact r s h'.2 (by omega)

end FrontierResearch.Lowering.LiveRoles
