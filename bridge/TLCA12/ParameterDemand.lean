import TLCA12.ParameterEnvironments

/-! A pending argument of low order is already ready. All pending
arguments have their own supply or remain neutral at zero. -/
namespace TLCA12.Offset.Pattern.Parameter.Third
open TLCA12.Cost FomegaCollapse Spine Scheme SpanTest Raw
variable {K V W : List Kind} {i j k : Kind} {s t : KSub K K} {D : List (Ty K)}
variable {M N : Nat}

inductive Calls (K : List Kind) (j : Kind) : Kind → Type where
  | nil : Calls K j j
  | push {i k : Kind} : Source K i → Calls K j k → Calls K j (.arr i k)

namespace Calls

def args : {i : Kind} → Calls K j i → Args K j i
  | _, .nil => .nil
  | _, .push x q => .push x.ref q.args

def Valid (s t : KSub K K) (M : Nat) : {i : Kind} → Calls K j i → Prop
  | _, .nil => True
  | _, .push x q => Sound s t M x ∧ Basic s t x ∧ Valid s t M q

inductive Match (D : List (Ty K)) (j : Kind) :
    {i : Kind} → Args K j i → Calls K j i → Prop where
  | nil : Match D j .nil .nil
  | push {i k : Kind} {a : Con K i} {x : Source K i} {p : Args K j k} {q : Calls K j k} :
    x.accepts D a → Match D j p q → Match D j (.push a p) (.push x q)

variable {q : Calls K j i} {p : Args K j i}

theorem Valid.raise (h : Valid s t M q) (l : M ≤ N) : Valid s t N q := by
  induction q with
  | nil => trivial
  | push x q ih => exact ⟨h.1.raise l,h.2.1,ih h.2.2⟩

theorem Match.link {a b : Con K i} (h : Match D j p q) (v : Valid s t M q)
    (w : Link s t D a b) : Link s t D (p.run a) (q.args.run b) := by
  induction h with
  | nil => exact w
  | push u _ ih => exact ih v.2.2 (w.ap (v.1.link u))

theorem Match.ready (h : Match D j p q) (v : Valid s t M q) (l : i.order ≤ 2) :
    Args.Match s t D j p q.args := by
  induction h with
  | nil => exact .nil
  | @push i k a x p q u _ ih =>
    have b : i.order ≤ 1 := Nat.le_of_succ_le_succ (Nat.max_le.mp l).1
    exact .push (v.1.link u) (v.2.1 b u) (ih v.2.2 (Nat.max_le.mp l).2)

def ofArgs (s t : KSub K K) : {i : Kind} → Args K j i → Calls K j i
  | _, .nil => .nil
  | _, .push b q => .push (plain s t b) (ofArgs s t q)

theorem ofArgs_valid (s t : KSub K K) (M : Nat) (q : Args K j i) (l : i.order ≤ 2) :
    Valid s t M (ofArgs s t q) := by
  induction q with
  | nil => trivial
  | @push i k b q ih =>
    have u : i.order ≤ 1 := Nat.le_of_succ_le_succ (Nat.max_le.mp l).1
    exact ⟨plain_sound s t M b (Nat.le_trans u (by decide)),plain_basic s t b,
      ih (Nat.max_le.mp l).2⟩

theorem ofArgs_match {r : Args K j i} (h : Args.Match s t D j p r) :
    Match D j p (ofArgs s t r) := by
  induction h with
  | nil => exact .nil
  | push l u _ ih => exact .push ⟨l,u⟩ ih

end Calls

end TLCA12.Offset.Pattern.Parameter.Third
