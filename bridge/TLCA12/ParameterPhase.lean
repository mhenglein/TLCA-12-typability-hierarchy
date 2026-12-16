import TLCA12.ParameterCells

/-! Two commuting actions at half speed. A pair of bits records
whether each old step should occur on the next operation. -/
namespace TLCA12.Offset.Pattern.Parameter.Arity
open FomegaCollapse Scheme SpanTest Mismatch
variable {V W Z K : List Kind} {i j k : Kind} {r n : Nat}

namespace Table
variable (T : Table r i j) {s t : KSub [i] [i]}

def read (l m : Bool) : KSub [i] [j] :=
  only ((T.get l m).run (.var .top))

theorem read_ok (h : j.order ≤ r) (l m : Bool) : KSub.Fits r (T.read l m) :=
  only_ok ((T.get l m).ok h)

def phase (s : KSub [i] [i]) (b : Bool) : KSub [i] [i] :=
  if b then s else KSub.identity

def first (s : KSub [i] [i]) : Con [j] j :=
  T.write (fun l m => (phase s l .top).sub (T.read (!l) m))

def second (t : KSub [i] [i]) : Con [j] j :=
  T.write (fun l m => (phase t m .top).sub (T.read l (!m)))

theorem phase_ok (u : KSub.Fits r s) (b : Bool) : KSub.Fits r (phase s b) := by
  cases b
  · exact fun ⦃_⦄ _ h => h
  · exact u

theorem first_ok (a : i.order ≤ r) (b : j.order ≤ r) (u : KSub.Fits r s) :
    (T.first s).Fits r :=
  T.ok (fun l m => (phase_ok u l .top a).sub (T.read_ok b (!l) m))

theorem second_ok (a : i.order ≤ r) (b : j.order ≤ r) (u : KSub.Fits r t) :
    (T.second t).Fits r :=
  T.ok (fun l m => (phase_ok u m .top a).sub (T.read_ok b l (!m)))

theorem advance (a : Con [i] k) (l m : Bool) (f : Four (Con [j] i)) :
    Ext ((a.sub (T.read l m)).sub (only (T.write f))) (a.sub (only (f l m))) := by
  rw [Con.sub_sub]
  apply Ext.subst
  intro k x
  cases x with
  | top =>
    change Ext (((T.get l m).run (.var .top)).sub (only (T.write f))) _
    rw [Op.sub]
    exact T.law _ _ _
  | old y => cases y

theorem sub_action (a : Con [i] k) (s : KSub [i] [i]) (v : KSub [i] V) :
    (a.sub s).sub v = a.sub (only ((s .top).sub v)) := by
  rw [Con.sub_sub]
  apply congrArg (fun u => a.sub u)
  funext k x
  cases x with
  | top => rfl
  | old y => cases y

theorem left_step (s : KSub [i] [i]) (a : Con [i] k) (l m : Bool) :
    Ext ((a.sub (T.read l m)).sub (only (T.first s)))
      ((a.sub (phase s l)).sub (T.read (!l) m)) := by
  rw [sub_action a (phase s l)]
  exact T.advance _ _ _ _

theorem right_step (t : KSub [i] [i]) (a : Con [i] k) (l m : Bool) :
    Ext ((a.sub (T.read l m)).sub (only (T.second t)))
      ((a.sub (phase t m)).sub (T.read l (!m))) := by
  rw [sub_action a (phase t m)]
  exact T.advance _ _ _ _

theorem phase_swap (h : Commute s t) (l m : Bool) :
    Commute (phase s l) (phase t m) := by
  intro Z
  cases l <;> cases m <;> simp only [phase,Bool.false_eq_true,↓reduceIte,Con.sub_id]
  · exact .refl _
  · exact .refl _
  · exact .refl _
  · exact h _

theorem commute (h : Commute s t) :
    Ext ((T.first s).sub (only (T.second t))) ((T.second t).sub (only (T.first s))) := by
  conv => lhs; unfold first; rw [T.sub]
  conv => rhs; unfold second; rw [T.sub]
  apply T.ext
  intro l m
  exact (T.right_step t _ _ _).trans
    (((ext_conv (action_equal (phase_swap h l m))).sub _).trans (T.left_step s _ _ _).symm)

end Table

end TLCA12.Offset.Pattern.Parameter.Arity
