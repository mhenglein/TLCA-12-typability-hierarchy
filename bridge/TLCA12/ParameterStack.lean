import TLCA12.ParameterDefault

/-! A stack of pending applications, with the final kind fixed.
The input stack is compared with a reference of the same shape. -/
namespace TLCA12.Offset.Pattern.Parameter.Raw
open TLCA12.Cost FomegaCollapse Spine Scheme SpanTest
variable {K V W : List Kind} {i j k : Kind} {s t : KSub K K} {D : List (Ty K)}

inductive Args (K : List Kind) (j : Kind) : Kind → Type where
  | nil : Args K j j
  | push {i k : Kind} : Con K i → Args K j k → Args K j (.arr i k)

namespace Args

def run : {i : Kind} → Args K j i → Con K i → Con K j
  | _, .nil, a => a
  | _, .push b q, f => q.run (f.ap b)

inductive Match (s t : KSub K K) (D : List (Ty K)) (j : Kind) :
    {i : Kind} → Args K j i → Args K j i → Prop where
  | nil : Match s t D j nil nil
  | push {i k : Kind} {a b : Con K i} {p q : Args K j k} :
    Link s t D a b → Ready s t D i a → Match s t D j p q →
    Match s t D j (push a p) (push b q)

variable {p q : Args K j i} {a b : Con K i}

theorem conv (p : Args K j i) (h : a.Conv b) : (p.run a).Conv (p.run b) := by
  induction p with
  | nil => exact h
  | push _ _ ih => exact ih (.ap h (.refl _))

theorem zero (p : Args K j i) (z : eval a (zeros K) = Spine.zero i) :
    eval (p.run a) (zeros K) = Spine.zero j := by
  induction p with
  | nil => exact z
  | push _ _ ih => exact ih (congrFun z _)

theorem Match.link (u : Match s t D j p q) (h : Link s t D a b) :
    Link s t D (p.run a) (q.run b) := by
  induction u with
  | nil => exact h
  | push v _ _ ih => exact ih (h.ap v)

theorem Match.ready (u : Match s t D j p q) (v : Ready s t D i a) :
    Ready s t D j (p.run a) := by
  induction u with
  | nil => exact v
  | push _ r _ ih => exact ih (v _ r)

end Args

end TLCA12.Offset.Pattern.Parameter.Raw
