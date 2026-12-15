import TLCA12.ParameterFamilyCost

/-! Substitutions can vary with the dictionary. Linkage is
pointwise, while the reference substitution stays fixed. -/
namespace TLCA12.Offset.Pattern.Parameter.Third
open TLCA12.Cost FomegaCollapse Spine Scheme SpanTest Raw
variable {K V W : List Kind} {i j k : Kind} {s t : KSub K K} {D : List (Ty K)}
variable {M N : Nat}

abbrev Sources (V K : List Kind) := ∀ ⦃i⦄, KVar V i → Source K i

variable {X : Sources V K} {u : KSub V K}

def refs (X : Sources V K) : KSub V K := fun ⦃_⦄ x => (X x).ref

def Fits (s t : KSub K K) (M : Nat) (X : Sources V K) :=
  ∀ ⦃i⦄ (x : KVar V i), Sound s t M (X x)

def Accepts (X : Sources V K) (D : List (Ty K)) (u : KSub V K) :=
  ∀ ⦃i⦄ (x : KVar V i), (X x).accepts D (u x)

theorem Fits.raise (h : Fits s t M X) (l : M ≤ N) : Fits s t N X :=
  fun ⦃_⦄ x => (h x).raise l

theorem Fits.link (h : Fits s t M X) (e : Accepts X D u) (a : Con V i) :
    Link s t D (a.sub u) (a.sub (refs X)) := by
  intro p q
  rw [walk_sub,walk_sub]
  exact Rule.fundamental a (fun ⦃_⦄ x => (h x).link (e x) p q)

def extend (X : Sources V K) (b : Source K i) : Sources (i :: V) K
  | _, .top => b
  | _, .old x => X x

theorem Fits.extend (h : Fits s t M X) {b : Source K i} (g : Sound s t M b) :
    Fits s t M (Third.extend X b) := by
  intro k x
  cases x with
  | top => exact g
  | old y => exact h y

theorem Accepts.extend (e : Accepts X D u) {b : Source K i} {a : Con K i}
    (g : b.accepts D a) : Accepts (Third.extend X b) D (addArg u a) := by
  intro k x
  cases x with
  | top => exact g
  | old y => exact e y

def instances (X : Sources V K) (a : Con V i) : Source K i where
  ref := a.sub (refs X)
  accepts D b := ∃ u, Accepts X D u ∧ b = a.sub u

end TLCA12.Offset.Pattern.Parameter.Third
