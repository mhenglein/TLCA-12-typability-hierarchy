import FrontierResearch.Lowering.DomainProbe

/-! An arrow below a universal prefix determines its entire kind list.
An outer type operation can instantiate a declaration. It cannot change
the quantifiers between two arrows in the same domain. -/
namespace FrontierResearch.Lowering.ArrowPrefixes
open Problem5 Problem5.Omega OpenObservations NormalInversion
open FiniteClients CallDichotomy

/-- Prefixes are in de Bruijn order, with the innermost kind first. -/
def Has (r : List Kind) (t : Ty) := ∃ a b, Conv t (quantify r (.arr a b))

theorem parts {r s : List Kind}
    (cv : Conv (quantify r (.arr a b)) (quantify s (.arr c d))) :
    r = s ∧ Conv a c ∧ Conv b d := by
  rcases List.eq_nil_or_concat r with rfl | ⟨r',k,rfl⟩
  · rcases List.eq_nil_or_concat s with rfl | ⟨s',k,rfl⟩
    · exact ⟨rfl,RigidAtoms.conv_arr_parts cv⟩
    · rw [List.concat_eq_append, IdentityDomainClass.quantify_append] at cv
      exact (arrow_not_all cv).elim
  · rw [List.concat_eq_append, IdentityDomainClass.quantify_append] at cv
    rcases List.eq_nil_or_concat s with rfl | ⟨s',j,rfl⟩
    · exact (arrow_not_all cv.sym).elim
    · rw [List.concat_eq_append, IdentityDomainClass.quantify_append] at cv
      obtain ⟨rfl,inner⟩ := all_parts cv
      obtain ⟨rfl,ends⟩ := parts (r := r') (s := s') inner
      exact ⟨rfl,ends⟩
termination_by r.length
decreasing_by decreasing_tactic

theorem Has.unique (h : Has r t) (g : Has s t) : r = s := by
  obtain ⟨_,_,l⟩ := h
  obtain ⟨_,_,u⟩ := g
  exact (parts (l.sym.trans u)).1

theorem Has.conv (h : Has r t) (cv : Conv t w) : Has r w := by
  obtain ⟨a,b,eq⟩ := h
  exact ⟨a,b,cv.sym.trans eq⟩

theorem Has.sub (h : Has r t) (f : Nat → Ty) : Has r (t.subst f) := by
  obtain ⟨a,b,eq⟩ := h
  have cv := Rigid.raw_sub eq f
  rw [IdentityDomain.quantify_subst] at cv
  exact ⟨_,_,cv⟩

theorem Has.ends (h : Has r t) : Ends t := by
  obtain ⟨a,b,cv⟩ := h
  exact (closePrefix r (.arrow trivial .refl : Ends (.arr a b))).conv cv.sym

theorem unpack (h : Form law t) :
    ∃ qs a b, Conv t (quantify qs (.arr a b)) ∧ law a b := by
  induction h with
  | arrow prop cv => exact ⟨[],_,_,cv.sym,prop⟩
  | @all u k _ _ cv ih =>
    obtain ⟨qs,a,b,eq,prop⟩ := ih
    refine ⟨qs ++ [k],a,b,?_,prop⟩
    rw [IdentityDomainClass.quantify_append]
    exact cv.sym.trans (.all eq)

/-- Reflection through substitution requires knowing that the original
type already ends in an arrow. A variable alone would not suffice. -/
theorem reflect (shape : Ends t) (h : Has r (t.subst f)) : Has r t := by
  obtain ⟨qs,a,b,cv,_⟩ := unpack shape
  have old : Has qs t := ⟨a,b,cv⟩
  exact (old.sub f |>.unique h) ▸ old

/-- A fixed prefix inside the first domain survives variable lookup. -/
def Input (r : List Kind) (a _ : Ty) := Has r a

theorem input_stable (r : List Kind) : Stable (Input r) :=
  ⟨fun h s => Has.sub h s, fun h cv _ => Has.conv h cv⟩

/-- The two nested domains carry exactly the same list r. -/
def Pair (r : List Kind) (a _ : Ty) :=
  ∃ x y, Conv a (quantify r (.arr x y)) ∧ Has r x

theorem pair_stable (r : List Kind) : Stable (Pair r) := by
  constructor
  · rintro a b ⟨x,y,cv,prop⟩ f
    have eq := Rigid.raw_sub cv f
    rw [IdentityDomain.quantify_subst] at eq
    exact ⟨_,_,eq,prop.sub _⟩
  · rintro a b u v ⟨x,y,cv,prop⟩ left _
    exact ⟨x,y,left.sym.trans cv,prop⟩

def Match (a b : Ty) := ∃ r, Pair r a b

theorem match_stable : Stable Match := by
  constructor
  · rintro a b ⟨r,h⟩ s
    exact ⟨r,(pair_stable r).sub h s⟩
  · rintro a b c d ⟨r,h⟩ l m
    exact ⟨r,(pair_stable r).conv h l m⟩

/-- This choice is made once for the entire declaration, before
performing any of the implicit type operations at a lookup. -/
theorem fix (h : Form Match t) : ∃ r, Form (Pair r) t := by
  obtain ⟨qs,a,b,cv,r,prop⟩ := unpack h
  exact ⟨r,(closePrefix qs (.arrow prop .refl : Form (Pair r) (.arr a b))).conv cv.sym⟩

theorem describe (h : Form (Pair r) t) :
    ∃ q a b c d, Conv t (quantify q (.arr (quantify r (.arr (quantify r (.arr a b)) c)) d)) := by
  obtain ⟨q,l,d,cv,x,c,outer,a,b,inner⟩ := unpack h
  exact ⟨q,a,b,c,d,cv.trans (quantify_conv q (.arr
    (outer.trans (quantify_conv r (.arr inner .refl))) .refl))⟩

end FrontierResearch.Lowering.ArrowPrefixes
