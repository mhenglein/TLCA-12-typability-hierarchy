import FrontierResearch.Lowering.ArrowPrefixes
import FrontierResearch.Lowering.FiniteMixedMarks

/-! N forces two identical internal universal prefixes. The two calls
to the same parameter give complementary substitutions. Apply the
separation argument once at each of the next two domains. -/
namespace FrontierResearch.Lowering.ProbePrefixes
open Problem5 Problem5.Omega ConversionCore FiniteClients OpenObservations
open CallDichotomy NormalInversion LocalKinding DomainHeads DomainProbe ArrowPrefixes

/-- Either the parameter cannot become a lambda type or one instance of
its first domain accepts a lambda. Keep the witnesses for that instance. -/
private def Tested (a _ : Ty) :=
  (∀ s : Nat → Ty, ¬ Ends (a.subst s)) ∨
  ∃ r b c, ∃ (ys : List Ty), Conv a (quantify r (.arr b c)) ∧
    ys.length = r.length ∧ Ends (b.subst (prefixSub ys))

private theorem tested_ok : Stable Tested := by
  constructor
  · intro a b h s
    rcases h with deny | ⟨r,x,y,ys,cv,len,ok⟩
    · left
      intro f
      rw [tySS]
      exact deny _
    · have eq := Rigid.raw_sub cv s
      rw [IdentityDomain.quantify_subst] at eq
      have good := ok.sub ends_stable s
      rw [BinderMaps.subst_prefix,len] at good
      exact .inr ⟨r,_,_,ys.map (fun z => z.subst s),eq,by rw [List.length_map,len],good⟩
  · intro a b u v h cv _
    rcases h with deny | ⟨r,x,y,ys,eq,len,ok⟩
    · exact .inl (fun s good => deny s (good.conv (Rigid.raw_sub cv.sym s)))
    · exact .inr ⟨r,x,y,ys,cv.sym.trans eq,len,ok⟩

private theorem read_arrow (ka : HasKind d a .star) (arrow : Ends a)
    (fn : HasType d [a] (.var 0) (.arr u v)) :
    ∃ qs x y, ∃ (xs : List Ty), Conv a (quantify qs (.arr x y)) ∧
      HasKind (qs ++ d) x .star ∧ xs.length = qs.length ∧ Conv (x.subst (prefixSub xs)) u := by
  obtain ⟨qs,b,decl,kb,normal,term,read⟩ := TerminalInputs.from_declaration ka
  rcases LookupHeads.omega_proper_cases normal kb with ⟨q,w,rfl⟩ | ⟨x,y,rfl⟩ | ⟨i,h,sp⟩
  · exact (term q w .refl).elim
  · obtain ⟨xs,args,cv⟩ := (read (proper fn) (fun _ _ h => arrow_not_all h)).mp fn
    cases kb with
    | arr kx _ => exact ⟨qs,x,y,xs,decl,kx,args.length_eq,(RigidAtoms.conv_arr_parts cv).1⟩
  · have rigid := sp.sub_variable Ty.var (j := i) rfl
    rw [tyIdentity] at rigid
    exact (no_rigid rigid (strip qs (arrow.conv decl))).elim

private theorem inspection (h : HasType d g m t) (eq : m = probe) : Form Tested t := by
  induction h with
  | var | app => cases eq
  | @lam d a g m b ka body _ =>
    cases eq
    obtain ⟨_,_,_,call⟩ := ApplicationResultRead.operands body
    obtain ⟨_,_,op,arg⟩ := ApplicationResultRead.operands call
    have use := (SharedLookup.slot_iff ka (g := a :: g) (i := 0) rfl).mp op
    refine .arrow ?_ .refl
    rcases callable ka use with arrow | deny
    · obtain ⟨r,x,y,ys,decl,_,len,cv⟩ := read_arrow ka arrow use
      exact .inr ⟨r,x,y,ys,decl,len,(lambda_ends arg rfl).conv cv.sym⟩
    · exact .inl deny
  | gen _ ih => exact .all (ih eq) .refl
  | inst _ _ ih => exact (ih eq).inst tested_ok _
  | conv _ cv _ ih => exact (ih eq).conv cv

/-- At the deeper domain the substitutions act on three blocks.
The self application fixes the innermost and ambient variables.
The call to I fixes the middle block. -/
private theorem deeper (kb : HasKind d b .star) (xs ys : List Ty) (s : Nat → Ty)
    (left : Ends (b.subst (liftSubN ys.length (prefixSub xs))))
    (right : Ends ((b.subst (liftSubN ys.length (liftSubN xs.length s))).subst (prefixSub ys))) :
    Ends b := by
  rw [tySS] at right
  refine disjoint kb _ _ ?_ left right
  intro i
  by_cases inner : i < ys.length
  · exact .inl ⟨i,ProducersSyntax.lift_local _ inner⟩
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt inner)
  by_cases middle : j < xs.length
  · exact .inr ⟨j,by rw [liftSubN_at,ProducersSyntax.lift_local s middle,ProducersSyntax.undo_prefix]⟩
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt middle)
  exact .inl ⟨_,by rw [liftSubN_at,tail_slot,FiniteMixedMarks.renameDepth_var]⟩

private theorem at_domain (kx : HasKind d x .star) (xs : List Ty) (s : Nat → Ty)
    (self : Ends (x.subst (prefixSub xs))) (test : Tested (x.subst (liftSubN xs.length s)) w)
    (again : ∀ r, Has r x → Form (Input r) (x.subst (prefixSub xs))) : Match x y := by
  rcases test with deny | ⟨r',b',c',ys,cv,len,ok⟩
  · have both := self.sub ends_stable s
    rw [BinderMaps.subst_prefix] at both
    exact (deny _ both).elim
  have outer : Has r' (x.subst (liftSubN xs.length s)) := ⟨_,_,cv⟩
  have arrow : Ends x := by
    refine disjoint kx _ _ ?_ self outer.ends
    intro i
    by_cases inside : i < xs.length
    · exact .inr ⟨i,ProducersSyntax.lift_local s inside⟩
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt inside)
    exact .inl ⟨j,tail_slot xs j⟩
  obtain ⟨r,t,decl,kt,normal,term,_⟩ := TerminalInputs.from_declaration kx
  rcases LookupHeads.omega_proper_cases normal kt with ⟨q,w,rfl⟩ | ⟨b,c,rfl⟩ | ⟨i,h,sp⟩
  · exact (term q w .refl).elim
  · have l := Rigid.raw_sub decl (prefixSub xs)
    have u := Rigid.raw_sub decl (liftSubN xs.length s)
    rw [IdentityDomain.quantify_subst] at l u
    have left : Has r (b.subst (liftSubN r.length (prefixSub xs))) :=
      (strip r ((again r ⟨b,c,decl⟩).conv l)).ends (input_stable r)
    obtain ⟨rfl,dom,_⟩ := parts (u.sym.trans cv)
    have right := ok.conv (Rigid.raw_sub dom.sym (prefixSub ys))
    cases kt with
    | arr kb _ =>
      rw [← len] at left right
      exact ⟨r,b,c,decl,reflect (deeper kb xs ys s left.ends right) left⟩
  · have rigid := sp.sub_variable Ty.var (j := i) rfl
    rw [tyIdentity] at rigid
    exact (no_rigid rigid (strip r (arrow.conv decl))).elim

private theorem rule : Transfers Tested Match := by
  intro d a u v ka fn arg
  classical
  by_cases accepts : ∃ s : Nat → Ty, Form Tested (a.subst s)
  · left
    obtain ⟨s,seen⟩ := accepts
    obtain ⟨q,b,c,eq,_⟩ := unpack seen
    have arrow := (callable ka fn).resolve_right (fun deny => deny s (Has.ends (r := q) ⟨b,c,eq⟩))
    obtain ⟨qs,x,y,xs,decl,kx,len,cv⟩ := read_arrow ka arrow fn
    have self := (arrow.lookup ends_stable rfl arg).conv cv.sym
    have other := seen.conv (Rigid.raw_sub decl s)
    rw [IdentityDomain.quantify_subst,← len] at other
    have use := (strip qs other).ends tested_ok
    refine (closePrefix qs (.arrow (at_domain kx xs s self use ?_) .refl :
      Form Match (.arr x y))).conv decl.sym
    intro r hx
    have raw := (closePrefix qs (.arrow hx .refl : Form (Input r) (.arr x y))).conv decl.sym
    exact (raw.lookup (input_stable r) rfl arg).conv cv.sym
  · exact .inr (fun s h => accepts ⟨s,h⟩)

theorem result (typed : HasType d g subject t) (wf : ∀ a ∈ g, HasKind d a .star) :
    Form Match t :=
  transfer match_stable rule (probe := probe) (fun arg => inspection arg rfl) typed rfl wf

theorem shape (typed : HasType d g subject t) (wf : ∀ a ∈ g, HasKind d a .star) :
    ∃ r q a b c e, Conv t (quantify q (.arr (quantify r (.arr (quantify r (.arr a b)) c)) e)) := by
  obtain ⟨r,h⟩ := ArrowPrefixes.fix (result typed wf)
  exact ⟨r,describe h⟩

/-- One fixed r for all uses. A lookup can change the leading q. -/
theorem shared (typed : HasType d g subject p) (wf : ∀ a ∈ g, HasKind d a .star) :
    ∃ r, ∀ {e t}, HasType e [p] (.var 0) t → Form (Pair r) t := by
  obtain ⟨r,h⟩ := ArrowPrefixes.fix (result typed wf)
  exact ⟨r,fun use => h.lookup (pair_stable r) rfl use⟩

theorem identify (h : Form (Pair r) t)
    (cv : Conv t (quantify q (.arr (quantify s (.arr a b)) c))) : r = s := by
  obtain ⟨x,y,eq,_⟩ := (strip q (h.conv cv)).ends (pair_stable r)
  exact (parts eq.sym).1

end FrontierResearch.Lowering.ProbePrefixes
