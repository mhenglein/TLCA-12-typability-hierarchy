import FrontierResearch.Lowering.FiniteObservationDecoder
import FrontierResearch.Lowering.StateTransition
import FrontierResearch.Lowering.RigidAtoms

/-! The exact information needed to decode a nonempty list of observations
packed into one proper, right-nested arrow type. -/
namespace FrontierResearch.Lowering.PackedObservationFamily
open Problem5 Problem5.Omega GenericInterfaceSelectors LocalColumns
open FiniteObservationDecoder (normal_body proper_context apply_congr)
open UnaryProbe (idInput arrowInput)

inductive Targets where
  | last (k : Kind) (b : Ty)
  | cons (k : Kind) (b : Ty) (rest : Targets)

def Targets.types : Targets → List Ty
  | .last k b => [.all k b]
  | .cons k b more => .all k b :: more.types

def Targets.pack (f : Ty → Ty) : Targets → Ty
  | .last k b => f (.all k b)
  | .cons k b more => .arr (f (.all k b)) (more.pack f)

private abbrev square (t : Ty) := Ty.arr t t
abbrev Covers (points : Fin n → Ty) (ts : Targets) :=
  ∀ t ∈ ts.types, ∃ i, Conv (points i) t

private theorem pack_congr (ts : Targets) (h : ∀ t, Conv (f t) (g t)) :
    Conv (ts.pack f) (ts.pack g) := by
  induction ts with
  | last k b => exact h _
  | cons k b rest ih => exact .arr (h _) ih

/-- The whole packed interface is the output of one higher-order constructor. -/
def observer (ts : Targets) :=
  Ty.abs Rigid.unary (ts.pack (fun u => .app (.var 0) (u.rename Nat.succ)))

theorem observer_kind (proper : ∀ t ∈ ts.types, HasKind [] t .star) :
    HasKind [] (observer ts) Rigid.high := by
  apply HasKind.abs
  have leaf {t} (h : HasKind [] t .star) : HasKind [Rigid.unary] (.app (.var 0) (t.rename Nat.succ)) .star :=
    .app (.var rfl) (ProducersSyntax.omega_rename h (fun look => look))
  induction ts with
  | last k b => exact leaf (proper _ (.head _))
  | cons k b rest ih => exact .arr (leaf (proper _ (.head _))) (ih (fun t h => proper t (.tail _ h)))

theorem observer_at (ts : Targets) (f : Ty) : Conv (.app (observer ts) f) (ts.pack (Ty.app f)) := by
  apply Conv.trans Conv.beta
  have leaf (a : Ty) : instantiate (.app (.var 0) (a.rename Nat.succ)) f = .app f a := by
    change Ty.app f ((a.rename Nat.succ).subst (FiniteClients.oneSub f)) = _
    rw [StateTransition.drop_rename]
  induction ts with
  | last k b => exact leaf (.all k b) ▸ .refl
  | cons k b rest ih => exact .arr (leaf (.all k b) ▸ .refl) ih

abbrev Reads (decoder : Ty) (points : Fin n → Ty) (ts : Targets) (f : Ty) :=
  Conv (applyVector decoder (fun i => .app f (points i))) (.app (observer ts) f)

private theorem fills (n : Nat) (b : Ty) (v : Fin n → Ty) :
    Conv (applyVector (abstractArgs n b) v) (b.subst (atIndex v)) := by
  simpa only [applyVector, atIndex, List.length_ofFn] using apply_abstract (List.ofFn v) b

private theorem position {i : Nat} (h : (List.replicate n Kind.star)[i]? = some .star) : i < n := by
  simpa using (List.getElem?_eq_some_iff.mp h).1

private abbrev first (ps : Fin n → Ty) := atIndex (fun i => .app idInput (ps i))
private abbrev second (ps : Fin n → Ty) := atIndex (fun i => .app arrowInput (ps i))

private theorem leaf_required (ps : Fin n → Ty) (kb : HasKind (List.replicate n .star) body .star)
    (nb : ConversionNormal.BetaNormal body) (l : Conv (body.subst (first ps)) (.all k b))
    (r : Conv (body.subst (second ps)) (square (.all k b))) : ∃ i, Conv (ps i) (.all k b) := by
  rcases UnaryProbe.proper_head (proper_context n) kb nb with ⟨i,look,rfl⟩ | ⟨v,w,rfl⟩ | ⟨j,x,rfl⟩
  · let idx : Fin n := ⟨i,position look⟩
    change Conv (atIndex (fun j => .app idInput (ps j)) idx.val) _ at l
    rw [atIndex_eq] at l
    exact ⟨idx,(show Conv (.app idInput (ps idx)) (ps idx) from .beta).sym.trans l⟩
  · exact (UnaryProbe.arrow_ne_all l).elim
  · exact (UnaryProbe.arrow_ne_all r.sym).elim

private theorem different_tail (rest : Targets) (fresh : ∀ r ∈ rest.types, ¬ Conv (.all k b) r) :
    ¬ Conv (square (.all k b)) (rest.pack square) := by
  intro eq
  cases rest with
  | last j x => exact fresh _ (.head _) (RigidAtoms.conv_arr_parts eq).1
  | cons j x more => exact UnaryProbe.arrow_ne_all (RigidAtoms.conv_arr_parts eq).1.sym

/-- A monomorphic third test; its arrow tree is asymmetric. -/
def rightBranchInput := Ty.abs .star (.arr (.var 0) (.arr (.var 0) (.var 0)))

private abbrev branch (t : Ty) := Ty.arr t (square t)
private abbrev third (ps : Fin n → Ty) := atIndex (fun i => .app rightBranchInput (ps i))

private theorem necessary (ps : Fin n → Ty) (ts : Targets)
    (kb : HasKind (List.replicate n .star) body .star) (nb : ConversionNormal.BetaNormal body)
    (l : Conv (body.subst (first ps)) (ts.pack id))
    (r : Conv (body.subst (second ps)) (ts.pack square))
    (extra : ts.types.Pairwise (fun a b => ¬ Conv a b) ∨ Conv (body.subst (third ps)) (ts.pack branch)) :
    Covers ps ts := by
  induction ts generalizing body with
  | last k x =>
    intro t mem
    have same : t = .all k x := by simpa [Targets.types] using mem
    exact same ▸ leaf_required ps kb nb l r
  | cons k x rest ih =>
    rcases UnaryProbe.proper_head (proper_context n) kb nb with ⟨i,look,rfl⟩ | ⟨a,b,rfl⟩ | ⟨j,v,rfl⟩
    · let idx : Fin n := ⟨i,position look⟩
      change Conv (atIndex (fun i => .app arrowInput (ps i)) idx.val) _ at r
      rw [atIndex_eq] at r
      have dup := RigidAtoms.conv_arr_parts ((show Conv (.app arrowInput (ps idx)) (square (ps idx))
        from .beta).sym.trans r)
      rcases extra with distinct | s
      · exact (different_tail rest (List.pairwise_cons.mp distinct).1 (dup.1.sym.trans dup.2)).elim
      · change Conv (atIndex (fun i => .app rightBranchInput (ps i)) idx.val) _ at s
        rw [atIndex_eq] at s
        have tri := RigidAtoms.conv_arr_parts ((show Conv (.app rightBranchInput (ps idx)) (branch (ps idx))
          from .beta).sym.trans s)
        exact (UnaryProbe.arrow_ne_all (RigidAtoms.conv_arr_parts (dup.1.sym.trans tri.1)).2.sym).elim
    · obtain ⟨l1,l2⟩ := RigidAtoms.conv_arr_parts l
      obtain ⟨r1,r2⟩ := RigidAtoms.conv_arr_parts r
      cases kb with
      | arr ka kb =>
        cases nb with
        | arr na nb =>
          intro t mem
          rcases List.mem_cons.mp mem with rfl | mr
          · exact leaf_required ps ka na l1 r1
          · exact ih kb nb l2 r2 (extra.imp (fun h => (List.pairwise_cons.mp h).2)
              (fun s => (RigidAtoms.conv_arr_parts s).2)) t mr
    · exact (UnaryProbe.arrow_ne_all l.sym).elim

private theorem build (ps : Fin n → Ty) (ts : Targets) (available : Covers ps ts) :
    ∃ body, F1.HasKind (List.replicate n .star) body .star ∧ ∀ f,
      Conv (body.subst (atIndex (fun i => .app f (ps i)))) (ts.pack (Ty.app f)) := by
  have leaf (t : Ty) (i : Fin n) (eq : Conv (ps i) t) :
      F1.HasKind (List.replicate n .star) (.var i.val) .star ∧
      ∀ f, Conv ((Ty.var i.val).subst (atIndex (fun j => .app f (ps j)))) (.app f t) := by
    refine ⟨.var (by simp [i.isLt]),?_⟩
    intro f
    change Conv (atIndex _ i.val) _
    rw [atIndex_eq]
    exact .app .refl eq
  induction ts with
  | last k b =>
    obtain ⟨i,hi⟩ := available _ (.head _)
    exact ⟨_,leaf _ i hi⟩
  | cons k b rest ih =>
    obtain ⟨i,hi⟩ := available _ (.head _)
    obtain ⟨right,hr,read⟩ := ih (fun u mem => available u (.tail _ mem))
    obtain ⟨hl,left⟩ := leaf _ i hi
    exact ⟨_,.arr hl hr,fun f => .arr (left f) (read f)⟩

/-- If every target point is represented, a first-order decoder works on
every constructor argument, including arguments outside the two tests. -/
theorem all_of_cover {ps : Fin n → Ty} (available : Covers ps ts) :
    ∃ d, F1.HasKind [] d (arrows n .star) ∧ ∀ f, Reads d (n := n) ps ts f := by
  obtain ⟨b,kb,run⟩ := build ps ts available
  exact ⟨abstractArgs n b,abstract_kind (by simpa using kb),fun f =>
    (fills n b _).trans ((run f).trans (observer_at ts f).sym)⟩

private theorem decoder_body {d : Ty} (kd : HasKind [] d (arrows n .star)) :
    ∃ b, HasKind (List.replicate n .star) b .star ∧ ConversionNormal.BetaNormal b ∧
      ∀ v : Fin n → Ty, Conv (applyVector d v) (b.subst (atIndex v)) := by
  obtain ⟨b,e,kb,nb⟩ := normal_body n (LocalKinding.key_kind kd) (ConversionKeys.key kd).property.1
  have eq : Conv d (abstractArgs n b) := e ▸ (ConversionKeys.key kd).property.2
  exact ⟨b,kb,nb,fun v => (apply_congr eq (List.ofFn v)).trans (fills n b v)⟩

/-- Even when the sample points are chosen after the observer, a closed
Fω decoder agreeing on identity and duplication must store every distinct
universal leaf of this single output. The converse supplies an F₁ decoder. -/
theorem two_rows_iff (ps : Fin n → Ty) (ts : Targets)
    (distinct : ts.types.Pairwise (fun a b => ¬ Conv a b)) :
    (∃ d, HasKind [] d (arrows n .star) ∧ Reads d ps ts idInput ∧ Reads d ps ts arrowInput) ↔
      Covers ps ts := by
  constructor
  · rintro ⟨d,kd,l,r⟩
    obtain ⟨b,kb,nb,atRow⟩ := decoder_body kd
    exact necessary ps ts kb nb
      ((atRow _).sym.trans (l.trans ((observer_at ts idInput).trans (pack_congr ts (fun _ => Conv.beta)))))
      ((atRow _).sym.trans (r.trans ((observer_at ts arrowInput).trans (pack_congr ts (fun _ => Conv.beta)))))
      (.inl distinct)
  · intro avail
    obtain ⟨d,kd,run⟩ := all_of_cover avail
    exact ⟨d,F1.Embedding.hasKind_embed kd,run idInput,run arrowInput⟩

/-- A third fixed monomorphic constructor removes the distinctness assumption
on the universal leaves. Reconstructing the three rows is equivalent to
storing every target up to conversion, which suffices for every input. -/
theorem three_rows_iff (ps : Fin n → Ty) (ts : Targets) :
    (∃ d, HasKind [] d (arrows n .star) ∧ Reads d ps ts idInput ∧
      Reads d ps ts arrowInput ∧ Reads d ps ts rightBranchInput) ↔ Covers ps ts := by
  constructor
  · rintro ⟨d,kd,l,r,s⟩
    obtain ⟨b,kb,nb,atRow⟩ := decoder_body kd
    exact necessary ps ts kb nb
      ((atRow _).sym.trans (l.trans ((observer_at ts idInput).trans (pack_congr ts (fun _ => Conv.beta)))))
      ((atRow _).sym.trans (r.trans ((observer_at ts arrowInput).trans (pack_congr ts (fun _ => Conv.beta)))))
      (.inr ((atRow _).sym.trans (s.trans ((observer_at ts rightBranchInput).trans (pack_congr ts (fun _ => Conv.beta))))))
  · intro avail
    obtain ⟨d,kd,run⟩ := all_of_cover avail
    exact ⟨d,F1.Embedding.hasKind_embed kd,run idInput,run arrowInput,run rightBranchInput⟩

private def betaSetoid : Setoid Ty where
  r := Conv
  iseqv := ⟨fun _ => .refl,fun h => h.sym,fun h j => h.trans j⟩

private theorem length_le_of_cover {xs : List Ty} {ps : Fin n → Ty}
    (distinct : xs.Pairwise (fun a b => ¬ Conv a b))
    (cover : ∀ t ∈ xs, ∃ i, Conv (ps i) t) : xs.length ≤ n := by
  let code : Ty → Quotient betaSetoid := Quotient.mk _
  have nd : (xs.map code).Nodup :=
    List.pairwise_map.mpr (distinct.imp (fun ne same => ne (Quotient.exact same)))
  have sub : xs.map code ⊆ (List.ofFn ps).map code := by
    intro x hx
    obtain ⟨a,mem,rfl⟩ := List.mem_map.mp hx
    obtain ⟨i,eq⟩ := cover a mem
    exact List.mem_map.mpr ⟨ps i,List.mem_ofFn.mpr ⟨i,rfl⟩,Quotient.sound eq⟩
  simpa using nd.length_le_of_subset sub

/-- Exact number of stored points. Necessity allows any closed Fω decoder.
The matching upper bound uses the universal targets themselves as the points. -/
theorem minimum_points (ts : Targets) (distinct : ts.types.Pairwise (fun a b => ¬ Conv a b)) :
    (∀ {n} (ps : Fin n → Ty) {d}, HasKind [] d (arrows n .star) →
      Reads d ps ts idInput → Reads d ps ts arrowInput → ts.types.length ≤ n) ∧
    (∃ d, F1.HasKind [] d (arrows ts.types.length .star) ∧ ∀ f, Reads d ts.types.get ts f) := by
  constructor
  · intro n ps d kd l r
    have cover := (two_rows_iff ps ts distinct).mp ⟨d,kd,l,r⟩
    exact length_le_of_cover distinct cover
  · apply all_of_cover
    intro t mem
    obtain ⟨i,eq⟩ := List.get_of_mem mem
    exact ⟨i,eq ▸ .refl⟩

private theorem representatives (xs : List Ty) :
    ∃ rs : List Ty, rs ⊆ xs ∧ rs.Pairwise (fun a b => ¬ Conv a b) ∧
      ∀ t ∈ xs, ∃ u ∈ rs, Conv u t := by
  induction xs with
  | nil => exact ⟨[],fun _ h => h,.nil,fun _ h => by cases h⟩
  | cons a xs ih =>
    obtain ⟨rs,sub,apart,cover⟩ := ih
    by_cases hit : ∃ r ∈ rs, Conv r a
    · refine ⟨rs,fun _ h => .tail _ (sub h),apart,?_⟩
      intro t mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact hit
      · exact cover t mem
    · refine ⟨a :: rs, List.cons_subset_cons _ sub,
        List.pairwise_cons.mpr ⟨fun t mem eq => hit ⟨t,mem,eq.sym⟩,apart⟩,?_⟩
      intro t mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact ⟨_,.head _,.refl⟩
      · obtain ⟨r,hr,eq⟩ := cover t mem
        exact ⟨r,.tail _ hr,eq⟩

/-- Store one representative of every β-class of leaves, drawn from the
actual targets. Their number is the minimum, even with repeated leaves. -/
theorem minimum_with_repeats (ts : Targets) :
    ∃ rs : List Ty, rs ⊆ ts.types ∧ rs.Pairwise (fun a b => ¬ Conv a b) ∧ Covers rs.get ts ∧
      (∀ {n} (ps : Fin n → Ty) {d}, HasKind [] d (arrows n .star) →
        Reads d ps ts idInput → Reads d ps ts arrowInput → Reads d ps ts rightBranchInput →
        rs.length ≤ n) ∧
      (∃ d, F1.HasKind [] d (arrows rs.length .star) ∧ ∀ f, Reads d rs.get ts f) := by
  obtain ⟨rs,sub,apart,reps⟩ := representatives ts.types
  have available : Covers rs.get ts := by
    intro t mem
    obtain ⟨u,hu,eq⟩ := reps t mem
    obtain ⟨i,hi⟩ := List.get_of_mem hu
    exact ⟨i,hi ▸ eq⟩
  refine ⟨rs,sub,apart,available,?_,all_of_cover available⟩
  intro n ps d kd l r s
  have hits := (three_rows_iff ps ts).mp ⟨d,kd,l,r,s⟩
  exact length_le_of_cover apart (fun t mem => hits t (sub mem))

/-- There are examples of every positive size, all tests inhabited by
the same closed identity. Their observers have kind (★→★)→★. -/
theorem inhabited_targets (m : Nat) :
    ∃ ts : Targets, ts.types.length = m+1 ∧ ts.types.Pairwise (fun a b => ¬ Conv a b) ∧
      (∀ u ∈ ts.types, F1.HasType [] [] Term.identity u) ∧ HasKind [] (observer ts) Rigid.high := by
  have examples (j : Nat) : ∃ ts : Targets, ts.types.length = j+1 ∧
      ts.types.Pairwise (fun a b => ¬ Conv a b) ∧ ∀ u ∈ ts.types, F1.HasType [] [] Term.identity u := by
    induction j with
    | zero =>
      refine ⟨.last .star (.arr (.var 0) (.var 0)),rfl,by simp [Targets.types],?_⟩
      intro u mem
      simp only [Targets.types,List.mem_singleton] at mem
      exact mem ▸ F1.polymorphicIdentity
    | succ j ih =>
      obtain ⟨ts,len,apart,inh⟩ := ih
      have ks (i : Fin ts.types.length) := F1.Embedding.hasKind_embed
        (F1.Boundary.typing_is_proper (inh _ (List.get_mem ts.types i)))
      obtain ⟨b,new,no⟩ := FiniteObservationDecoder.fresh_inhabited_test ts.types.get ks
      have fresh : ∀ a ∈ ts.types, ¬ Conv (.all .star b) a := by
        intro a mem eq
        obtain ⟨i,hit⟩ := List.get_of_mem mem
        exact no ((FiniteObservationDecoder.two_tests_iff ts.types.get).mpr ⟨i,hit ▸ eq.sym⟩)
      refine ⟨.cons .star b ts,by simp [Targets.types,len],List.pairwise_cons.mpr ⟨fresh,apart⟩,?_⟩
      intro t mem
      rcases List.mem_cons.mp mem with rfl | old
      · exact new
      · exact inh _ old
  obtain ⟨ts,len,apart,inh⟩ := examples m
  exact ⟨ts,len,apart,inh,observer_kind (fun t ht =>
    F1.Embedding.hasKind_embed (F1.Boundary.typing_is_proper (inh t ht)))⟩

end FrontierResearch.Lowering.PackedObservationFamily
