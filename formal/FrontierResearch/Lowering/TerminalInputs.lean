import FrontierResearch.Lowering.DomainHeads

/-! A variable lookup at a terminal endpoint can consume the original
prefix in one simultaneous instantiation. The result may be open. -/
namespace FrontierResearch.Lowering.TerminalInputs

open Problem5 Problem5.Omega ConversionCore ConversionNormal
open FiniteClients OpenObservations DomainHeads LookupHeads

/-- An unrestricted constructor that ignores its arguments and returns
the supplied open type. Its free variables stay outside each new binder. -/
def returnType : Kind → Ty → Ty
  | .star, t => t
  | .arr q k, t => .abs q ((returnType k t).rename Nat.succ)

private theorem return_kind (kt : HasKind d t .star) (k : Kind) : HasKind d (returnType k t) k := by
  induction k with
  | star => exact kt
  | arr q k _ ih => exact .abs (ProducersSyntax.omega_rename ih (fun h => h))

private theorem returned (q k : Kind) (t u : Ty) :
    Conv (.app (returnType (.arr q k) t) u) (returnType k t) := by
  have cv := Conv.beta (k := q) (b := (returnType k t).rename Nat.succ) (a := u)
  change Conv (.app (returnType (.arr q k) t) u)
    (((returnType k t).rename Nat.succ).subst (oneSub u)) at cv
  rwa [StateTransition.drop_rename] at cv

private theorem supply (sp : HeadSpine e i h k b) (s : Nat → Ty) (value : s i = returnType h t) :
    Conv (b.subst s) (returnType k t) := by
  induction sp with
  | var => exact value ▸ .refl
  | @applied q k f a _ _ ih => exact (Conv.app ih .refl).trans (returned q k t (a.subst s))

private theorem inputs (ks : List Kind) (kt : HasKind d t .star) :
    Arguments d ks (ks.map (fun k => returnType k t)) := by
  induction ks with
  | nil => exact .nil
  | cons k ks ih => exact .cons (return_kind kt k) ih

/-- A head bound in the domain can return the requested open type directly. -/
theorem bound_realizes (head : BoundHead ks d b) (kt : HasKind d t .star) :
    ∃ xs, Arguments d ks xs ∧ Conv (b.subst (prefixSub xs)) t := by
  obtain ⟨i,h,hi,sp⟩ := head
  refine ⟨_,inputs ks kt, supply sp _ ?_⟩
  have slot := sp.lookup
  rw [List.getElem?_append_left hi,List.getElem?_eq_getElem hi] at slot
  exact (prefixSub_map_get _ ks ⟨i,hi⟩).trans (congrArg (fun k => returnType k t) (Option.some.inj slot))

private theorem domain_kind (kb : HasKind (ks ++ d) b .star) : HasKind d (quantify ks b) .star := by
  induction ks generalizing b with
  | nil => exact kb
  | cons k ks ih => exact ih (HasKind.all kb)

/-- Exact lookup characterization at every proper endpoint which cannot
convert to a universal. The domain's normal prefix and the term stay fixed. -/
theorem terminal_iff (ka : HasKind d a .star) (decl : Conv a (quantify ks b))
    (kb : HasKind (ks ++ d) b .star) (normal : BetaNormal b)
    (core : IdentityDomain.NoUniversal b) (kt : HasKind d t .star)
    (terminal : IdentityDomain.NoUniversal t) :
    HasType d [a] (.var 0) t ↔ ∃ xs, Arguments d ks xs ∧ Conv (b.subst (prefixSub xs)) t := by
  constructor
  · intro look
    by_cases head : BoundHead ks d b
    · exact bound_realizes head kt
    · apply DomainHeads.direct normal kb (fun q u eq => core q u (eq ▸ .refl)) head decl.sym look
      exact fun q u cv => terminal q u cv.sym
  · rintro ⟨xs,args,cv⟩
    have use := HasType.conv (HasType.var (i := 0) (g := [a]) rfl ka) decl (domain_kind kb)
    exact .conv (args.apply use) cv kt

/-- Normalize a raw declaration once. The resulting prefix and body work
for every terminal target, including targets depending on the ambient types. -/
theorem from_declaration (ka : HasKind d a .star) :
    ∃ ks b, Conv a (quantify ks b) ∧ HasKind (ks ++ d) b .star ∧ BetaNormal b ∧
      IdentityDomain.NoUniversal b ∧ ∀ {t}, HasKind d t .star → IdentityDomain.NoUniversal t →
        (HasType d [a] (.var 0) t ↔ ∃ xs, Arguments d ks xs ∧ Conv (b.subst (prefixSub xs)) t) := by
  obtain ⟨ks,b,decl,kb,normal,core,_⟩ := DomainHeads.classify ka
  exact ⟨ks,b,decl,kb,normal,core, fun kt term => terminal_iff ka decl kb normal core kt term⟩

/-- The head is supplied at a higher kind. Its result is the fresh variable
outside that head's own binder, so omitting weakening would capture it. -/
theorem fresh_result :
    let high := Kind.arr (.arr .star .star) .star
    let body := Ty.app (.var 0) (.abs .star (.var 0))
    ∃ xs, Arguments [.star] [high] xs ∧ Conv (body.subst (prefixSub xs)) (.var 0) := by
  dsimp only
  apply bound_realizes (d := [.star]) _ (HasKind.var (i := 0) rfl)
  exact ⟨0,_,by decide, HeadSpine.applied (HeadSpine.var rfl) (HasKind.abs (.var rfl))⟩

/-- A universal endpoint can retain the original prefix instead. No full
instantiation of the body X→X can return the original universal type. -/
theorem retained_prefix :
    let a := Ty.all .star (.arr (.var 0) (.var 0))
    HasType [] [a] (.var 0) a ∧
      ¬ ∃ xs, Arguments [] [.star] xs ∧ Conv ((Ty.arr (.var 0) (.var 0)).subst (prefixSub xs)) a := by
  dsimp only
  refine ⟨.var rfl (.all (.arr (.var rfl) (.var rfl))), ?_⟩
  rintro ⟨xs,_,bad⟩
  exact NormalInversion.arrow_not_all bad

end FrontierResearch.Lowering.TerminalInputs
