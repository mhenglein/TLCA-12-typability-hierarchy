import FrontierResearch.Lowering.CriticalHead
import FrontierResearch.Lowering.SmallestWitness

/-! A contraction with a variable operand only renames the occurrences.
Even an erased argument can be put back if the context covers its index. -/
namespace FrontierResearch.Lowering.ProbeSingleStep

open Problem5 Problem5.Omega Subject SubjectPreservation
open SingleRedex FixedOperator PolymorphicExpansion SmallestWitness CriticalHead

/-- Record the body and operand of a specific contraction at any depth. -/
inductive Hit (b v : Term) : Term → Term → Prop where
  | beta : Hit b v (.app (.lam b) v) (inst b v)
  | lam : Hit b v m n → Hit b v (.lam m) (.lam n)
  | left : Hit b v f g → Hit b v (.app f u) (.app g u)
  | right : Hit b v u w → Hit b v (.app f u) (.app f w)

theorem Hit.step (h : Hit b v m n) : Step m n := by
  induction h with
  | beta => exact .beta _ _
  | lam _ ih => exact .lam ih
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih

theorem Hit.descendant (h : Hit b v m n) : Descendant v m := by
  induction h with
  | beta => exact .right .here
  | lam _ ih => exact .lam ih
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih

/-- The operand is a proper subterm, even under binders. -/
theorem Hit.inside (h : Hit b v m n) : ∃ u, Below u m ∧ Descendant v u := by
  cases h with
  | beta => exact ⟨_,.argument,.here⟩
  | lam h => exact ⟨_,.body,h.descendant⟩
  | left h => exact ⟨_,.function,h.descendant⟩
  | right h => exact ⟨_,.argument,h.descendant⟩

def Scoped (m n : Term) : Prop :=
  ∀ {d g t}, WellFormed d g → freeWidth m ≤ g.length →
    F1.HasType d g n t → F1.HasType d g m t

private theorem underLam (sub : Scoped m n) : Scoped (.lam m) (.lam n) := by
  intro d g t wf sz h
  generalize eq : Term.lam n = z at h
  induction h with
  | var | app => cases eq
  | lam hk body _ =>
    cases eq
    apply F1.HasType.lam hk
    exact sub (well_cons hk wf) (by simp only [freeWidth,List.length_cons] at *; omega) body
  | gen h ih => exact .gen (ih (well_shift wf _) (by simpa using sz) eq)
  | inst h hk ih => exact .inst (ih wf sz eq) hk
  | conv h cv hk ih => exact .conv (ih wf sz eq) cv hk

private theorem underApp (l : Scoped f g) (r : Scoped u v) :
    Scoped (.app f u) (.app g v) := by
  intro d ctx t wf sz h
  generalize eq : Term.app g v = z at h
  induction h with
  | var | lam => cases eq
  | app fn arg _ _ =>
    cases eq
    exact .app (l wf (Nat.max_le.mp sz).1 fn) (r wf (Nat.max_le.mp sz).2 arg)
  | gen h ih => exact .gen (ih (well_shift wf _) (by simpa using sz) eq)
  | inst h hk ih => exact .inst (ih wf sz eq) hk
  | conv h cv hk ih => exact .conv (ih wf sz eq) cv hk

theorem Hit.lift (h : Hit b v m n)
    (root : Scoped (.app (.lam b) v) (inst b v)) : Scoped m n := by
  induction h with
  | beta => exact root
  | lam _ ih => exact underLam ih
  | left _ ih => exact underApp ih (fun _ _ typed => typed)
  | right _ ih => exact underApp (fun _ _ typed => typed) ih

theorem variable_restore (h : Hit b (.var i) m n) : Scoped m n := by
  apply h.lift
  intro d g t wf sz typed
  have lt : i < g.length := (Nat.max_le.mp sz).2
  have pos : g[i]? = some g[i] := List.getElem?_eq_getElem lt
  have k := wf _ (List.mem_of_getElem? pos)
  let r : Nat → Nat := fun | 0 => i | j+1 => j
  have same : inst b (.var i) = rename r b := by
    rw [inst,← VariableSpine.subst_vars]
    have agree : one (.var i) = fun j => Term.var (r j) := by
      funext j
      cases j <;> rfl
    rw [agree]
  apply F1.HasType.app _ (.var pos k)
  apply F1.HasType.lam k
  apply unrename typed b r _ same
  intro j _ a lookup
  cases j with
  | zero => exact pos.symm.trans lookup
  | succ => exact lookup

/-- Existential typability can pick a context long enough to include an
erased variable. The old result is preserved when no extension is needed. -/
theorem Scoped.typable (back : Scoped m n) (h : F1.Typable n) : F1.Typable m := by
  let size := max (freeWidth m) (freeWidth n)
  let ctx := List.replicate size (Ty.all .star (.var 0))
  obtain ⟨t,ht⟩ := common_context h (Nat.le_max_right (freeWidth m) (freeWidth n))
  have wf : WellFormed [] ctx := by
    intro x mem
    have eq := (List.mem_replicate.mp mem).2
    rw [eq]
    exact .all (.var rfl)
  exact ⟨[],ctx,t,trivial,wf,back wf (by simp [ctx,size]; exact Nat.le_max_left _ _) ht⟩

theorem variable_iff (h : Hit b (.var i) m n) : F1.Typable m ↔ F1.Typable n := by
  refine ⟨?_,Scoped.typable (variable_restore h)⟩
  rintro ⟨d,g,a,first,wf,t⟩
  exact ⟨d,g,a,first,wf,typing_step t wf h.step⟩

/-- Either a nonvariable is duplicated, or an open nonvariable is erased. -/
def Hard (b v : Term) :=
  (∀ i, v ≠ .var i) ∧
    (2 ≤ occurrences 0 b ∨ (occurrences 0 b = 0 ∧ 0 < freeWidth v))

theorem boundary (e : Hit b v m n) (operand : F1.Typable v)
    (loss : ¬ Scoped m n) : Hard b v := by
  constructor
  · rintro i rfl
    exact loss (variable_restore e)
  · by_cases one : occurrences 0 b = 1
    · exact (loss (e.lift (fun wf _ typed => linear_beta one typed wf))).elim
    by_cases cl : freeWidth v = 0
    · by_cases zero : occurrences 0 b = 0
      · have old := closed_first operand cl
        exact (loss (e.lift (fun wf _ typed =>
          erasing_expansion (.beta b zero cl) old typed wf))).elim
      exact .inl (by omega)
    omega

/-- Every single contraction in a critical TLCA term must meet this
restriction, including contractions below a local lambda. -/
theorem critical (h : Critical m) (e : Hit b v m n) : Hard b v := by
  obtain ⟨u,child,path⟩ := e.inside
  exact boundary e (h.subterm child path) fun back =>
    h.fails (back.typable (h.smaller _ (.step e.step)))

/-- Choose a redex whose two children are beta-normal. -/
theorem innermost (m : Term) : redexes m = 0 ∨
    ∃ b v n, Hit b v m n ∧ redexes b = 0 ∧ redexes v = 0 := by
  induction m with
  | var => exact .inl rfl
  | lam b ih =>
    rcases ih with norm | ⟨a,v,n,h,x,y⟩
    · exact .inl norm
    · exact .inr ⟨_,_,_,.lam h,x,y⟩
  | app f u ihf ihu =>
    rcases ihf with nf | ⟨a,v,n,h,x,y⟩
    · rcases ihu with nu | ⟨a,v,n,h,x,y⟩
      · cases f with
        | lam b => exact .inr ⟨b,u,_,.beta,nf,nu⟩
        | var | app =>
          left
          change 0 + redexes _ + redexes u = 0
          rw [nf,nu]
      · exact .inr ⟨_,_,_,.right h,x,y⟩
    · exact .inr ⟨_,_,_,.left h,x,y⟩

/-- An equivalent test of the full statement. Restore some F₁ typing
at a single innermost contraction under the indicated hypotheses. -/
theorem collapse_iff : (∀ m, Omega.Typable m → F1.Typable m) ↔
    ∀ b v m n, Hit b v m n → redexes b = 0 → redexes v = 0 →
      Hard b v → (∀ {a u z}, Hit a u m z → Hard a u) →
      Omega.Typable m → (∀ z, Below z m → F1.Typable z) → F1.Typable n → F1.Typable m := by
  constructor
  · exact fun all _ _ m _ _ _ _ _ _ src _ _ => all m src
  · intro solve m src
    apply Classical.byContradiction
    intro bad
    obtain ⟨b,u,vs,_,h⟩ := exists_critical_head ⟨m,src,bad⟩
    apply h.fails
    rcases innermost (Splice.apps (.app (.lam b) u) vs) with norm | ⟨x,v,n,e,l,r⟩
    · exact normal_typable norm
    exact solve _ _ _ _ e l r (critical h e) (fun hit => critical h hit)
      h.source h.smaller (h.smaller _ (.step e.step))

end FrontierResearch.Lowering.ProbeSingleStep
