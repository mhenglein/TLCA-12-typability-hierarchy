import FrontierResearch.Lowering.CriticalHead

namespace IndependentClient

open FrontierResearch
open FrontierResearch.Problem5
open FrontierResearch.Problem5.Omega
open FrontierResearch.Lowering
open FrontierResearch.Lowering.Subject
open FrontierResearch.Lowering.ConstantConstructorJoin
open FrontierResearch.Lowering.FixedOperator

abbrev U : Ty := Rigid.unitTy

theorem u_kind : HasKind [] U .star :=
  .all (.arr (.var rfl) (.var rfl))

/- A closed source-typable term whose only beta step is genuinely under the
   outer lambda: λx.(λy.y) x -> λx.x. -/
def underLam : Term :=
  .lam (.app (.lam (.var 0)) (.var 0))

theorem underLam_source : HasType [] [] underLam (.arr U U) := by
  have x : HasType [] [U] (.var 0) U := .var rfl u_kind
  have id : HasType [] [U] (.lam (.var 0)) (.arr U U) :=
    .lam u_kind (.var rfl u_kind)
  have body : HasType [] [U] (.app (.lam (.var 0)) (.var 0)) U :=
    .app id x
  exact .lam u_kind body

theorem underLam_step : Step underLam (.lam (.var 0)) := by
  exact .lam (.beta (.var 0) (.var 0))

theorem underLam_strong : TermCandidates.Strong underLam :=
  OmegaNormalization.strong underLam_source (by simp)

theorem underLam_normalizes : TermCandidates.Normalizes underLam :=
  OmegaNormalization.normalizes underLam_source (by simp)

def openRedex : Term := .app (.lam (.var 0)) (.var 0)

theorem openRedex_source : HasType [] [U] openRedex U := by
  have x : HasType [] [U] (.var 0) U := .var rfl u_kind
  have id : HasType [] [U] (.lam (.var 0)) (.arr U U) :=
    .lam u_kind (.var rfl u_kind)
  exact .app id x

theorem openRedex_strong : TermCandidates.Strong openRedex :=
  OmegaNormalization.strong openRedex_source (by
    intro t ht
    have same : t = U := by simpa using ht
    exact same ▸ u_kind)

/- The same non-normal closed inhabitant is used below at a Leibniz operand.
   Its root beta redex is retained, so this checks the theorem on a nonnormal
   subject with a genuine root contraction. -/
def leibnizTy (c d : Ty) : Ty := ConstantConstructorJoin.arg c d

theorem leibniz_kind {d : List Kind} {c e : Ty}
    (hc : HasKind d c .star) (he : HasKind d e .star) :
    HasKind d (leibnizTy c e) .star := by
  exact HasKind.all (HasKind.arr
    (HasKind.app (HasKind.var (d := Rigid.unary :: d) (i := 0) rfl)
      (ProducersSyntax.omega_rename hc (fun h => h)))
    (HasKind.app (HasKind.var (d := Rigid.unary :: d) (i := 0) rfl)
      (ProducersSyntax.omega_rename he (fun h => h))))

theorem leibniz_nonnormal_source {d : List Kind} {c e : Ty}
    (hc : HasKind d c .star) (he : HasKind d e .star)
    (eqce : Conv c e) :
    HasType d []
      (.app (.lam (.var 0)) Term.identity)
      (leibnizTy c e) := by
  have idArg : HasType d [] Term.identity (leibnizTy c e) :=
    (LeibnizOperand.identity_iff hc he).mpr eqce
  have pKind : HasKind d (leibnizTy c e) .star := leibniz_kind hc he
  have outer : HasType d [] (.lam (.var 0))
      (.arr (leibnizTy c e) (leibnizTy c e)) :=
    .lam pKind (.var rfl pKind)
  exact .app outer idArg

theorem nonnormal_root_step :
    Step (.app (.lam (.var 0)) Term.identity) Term.identity := by
  exact .beta (.var 0) Term.identity

theorem leibniz_nonnormal_reduct {d : List Kind} {c e : Ty}
    (hc : HasKind d c .star) (he : HasKind d e .star)
    (eqce : Conv c e) :
    Steps (.app (.lam (.var 0)) Term.identity) Term.identity ∧ Conv c e := by
  exact (OmegaNormalization.leibniz
    (leibniz_nonnormal_source hc he eqce) hc he)

/- Free type variables are allowed in the kind context while the subject stays
   closed. This is the concrete #96 boundary case. -/
theorem open_kind_context_client :
    let c : Ty := .var 0
    Steps (.app (.lam (.var 0)) Term.identity) Term.identity ∧
      Conv c c := by
  dsimp
  exact leibniz_nonnormal_reduct
    (HasKind.var (d := [.star]) (i := 0) rfl)
    (HasKind.var (d := [.star]) (i := 0) rfl) .refl

/- Explicit client applications of both directions of each global iff. -/
example :
    (∀ m, Omega.Typable m → F1.Typable m) →
      (∀ {m n}, Omega.Typable m → Step m n → F1.Typable n → F1.Typable m) := by
  exact (OmegaNormalization.collapse_iff_expansion).mp

example :
    (∀ {m n}, Omega.Typable m → Step m n → F1.Typable n → F1.Typable m) →
      (∀ m, Omega.Typable m → F1.Typable m) := by
  exact (OmegaNormalization.collapse_iff_expansion).mpr

example :
    (∀ m, Omega.Typable m → F1.Typable m) →
      (∀ b u vs, 2 ≤ occurrences 0 b →
        Omega.Typable (Splice.apps (.app (.lam b) u) vs) →
        (∀ n, CriticalHead.Below n (Splice.apps (.app (.lam b) u) vs) →
          F1.Typable n) →
        F1.Typable (Splice.apps (.app (.lam b) u) vs)) := by
  exact (CriticalHead.collapse_iff_duplicating_heads).mp

example :
    (∀ b u vs, 2 ≤ occurrences 0 b →
      Omega.Typable (Splice.apps (.app (.lam b) u) vs) →
      (∀ n, CriticalHead.Below n (Splice.apps (.app (.lam b) u) vs) →
        F1.Typable n) →
      F1.Typable (Splice.apps (.app (.lam b) u) vs)) →
      (∀ m, Omega.Typable m → F1.Typable m) := by
  exact (CriticalHead.collapse_iff_duplicating_heads).mpr

example (counter : ∃ m, Omega.Typable m ∧ ¬ F1.Typable m) :
    ∃ b u vs, 2 ≤ occurrences 0 b ∧
      CriticalHead.Critical (Splice.apps (.app (.lam b) u) vs) :=
  CriticalHead.exists_critical_head counter

example (h : CriticalHead.Critical m) (path : SmallestWitness.Descendant z m) (strict : z ≠ m) :
    F1.Typable z := by
  cases path with
  | here => exact (strict rfl).elim
  | lam p => exact h.subterm .body p
  | left p => exact h.subterm .function p
  | right p => exact h.subterm .argument p

#print axioms OmegaNormalization.strong
#print axioms OmegaNormalization.normalizes
#print axioms OmegaNormalization.leibniz
#print axioms OmegaNormalization.leibniz_inhabited_iff
#print axioms OmegaNormalization.collapse_iff_expansion
#print axioms OmegaConstructorModel.interp_subst
#print axioms OmegaConstructorModel.interp_conv
#print axioms TermCandidates.abstraction
#print axioms TermCandidates.Strong.normalizes
#print axioms CriticalHead.exists_critical_head
#print axioms CriticalHead.Critical.head_redex
#print axioms CriticalHead.Critical.after_steps
#print axioms CriticalHead.Critical.subterm
#print axioms CriticalHead.collapse_iff_duplicating_heads

end IndependentClient
