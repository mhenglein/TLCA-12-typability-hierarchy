import TLCA12
import TLCA12.RankedInput

namespace TLCA12

open FrontierResearch.Problem5
open FrontierResearch.Problem5.Omega
open FomegaCollapse

/-- Peng's first endomorphism witness, read back into the project's raw
syntax. In named variables this is λz f k. k (z N) (z (λx. f (f x))) (f K).
N and K are the local Church two and kestrel. -/
def m₁ : Term :=
  .lam (.lam (.lam
    (.app (.app (.app (.var 0)
      (.app (.var 2) Term.two))
      (.app (.var 2)
        (.lam (.app (.var 2) (.app (.var 2) (.var 0))))))
      (.app (.var 1) Term.kestrel))))

/-- This is the exact untyped term used by the upstream hierarchy witness at
index one. The equality holds by definition. -/
theorem encode_m₁ : encodeTerm m₁ = Tm.witness 1 := by rfl

/-- Read an intrinsically kinded constructor into the raw Fω kind judgment. -/
theorem readKinded {V : List FomegaCollapse.Kind} {k : FomegaCollapse.Kind}
    (a : FomegaCollapse.Con V k) :
    HasKind (V.map readKind) (read a) (readKind k) := by
  induction a with
  | var x => exact .var (idx_lookup x)
  | ap _ _ ihf ihx => exact .app ihf ihx
  | lam _ ih => exact .abs ih
  | arr _ _ ihf ihx => exact .arr ihf ihx
  | all _ _ ih => exact .all ih

/-- The source assignment rules, including weakening under generalization and
raw constructor conversion, survive the read operation. -/
theorem readOmega {V : List FomegaCollapse.Kind} {Γ : FomegaCollapse.OCtx V}
    {m : FomegaCollapse.Tm} {a : FomegaCollapse.Con V .star}
    (h : FomegaCollapse.Omega Γ m a) :
    HasType (V.map readKind) (Γ.map read) (readTerm m) (read a) := by
  induction h with
  | var hΓ =>
    exact .var (by simp [List.getElem?_map, hΓ]) (readKinded _)
  | ap _ _ ihf ihx => exact .app ihf ihx
  | lam _ ih => exact .lam (readKinded _) ih
  | @gen _ Γ _ i _ _ ih =>
    rw [readWK Γ i] at ih
    exact .gen ih
  | inst _ _ ih =>
    rw [readOpen]
    exact .inst ih (readKinded _)
  | conv _ e ih =>
    exact .conv ih (readConv e) (readKinded _)

/-- Endomorphism predicates quantify over every constructor-kind context. The
term context is empty because M₁ is closed. -/
def OmegaEndo (m : Term) : Prop :=
  ∃ (d : List Omega.Kind) (a : Omega.Ty),
    HasKind d a .star ∧ HasType d [] m (.arr a a)

def F1Endo (m : Term) : Prop :=
  ∃ (d : List Omega.Kind) (a : Omega.Ty),
    F1.HasKind d a .star ∧ F1.HasType d [] m (.arr a a)

/-- The positive source proof is `Positive.witness 1` from the upstream
hierarchy, whose result is an endomorphism at order two. -/
theorem m₁_omega_endo : OmegaEndo m₁ := by
  refine ⟨[], read (Positive.sigma 1 []), ?_, ?_⟩
  · simpa [readKind] using (readKinded (Positive.sigma 1 []))
  have h := readOmega (Positive.witness 1).omega
  rw [← encode_m₁] at h
  rw [read_encode] at h
  exact h

/-- The same raw subject has an ordinary local F₁ typing in the empty
term context. The endomorphism constraint has been dropped. -/
theorem m₁_f1_closed : ∃ b, F1.HasType [.star] [] m₁ b := by
  obtain ⟨_, _, _, h⟩ := m₁_omega_endo
  obtain ⟨g, b, len, _, out⟩ := TLCA12.lower (by simp) h
  have empty : g = [] := List.length_eq_zero_iff.mp len
  exact ⟨b, empty ▸ out⟩

theorem m₁_f1_typable : F1.Typable m₁ := by
  obtain ⟨b, h⟩ := m₁_f1_closed
  exact ⟨[.star], [], b, ⟨F1.firstKind_star, trivial⟩, by simp, h⟩

/-- A local F₁ endomorphism would read to an order-one `Ranked` endomorphism.
`representFits` supplies the same constructor on both endpoints, and the
upstream `witness_not_endAt 1` rules that out in every intrinsic context. -/
theorem m₁_no_f1_endo : ¬ F1Endo m₁ := by
  rintro ⟨d, a, ha, h⟩
  obtain ⟨c, hc, hr⟩ := encodeRanked h [] (by simp)
  obtain ⟨b, hb, _⟩ := representFits ha
  change FomegaCollapse.Con (d.map encodeKind) .star at b
  have he : c = .arr b b := by
    apply read_injective
    rw [hc]
    simp only [read]
    exact congrArg (fun t => Omega.Ty.arr t t) hb.symm
  rw [he, encode_m₁] at hr
  exact witness_not_endAt 1 ⟨_, b, hr⟩

/-- As a positive control, the identity has an F₁ endomorphism type. -/
theorem identity_f1_endo : F1Endo Term.identity := by
  refine ⟨[.star], .var 0, .var rfl, ?_⟩
  exact .lam (.var rfl) (.var rfl (.var rfl))

end TLCA12
