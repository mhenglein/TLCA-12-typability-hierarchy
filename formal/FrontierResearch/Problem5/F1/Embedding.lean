import FrontierResearch.Problem5.F1.Q010

namespace FrontierResearch.Problem5.F1.Embedding

open FrontierResearch.Problem5
open Omega
open Q010

/-- Every F1 kinding derivation is an Fω kinding derivation. -/
theorem hasKind_embed {d : List Kind} {t : Ty} {k : Kind}
    (h : HasKind d t k) : Omega.HasKind d t k := by
  induction h with
  | var h => exact .var h
  | arr ha hb iha ihb => exact .arr iha ihb
  | all hb ih => exact .all ih
  | abs hb ih => exact .abs ih
  | app hf ha ihf iha => exact .app ihf iha

/-- Every restricted conversion is an Fω conversion. -/
theorem conv_embed {d : List Kind} {k : Kind} {a b : Ty}
    (h : Conv d k a b) : Omega.Conv a b := by
  induction h with
  | refl _ => exact .refl
  | sym h ih => exact .sym ih
  | trans h₁ h₂ ih₁ ih₂ => exact .trans ih₁ ih₂
  | beta _ _ _ => exact .beta
  | arr h₁ h₂ ih₁ ih₂ => exact .arr ih₁ ih₂
  | all h ih => exact .all ih
  | abs h ih => exact .abs ih
  | app h₁ h₂ ih₁ ih₂ => exact .app ih₁ ih₂

/-- Every F1 typing derivation is an Fω typing derivation of the same subject. -/
theorem hasType_embed {d : List Kind} {g : List Ty} {m : Term} {a : Ty}
    (h : HasType d g m a) : Omega.HasType d g m a := by
  induction h with
  | var hg hk => exact .var hg (hasKind_embed hk)
  | lam hk hm ihm => exact .lam (hasKind_embed hk) ihm
  | app hf hu ihf ihu => exact .app ihf ihu
  | gen hm ih => exact .gen ih
  | inst hm ha ihm => exact .inst ihm (hasKind_embed ha)
  | conv hm hc hb ihm =>
      exact .conv ihm (conv_embed hc) (hasKind_embed hb)

theorem typable_embed {m : Term} : Typable m → Omega.Typable m := by
  rintro ⟨d, g, a, hctx, hterms, hm⟩
  refine ⟨d, g, a, ?_, hasType_embed hm⟩
  intro t ht
  exact hasKind_embed (hterms t ht)

/-- The complete numeral-family certificate embeds in the unrestricted calculus. -/
theorem numeralPairKTyping_embed (m n : Nat) :
    Omega.HasType [] [] (.app (.app (numeral m) (numeral n)) Term.kestrel)
      (.all .star (.arr (.var 0)
        (Q010.arrows (.var 0) (n ^ m)))) :=
  hasType_embed (Q010.numeralPairKTyping m n)

end FrontierResearch.Problem5.F1.Embedding
