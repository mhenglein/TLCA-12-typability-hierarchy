import FrontierResearch.Lowering.MixedSchemeTransport

/-! The two occurrences of e in (λe.λk.k e e) (λf.λx.f x) choose different
X after e's mixed declaration has been fixed. Both calls use H(F) = F U. -/
namespace FrontierResearch.Lowering.MixedSchemeClients
open Problem5 Problem5.Omega MixedSchemeTransport

abbrev supplier := Term.lam (.lam (.app (.var 1) (.var 0)))
private abbrev u := Rigid.unitTy
private abbrev body : Ty := .arr (.arr (.var 1) (.app (.var 0) (.var 2))) (.arr (.var 1) (.app (.var 0) (.var 2)))
abbrev declaration : Ty := .all .star (slots body)
abbrev original : Ty := .all .star (source body)

private theorem ku : F1.HasKind [] u .star := .all (.arr (.var rfl) (.var rfl))

private theorem under_x : F1.HasType [.star] [] supplier (slots body) := by
  have ka : F1.HasKind [Rigid.unary,.star,.star] (.var 1) .star := .var rfl
  have kf := F1.HasKind.arr ka (F1.HasKind.app (F1.HasKind.var (i := 0) (k := Rigid.unary) rfl)
    (F1.HasKind.var (i := 2) rfl))
  exact .gen (.gen (.lam kf (.lam ka (.app (.var (i := 1) rfl kf) (.var rfl ka)))))

theorem supplier_types : HasType [] [] supplier original ∧ F1.HasType [] [] supplier declaration :=
  ⟨.gen (recover (F1.Embedding.hasType_embed under_x)),.gen under_x⟩

private def argument (second : Bool) : Ty := if second then .arr u u else u
def request (second : Bool) : Ty :=
  let f := Ty.arr u (argument second)
  .arr f f

private theorem karg (which : Bool) : F1.HasKind [] (argument which) .star := by
  cases which <;> first | exact ku | exact .arr ku ku

private theorem krequest (which : Bool) : F1.HasKind [] (request which) .star :=
  .arr (.arr ku (karg which)) (.arr ku (karg which))

/-- X is U or U→U. Specialize the one source declaration at H(F)=F U.
In the lower declaration choose A=U and S=I in both occurrences. -/
theorem calls (which : Bool) : HasType [] [original] (.var 0) (request which) ∧
    F1.HasType [] [declaration] (.var 0) (request which) := by
  have kh : HasKind [] (.abs Rigid.unary (.app (.var 0) u)) Rigid.high :=
    .abs (.app (.var rfl) (ProducersSyntax.omega_closed (F1.Embedding.hasKind_embed ku)))
  have high := HasType.inst (.inst (.var (i := 0) (g := [original]) rfl (LocalKinding.proper supplier_types.1))
    (F1.Embedding.hasKind_embed (karg which))) kh
  have kid : F1.HasKind [] Conversion.identity Rigid.unary := .abs (.var rfl)
  have low := F1.HasType.inst (.inst (.inst (.var (i := 0) (g := [declaration]) rfl
    (F1.Boundary.typing_is_proper supplier_types.2)) (karg which)) ku) kid
  constructor
  · apply HasType.conv high _ (F1.Embedding.hasKind_embed (krequest which))
    cases which <;> exact ConversionKeys.passes_conv 4 _
  · apply F1.HasType.conv low _ (krequest which)
    apply ConversionReflection.reflect_conv (F1.Boundary.typing_is_proper low) (krequest which)
    cases which <;> exact ConversionKeys.passes_conv 1 _

/-- Both occurrences are inside the checked closed program, and their proper
types are distinct beta-normal forms. -/
theorem whole_program :
    let term := Term.app (.lam IdentityClientTraces.twoUseBody) supplier
    let result := Ty.arr (.arr (request false) (.arr (request true) u)) u
    HasType [] [] term result ∧ F1.HasType [] [] term result ∧ ¬ Conv (request false) (request true) := by
  obtain ⟨src,low⟩ := supplier_types
  have kl := F1.Boundary.typing_is_proper low
  obtain ⟨trace,covered⟩ := IdentityClientTraces.two_uses (LocalKinding.proper src)
    (krequest false) (krequest true) ku (calls false).1 (calls true).1
  have bodyLow := IdentityClientTraces.replay (e := [declaration]) covered kl trivial rfl (by
    intro j b ne look
    cases j with
    | zero => exact (ne rfl).elim
    | succ j => exact look) (by
    intro r hr
    rcases List.mem_cons.mp hr with rfl | rest
    · exact (calls false).2
    · obtain rfl := List.mem_singleton.mp rest
      exact (calls true).2)
  refine ⟨.app (.lam (LocalKinding.proper src) trace.typing) src,.app (.lam kl bodyLow) low,?_⟩
  intro eq
  exact (by decide : request false ≠ request true)
    (ObserverPairs.same_normal ((ConversionKeys.isNormal_iff _).mp (by decide))
      ((ConversionKeys.isNormal_iff _).mp (by decide)) eq)

end FrontierResearch.Lowering.MixedSchemeClients
