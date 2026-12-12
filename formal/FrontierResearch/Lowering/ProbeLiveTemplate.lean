import FrontierResearch.Lowering.ProbeLiveHead
import FrontierResearch.Lowering.QuantifiedClients

/-! Requests may place their distinguished proper variable at different
positions under different prefixes. The answer must be a common expression
in that variable alone. -/
namespace FrontierResearch.Lowering.ProbeLiveTemplate

open Problem5 Problem5.Omega ArrowPrefixes ProbeSelfInput
open OpenObservations FiniteClients BinderMaps ConversionCore

structure Request where
  kinds : List Kind
  index : Nat
  output : Ty
  first : F1.FirstContext kinds
  slot : kinds[index]? = some .star
  ok : F1.HasKind kinds output .star

def Request.type (r : Request) :=
  quantify r.kinds (.arr (.var r.index) r.output)

theorem Request.proper (r : Request) : F1.HasKind [] r.type .star := by
  apply quant_kind r.first
  rw [List.append_nil]
  exact .arr (.var r.slot) r.ok

def Answers (b : Ty) (r : Request) :=
  Conv (b.subst (oneSub (.var r.index))) r.output

private theorem compose (hb : HasKind [k] b .star) (x : Ty) (s : Nat → Ty) :
    (b.subst (prefixSub [x])).subst s = b.subst (prefixSub [x.subst s]) := by
  rw [tySS]
  apply Shared.scoped_sub hb
  intro i j pos
  cases i with
  | zero => rfl
  | succ => simp at pos

private theorem constant_sub (k : Kind) (x : Ty) (s : Nat → Ty) :
    (liveConstant k x).subst s = liveConstant k (x.subst s) := by
  induction k generalizing x s with
  | star => rfl
  | arr i j _ ih =>
    simp only [liveConstant,Ty.subst]
    rw [ih,tySR,tyRS]
    rfl

/-- Transfer the output of one reference request to any other request,
retaining the chosen variable and discarding all other parameters. -/
theorem recover {family : Request → Prop} (hk : F1.FirstKind k)
    (kp : HasKind [] p .star) (hp : Has [k] p)
    (serve : ∀ r, family r → HasType [] [p] (.var 0) r.type) :
    ∃ b, F1.HasKind [.star] b .star ∧ ∀ r, family r → Answers b r := by
  by_cases any : ∃ r, family r
  · obtain ⟨x,mem⟩ := any
    obtain ⟨a,b,kp',eq⟩ := ProbeWidth.expose kp hp
    have ka : HasKind [k] a .star := by cases kp' with | all body => exact LocalTrace.left body
    have kb : HasKind [k] b .star := by cases kp' with | all body => exact LocalTrace.right body
    let s := fun (i : Nat) => if i = x.index then Ty.var 0 else
      LookupHeads.firstConstant (x.kinds[i]?.getD .star) Rigid.unitTy
    have kt : F1.HasKind [.star] (x.output.subst s) .star := by
      apply F1.Boundary.kind_subst x.ok
      intro i j pos fj
      by_cases same : i = x.index
      · subst i
        rw [x.slot] at pos
        cases pos
        simp only [s,if_pos rfl]
        exact .var rfl
      · simp only [s,if_neg same,pos,Option.getD_some]
        exact LookupHeads.firstConstant_kind (.all (.arr (.var rfl) (.var rfl))) fj
    have answer := ProbeLiveHead.response hk kp ka eq x.slot x.proper (serve x mem)
    have first := Rigid.raw_sub answer.sym s
    rw [compose kb,constant_sub,Ty.subst] at first
    have sx : s x.index = .var 0 := by simp [s]
    rw [sx] at first
    refine ⟨_,kt,?_⟩
    intro r hr
    have next := Rigid.raw_sub first (oneSub (.var r.index))
    rw [compose kb,constant_sub] at next
    exact next.trans (ProbeLiveHead.response hk kp ka eq r.slot r.proper (serve r hr))
  · exact ⟨.var 0,.var rfl,fun r hr => (any ⟨r,hr⟩).elim⟩

private theorem sub_kind (hb : F1.HasKind [.star] b .star) (kx : F1.HasKind d x .star) :
    F1.HasKind d (b.subst (oneSub x)) .star := by
  apply F1.Boundary.kind_subst hb
  intro i j pos _
  cases i with
  | zero => cases pos; exact kx
  | succ => simp at pos

private theorem one_eq (x : Ty) : oneSub x = prefixSub [x] := by
  funext i
  cases i <;> rfl

/-- Instantiate F at the constant returning the request's variable.
The input and all occurrences within the template are recovered together. -/
theorem supply (hk : F1.FirstKind k) (hb : F1.HasKind [.star] b .star) :
    ∃ p, F1.HasKind [] p .star ∧ Has [k] p ∧
      ∀ r : Request, Answers b r → F1.HasType [] [p] (.var 0) r.type := by
  letI := hk
  let x := applyBottom k (.var 0)
  have kx : F1.HasKind [k] x .star := applyBottom_kind hk (.var rfl)
  let p := Ty.all k (.arr x (b.subst (oneSub x)))
  have kp : F1.HasKind [] p .star := .all (.arr kx (sub_kind hb kx))
  refine ⟨p,kp,⟨_,_,.refl⟩,?_⟩
  intro r h
  apply QuantifiedClients.close_lookup r.first kp
  have kv : F1.HasKind r.kinds (.var r.index) .star := .var r.slot
  have inst := F1.HasType.inst (F1.HasType.var (g := [p]) (i := 0) rfl (Shared.closed_kind kp))
    (liveConstant_kind hk kv)
  apply F1.HasType.conv inst _ (.arr kv r.ok)
  apply ConversionReflection.reflect_conv (F1.Boundary.typing_is_proper inst) (.arr kv r.ok)
  let s := oneSub (liveConstant k (.var r.index))
  have eq : Conv (x.subst s) (.var r.index) := slot_conversion hk rfl
  apply Conv.arr eq
  change Conv ((b.subst (oneSub x)).subst s) r.output
  rw [one_eq,compose (F1.Embedding.hasKind_embed hb)]
  apply Conv.trans _ (show Conv (b.subst (oneSub (.var r.index))) _ from h)
  apply ConversionReflection.subst_congr
  intro i
  cases i with
  | zero => exact eq
  | succ => exact .refl

theorem exact_iff (family : Request → Prop) (hk : F1.FirstKind k) :
    (∃ p, HasKind [] p .star ∧ Has [k] p ∧
      ∀ r, family r → HasType [] [p] (.var 0) r.type) ↔
    (∃ b, F1.HasKind [.star] b .star ∧ ∀ r, family r → Answers b r) := by
  constructor
  · rintro ⟨p,kp,hp,use⟩
    exact recover hk kp hp use
  · rintro ⟨b,kb,h⟩
    obtain ⟨p,kp,hp,use⟩ := supply hk kb
    exact ⟨p,F1.Embedding.hasKind_embed kp,hp,fun r hr =>
      F1.Embedding.hasType_embed (use r (h r hr))⟩

end FrontierResearch.Lowering.ProbeLiveTemplate
