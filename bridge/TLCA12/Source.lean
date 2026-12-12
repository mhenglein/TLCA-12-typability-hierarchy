import TLCA12.Conversion

/-! Map every raw Fω judgment to an intrinsically kinded one.
Every assumption, including each unused slot, is represented in order. -/
namespace TLCA12
open FrontierResearch.Problem5 FrontierResearch.Problem5.Omega
open FomegaCollapse (KVar Con OCtx)

variable {d : List Kind} {g : List Ty} {a : Ty} {k : Kind} {m : Term}

private theorem lookup {i : Nat} (h : d[i]? = some k) :
    ∃ x : KVar (d.map encodeKind) (encodeKind k), idx x = i := by
  induction d generalizing i with
  | nil => simp at h
  | cons j d ih =>
    cases i with
    | zero =>
      simp at h
      subst k
      exact ⟨.top, rfl⟩
    | succ i =>
      obtain ⟨x, rfl⟩ := ih (i := i) h
      exact ⟨.old x, rfl⟩

theorem represent (h : HasKind d a k) :
    ∃ c : Con (d.map encodeKind) (encodeKind k), read c = a := by
  induction h with
  | var h =>
    obtain ⟨x, rfl⟩ := lookup h
    exact ⟨.var x, rfl⟩
  | arr _ _ ih jh =>
    obtain ⟨a, rfl⟩ := ih
    obtain ⟨b, rfl⟩ := jh
    exact ⟨.arr a b, rfl⟩
  | app _ _ ih jh =>
    obtain ⟨f, rfl⟩ := ih
    obtain ⟨x, rfl⟩ := jh
    exact ⟨.ap f x, rfl⟩
  | all _ ih =>
    obtain ⟨b, rfl⟩ := ih
    exact ⟨.all _ b, congrArg (fun k => Ty.all k (read b)) (read_encodeKind _)⟩
  | abs _ ih =>
    obtain ⟨b, rfl⟩ := ih
    exact ⟨.lam b, by simp only [read, read_encodeKind]⟩

private theorem proper (h : HasKind d a .star) :
    ∃ c : Con (d.map encodeKind) .star, read c = a := represent h

theorem representCtx (h : ∀ t ∈ g, HasKind d t .star) :
    ∃ Γ : OCtx (d.map encodeKind), Γ.map read = g := by
  induction g with
  | nil => exact ⟨[], rfl⟩
  | cons a g ih =>
    obtain ⟨b, hb⟩ := proper (h a (by simp))
    obtain ⟨Γ, hΓ⟩ := ih fun t ht => h t (List.mem_cons_of_mem _ ht)
    exact ⟨b :: Γ, by rw [List.map_cons, hb, hΓ]⟩

theorem encodeTyping (h : HasType d g m a) (Γ : OCtx (d.map encodeKind)) (e : Γ.map read = g) :
    ∃ c : Con (d.map encodeKind) .star, read c = a ∧ FomegaCollapse.Omega Γ (encodeTerm m) c := by
  induction h with
  | var h _ =>
    rw [← e, List.getElem?_map] at h
    obtain ⟨c, hc, he⟩ := Option.map_eq_some_iff.mp h
    exact ⟨c, he, .var hc⟩
  | lam ha _ ih =>
    obtain ⟨b, rfl⟩ := proper ha
    obtain ⟨c, rfl, hc⟩ := ih (b :: Γ) (by rw [List.map_cons, e])
    exact ⟨.arr b c, rfl, .lam hc⟩
  | app _ _ ih jh =>
    obtain ⟨f, ef, hf⟩ := ih Γ e
    obtain ⟨x, ex, hx⟩ := jh Γ e
    cases f <;> simp [read] at ef
    cases read_injective (ef.1.trans ex.symm)
    exact ⟨_, ef.2, .ap hf hx⟩
  | @gen i _ _ _ _ _ ih =>
    obtain ⟨b, rfl, hb⟩ := ih (OCtx.wk Γ (encodeKind i)) (by rw [readWK, e])
    exact ⟨.all _ b, by simp only [read, read_encodeKind], .gen hb⟩
  | inst _ ha ih =>
    obtain ⟨f, ef, hf⟩ := ih Γ e
    cases f <;> simp [read] at ef
    obtain ⟨rfl, rfl⟩ := ef
    have hx := represent ha
    rw [encode_readKind] at hx
    obtain ⟨x, rfl⟩ := hx
    exact ⟨_, readOpen _ x, .inst x hf⟩
  | conv _ hc hb ih =>
    obtain ⟨b, rfl⟩ := proper hb
    obtain ⟨c, rfl, ht⟩ := ih Γ e
    exact ⟨b, rfl, .conv ht (encodeConv hc)⟩

end TLCA12
