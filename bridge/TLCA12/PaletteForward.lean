import TLCA12.PaletteProgram

/-! From a network solution to one ordinary typing. Each function is
closed once, then instantiated at every color. No separation hypothesis
is used in this direction. -/
namespace TLCA12.Offset.Palette
open FomegaCollapse Scheme Network Fold Adapter

variable {C X : Type} {D : Alphabet X} {b k n r : Nat} {K : List Kind}
  {w : Wiring C b k n} {past todo : List (Site C b)} {word : C → List X}
  {ts : Fin b → Fin n → Tm}

private theorem functionType {B A : Con K .star} {m : Tm}
    (S : Action D r K) (fit : B.Fits r) (h : Ranked r [B] m A) :
    ∃ F : Con K .star, Ranked r [] (.lam m) F ∧
      ∀ u, Ranked r [F] (.var 0) (.arr (S.run u B) (S.run u A)) := by
  obtain ⟨W,δ,ρ,bounded,ok,back⟩ := Offset.restrict r K
  let E := Con.arr B A
  have e : E.Fits r := ⟨fit,h.fits⟩
  let F := Scheme.close (E.sub δ)
  have hf : Ranked r ([] : OCtx []) (.lam m) F :=
    bindAll (Γ := []) bounded ((Ranked.lam h fit).sub δ ok)
  refine ⟨_,hf.ren (fromEmpty K),fun u => ?_⟩
  have v : Ranked r [F.ren (fromEmpty K)] (.var 0) (F.ren (fromEmpty K)) :=
    .var rfl (hf.fits.ren _)
  have inst := eliminate (P := E.sub δ) bounded v
    (fun ⦃_⦄ x => S.seq u (ρ x)) (fun ⦃_⦄ x hx => S.bound u (ρ x) hx)
  have eq := congrArg (Con.sub (S.seq u)) (back E e)
  rw [Con.ren_sub] at eq
  rw [eq] at inst
  simpa only [E,Con.sub,Action.seq_eq] using inst

variable [DecidableEq C]

private theorem steps {F : Fin b → Con K .star} {Z : Site C b → Con K .star}
    (next : ∀ past z, (∀ y ∈ deps w z, y ∈ past) →
      Ranked r (context past Z F (bot K)) (call w past z) (Z z))
    (plan : Plan (deps w) past todo) :
    Ranked r (context past Z F (bot K)) (calls w past todo) (bot K) := by
  induction todo generalizing past with
  | nil => exact .var atSpare botFits
  | cons z zs ih =>
    have h := next past z plan.2.1
    exact .ap (.lam (ih plan.2.2) h.fits) h

theorem encode (plan : Plan (deps w) [] todo) (h : Admits D r word w ts) :
    Ordinary r 1 (program w ts todo) := by
  obtain ⟨K,S,U,T,fit,typed,edge⟩ := h
  let B (g : Fin b) := packTy (List.ofFn (U g))
  let A (g : Fin b) := packTy (List.ofFn (T g))
  have f (g : Fin b) : ∃ F : Con K .star, Ranked r [] (.lam (body k (ts g))) F ∧
      ∀ u, Ranked r [F] (.var 0) (.arr (S.run u (B g)) (S.run u (A g))) :=
    functionType S (pack_fits (packed (fit g))) (build (fit g) (typed g))
  obtain ⟨F,fs⟩ := Classical.axiomOfChoice f
  let Z (z : Site C b) := S.run (word z.2) (A z.1)
  have sources (g : Fin b) : Ranked r [bot K] (source k ts g) (F g) :=
    source_iff.mpr (fs g).1
  refine ⟨K,[bot K],bot K,rfl,lets_iff.mpr ⟨_,fields sources,?_⟩⟩
  change Ranked r (context [] Z F (bot K)) _ _
  refine steps ?_ plan
  intro past z ready
  let Γ := context past Z F (bot K)
  have fn := Mismatch.useAt ((fs z.1).2 (word z.2))
    (Ranked.var (Γ := Γ) (atFn z.1) (fs z.1).1.fits)
  apply Ranked.ap fn
  unfold B
  rw [run_pack]
  apply tuple_intro
  apply fields
  intro i
  unfold arg
  cases e : w z i with
  | none =>
    have ok := S.fit (word z.2) (fit z.1 i)
    exact .inst _ (.var atSpare botFits) ok
  | some pair =>
    obtain ⟨y,j⟩ := pair
    have hy := ready y (dependency.mpr ⟨i,j,e⟩)
    have ok (a : Fin n) := S.fit (word y.2) (typed y.1 a).fits
    have hz : Ranked r Γ (.var (past.idxOf y)) (S.run (word y.2) (A y.1)) :=
      .var (atPast (T := Z) hy) (S.fit _ (pack_fits (packed (fun a => (typed y.1 a).fits))))
    unfold A at hz
    rw [run_pack] at hz
    exact Mismatch.useAt (edge z i y j e) (project_typed (packed ok) (Fold.get _ j) hz)

end TLCA12.Offset.Palette
