import TLCA12
import TLCA12.ColorSequent

/-!
Transport colour preservation to the original raw judgments. All names
and unused slots survive. The context may contain unused higher kinds.
-/
namespace TLCA12.Atomic
open FrontierResearch.Problem5 FrontierResearch.Problem5.Omega
open FomegaCollapse (KVar Con)

variable {d : List Kind} {g : List Nat} {m : Term} {i : Nat}

private theorem names (h : ∀ j ∈ g, d[j]? = some .star) :
    ∃ G : List (KVar (d.map encodeKind) .star),
      (G.map Con.var).map read = g.map Ty.var := by
  induction g with
  | nil => exact ⟨[],rfl⟩
  | cons a g ih =>
    obtain ⟨x,hx⟩ := TLCA12.lookup (h a List.mem_cons_self)
    obtain ⟨G,e⟩ := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    exact ⟨x :: G,by
      change Ty.var (idx x) :: (G.map Con.var).map read = Ty.var a :: g.map Ty.var
      rw [hx,e]⟩

theorem lower (g : List Nat) (hg : ∀ j ∈ g, d[j]? = some .star)
    (h : HasType d (g.map Ty.var) m (.var i)) :
    F1.HasType d (g.map Ty.var) m (.var i) := by
  obtain ⟨G,e⟩ := names hg
  obtain ⟨c,eq,src⟩ := encodeTyping h (G.map Con.var) e
  have name : ∃ x, c = Con.var x := by
    cases c <;> simp [read] at eq ⊢
  obtain ⟨x,rfl⟩ := name
  have tgt := lowerRanked ((Color.exactAtoms G x _).mp src)
  rw [read_encode,e,eq,List.map_map] at tgt
  simpa [Function.comp_def,read_encodeKind] using tgt

theorem two {t : Term} (h : HasType [.star,.star] [.var 0,.var 1] t (.var 1)) :
    F1.HasType [.star,.star] [.var 0,.var 1] t (.var 1) :=
  lower [0,1] (by simp) h

theorem repeated :
    F1.HasType [.star,.star] [.var 1,.var 0,.var 1]
      (.app (.lam (.var 0)) (.var 2)) (.var 1) := by
  apply lower [1,0,1] (by simp)
  exact .app (.lam (.var rfl) (.var rfl (.var rfl))) (.var rfl (.var rfl))

end TLCA12.Atomic
