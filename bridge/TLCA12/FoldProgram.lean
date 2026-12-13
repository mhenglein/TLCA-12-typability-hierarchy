import TLCA12.FoldLayout
import TLCA12.FoldTuple

/-! Two groups of let binders isolate the input and output types.
The output declarations need not be products in a converse typing. -/
namespace TLCA12.Offset.Fold.Layout
open FomegaCollapse Network

variable {X E V : Type} {G : Diagram V E X} (p : Layout G) {K : List Kind}
  {r : Nat} {Γ : OCtx K} {A : Con K .star}

def readAt (v : V) (i : Fin (p.arity v)) : Tm :=
  project (p.tag v i).val (.var (p.slot v i))

def program (m : p.Cell → Tm) (v : V) : Tm :=
  bind (G.slots v).length (List.ofFn (p.readAt v))
    (bind (p.arity v) (List.ofFn (fun j => m ⟨v,j⟩)) (pack (p.width v)))

theorem local_iff (m : p.Cell → Tm) (v : V) (size : Γ.length = (G.slots v).length) :
    Ranked r Γ (p.program m v) A ↔
    ∃ (U : Fin (p.arity v) → Con K .star) (T : Fin (p.width v) → Con K .star),
      (∀ i, Ranked r Γ (p.readAt v i) (U i)) ∧
      (∀ j, Ranked r (List.ofFn U) (m ⟨v,j⟩) (T j)) ∧
      Ranked r (List.ofFn T) (pack (p.width v)) A := by
  rw [program,bind_iff size]
  constructor
  · rintro ⟨inputs,reads,body⟩
    obtain ⟨U,rfl,projs⟩ := unpack reads
    obtain ⟨outputs,writes,prod⟩ := (bind_iff (List.length_ofFn (f := U))).mp body
    obtain ⟨T,rfl,parts⟩ := unpack writes
    exact ⟨U,T,projs,parts,prod⟩
  · rintro ⟨U,T,projs,parts,prod⟩
    exact ⟨List.ofFn U,fields projs,(bind_iff (by simp)).mpr ⟨List.ofFn T,fields parts,prod⟩⟩

variable {p} {m : p.Cell → Tm}

def group (p : Layout G) (T : p.Cell → Con K .star) (v : V) : OCtx K :=
  List.ofFn (fun j => T ⟨v,j⟩)

theorem forward (h : AtOrder r p.expand.d (fun c => some (m c))) :
    AtOrder r G.d (fun v => some (p.program m v)) := by
  obtain ⟨K,T,typed⟩ := h
  have fit (v : V) : ∀ P ∈ p.group T v, P.Fits r := by
    intro P hp
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hp
    exact (typed _).1
  let C (v : V) := packTy (p.group T v)
  refine ⟨K,C,fun v => ⟨pack_fits (fit v),?_⟩⟩
  intro t eq
  cases eq
  refine (p.local_iff _ _ (by simp [Diagram.d])).mpr
    ⟨fun i => T (p.source v i),fun j => T ⟨v,j⟩,?_,?_,?_⟩
  · intro i
    let u := G.src (p.port v i)
    have atI : (p.group T u)[(p.tag v i).val]? = some (T (p.source v i)) :=
      Fold.get (fun j => T ⟨u,j⟩) (p.tag v i)
    apply project_typed (fit u) atI
    exact .var (by simp [Diagram.d,List.getElem?_map,p.get,u,C]) (pack_fits (fit u))
  · intro j
    simpa only [Diagram.d,expand,List.map_ofFn,Function.comp_def]
      using (typed ⟨v,j⟩).2 _ rfl
  · simpa only [C,group,List.length_ofFn] using pack_typed (fit v)

end TLCA12.Offset.Fold.Layout
