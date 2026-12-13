import TLCA12.AdapterPack

/-! Uniform words allow all declarations to be packed at once.
The spare input and the outputs at external vertices receive bottom
in the forward construction. No such type is assumed in decoding. -/
namespace TLCA12.Offset.Adapter
open FomegaCollapse Scheme Fold Network

variable {V E X : Type} {K : List Kind} {r : Nat} {D : Alphabet X}
  {p : V → Option Tm} {G : Diagram V E X} {S : Action D r K}
  {u v : List X}

structure Uniform (G : Diagram V E X) (u v : List X) : Prop where
  give : ∀ e, G.give e = u
  take : ∀ e, G.take e = v

def input (B : E → Con K .star) : Option E → Con K .star
  | none => bot K
  | some e => B e

def output (p : V → Option Tm) (A : V → Con K .star) : Option V → Con K .star
  | none => bot K
  | some w => match p w with
    | none => bot K
    | some _ => A w

variable (vs : Table V) (es : Table E)

theorem supply {U : Con K .star} (fit : U.Fits r) (S : Action D r K) (u : List X) :
    Ranked r [S.run u (bot K)] (.var 0) U := by
  have eq : S.run u (bot K) = bot K := by
    rw [← S.seq_eq]
    rfl
  rw [eq]
  exact .inst U (.var rfl botFits) fit

theorem forward (same : Uniform G u v) (h : At D r G p) :
    Fits D r u v (body es.n (field G vs es p)) (route (supplier G vs es)) := by
  obtain ⟨K,S,A,B,typed⟩ := h
  let T (j : Fin vs.n) := output p A (vs.item j)
  let U (i : Fin es.n) := input B (es.item i)
  have b (i) : (U i).Fits r := by
    unfold U
    cases es.item i with
    | none => exact botFits
    | some e => exact typed.input e
  have ext : Ranked r (List.ofFn U) (.var (es.index none).val) (bot K) := by
    apply Ranked.var _ botFits
    simp only [Fold.get,U,es.read,input]
  have parts (j) : Ranked r (List.ofFn U) (field G vs es p j) (T j) := by
    unfold T field
    cases vs.item j with
    | none => exact ext
    | some w =>
      cases e : p w with
      | none => simpa [output,e] using ext
      | some t =>
        have g := typed.term w t e
        simp only [output,e]
        apply g.rename (slot G es w)
        intro i R hi
        rw [lookup]
        simp only [U,es.read,input]
        exact hi
  refine ⟨K,S,_,_,pack_fits (packed b),build b parts,send _ (fun j => (parts j).fits) ?_⟩
  intro i
  unfold T U supplier
  rw [vs.read]
  cases es.item i with
  | none => exact supply (S.fit v botFits) S u
  | some e =>
    simp only [Option.map_some,output,input]
    cases d : p (G.src e) with
    | none => exact supply (S.fit v (typed.input e)) S u
    | some t => simpa only [same.give,same.take] using typed.edge e

theorem backward (same : Uniform G u v)
    (h : Fits D r u v (body es.n (field G vs es p)) (route (supplier G vs es))) :
    At D r G p := by
  obtain ⟨K,S,_,_,_,g,ret⟩ := h
  obtain ⟨U,T,b,parts,edge⟩ := extract g ret
  refine ⟨K,S,fun w => T (vs.index (some w)),fun e => U (es.index (some e)),
    fun w => (parts _).fits,fun e => b _,?_,?_⟩
  · intro w t eq
    exact (field_iff G vs es p eq).mp (parts _)
  · intro e
    simpa only [supplier,es.read,Option.map_some,same.give,same.take] using
      edge (es.index (some e))

theorem equivalent (same : Uniform G u v) :
    At D r G p ↔ Fits D r u v (body es.n (field G vs es p)) (route (supplier G vs es)) :=
  ⟨forward vs es same,backward vs es same⟩

end TLCA12.Offset.Adapter
