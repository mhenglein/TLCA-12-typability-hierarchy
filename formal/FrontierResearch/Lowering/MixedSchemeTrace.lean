import FrontierResearch.Lowering.MixedSchemeImage

/-! Replay an actual supplier using one fixed observation and an entire family
of type-dependent observations. The check sees only the source derivation. -/
namespace FrontierResearch.Lowering.MixedSchemeTrace

open Problem5 Problem5.Omega SlotTrace MixedSchemeTransport OmegaTrace

def basis (tail : List Kind) : Basis := MixedProbe.basis (MixedSchemeImage.specification tail)

/-- Inspect the original annotations, including function-kinded arguments at
ordinary instantiations. The fixed input and the open family may both occur. -/
def check (tail pre : List Kind) (v : Trace d g m a) : Bool :=
  MixedProbe.check (MixedSchemeImage.specification tail) pre v

theorem check_iff (v : Trace d g m a) (align : d = pre ++ Rigid.high :: tail) :
    check tail pre v = true ↔ Admits (basis tail) pre v :=
  MixedProbe.check_iff (MixedSchemeImage.specification tail) v align

/-- In every passing closed producer, the same first-order declaration types
the original term and serves every actual first-order use of its source type. -/
theorem uniform (ctx : F1.FirstContext tail) (v : Trace (Rigid.high :: tail) [] m a)
    (ok : check tail [] v = true) :
    ∃ p, F1.HasType [] [] m p ∧ HasType [] [p] (.var 0) (OpenObservations.quantify (Rigid.high :: tail) a) ∧
      ∀ {d t}, F1.FirstContext d → F1.HasKind d t .star →
        HasType d [OpenObservations.quantify (Rigid.high :: tail) a] (.var 0) t → F1.HasType d [p] (.var 0) t :=
  MixedProbe.uniform (MixedSchemeImage.specification tail) ⟨inferInstance,inferInstance,ctx⟩ v ok

/-- Each open assumption receives one declaration from the same test. -/
theorem open_typable (ctx : F1.FirstContext (pre ++ Rigid.unary :: .star :: tail))
    (v : Trace (pre ++ Rigid.high :: tail) g m a) (ok : check tail pre v = true)
    (wf : ∀ t ∈ g, HasKind (pre ++ Rigid.high :: tail) t .star)
    (env : ∀ t (mem : t ∈ g), MixedSchemeImage.accepts pre (wf t mem) = true) : F1.Typable m :=
  MixedProbe.open_typable (MixedSchemeImage.specification tail) ctx v ok wf env

end FrontierResearch.Lowering.MixedSchemeTrace
