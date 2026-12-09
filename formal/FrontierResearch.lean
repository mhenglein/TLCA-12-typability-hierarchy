import FrontierResearch.Lowering.AnchoredConsumer
import FrontierResearch.Lowering.ProducerExpansion
import FrontierResearch.Lowering.RelevantIdentity
import FrontierResearch.Lowering.LinearNormal
import FrontierResearch.Lowering.IdentityOperator
import FrontierResearch.Lowering.OneUnusedSplice
import FrontierResearch.Lowering.RelevantSupport
import FrontierResearch.Lowering.VariableSpine
import FrontierResearch.Lowering.NormalProducer
import FrontierResearch.Lowering.OneUseSpine
import FrontierResearch.Problem5.F1
import FrontierResearch.Problem5.F1.Q010
import FrontierResearch.Problem5.F1.Embedding
import FrontierResearch.Problem5.F1.Boundary
import FrontierResearch.Lowering.Finite
import FrontierResearch.Lowering.FiniteInstances
import FrontierResearch.Lowering.Interfaces
import FrontierResearch.Lowering.Representability
import FrontierResearch.Lowering.HiddenObservation
import FrontierResearch.Lowering.RawRules
import FrontierResearch.Lowering.TraceExamples
import FrontierResearch.Lowering.OpenFirstOrder
import FrontierResearch.Lowering.OrdinaryClientExamples
import FrontierResearch.Lowering.LocalColumnsExample
import FrontierResearch.Lowering.LocalSharedExample
import FrontierResearch.Lowering.CarriedSchemes
import FrontierResearch.Lowering.LocalOrdinaryExample
import FrontierResearch.Lowering.LocalReduction
import FrontierResearch.Lowering.TransportCertified
import FrontierResearch.Lowering.TransportFamilyExample
import FrontierResearch.Lowering.TransportFamilyRead
import FrontierResearch.Lowering.GenericTraceSource
import FrontierResearch.Lowering.GenericTraceBoundary
import FrontierResearch.Lowering.GenericCarrierExample
import FrontierResearch.Lowering.GenericInterfaceSelectorsSource
import FrontierResearch.Lowering.GenericInterfaceSelectorCalls
import FrontierResearch.Lowering.UnaryProbe
import FrontierResearch.Lowering.MonomorphicObservation
import FrontierResearch.Lowering.ClosedObservationDecoder
import FrontierResearch.Lowering.FiniteObservationDecoder
import FrontierResearch.Lowering.PointwiseCalls
import FrontierResearch.Lowering.PointwiseBoundary
import FrontierResearch.Lowering.ObserverFamily
import FrontierResearch.Lowering.ObserverVariable
import FrontierResearch.Lowering.ClosedProducer
import FrontierResearch.Lowering.SingleRedex
import FrontierResearch.Lowering.NonErasingControl

/-!
# TLCA Problem 12 formal lane

The Problem5 namespace preserves the raw term and type syntax used by the
TLCA #5 repository. Problem5.F1 adds the order-one restriction.
-/

namespace FrontierResearch

theorem infrastructure_smoke (p : Prop) : p → p := by
  intro hp
  exact hp

end FrontierResearch
