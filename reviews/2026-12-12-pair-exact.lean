import FrontierResearch.Lowering.PairList

/-! From formal/ run
  lake build FrontierResearch.Lowering.PairList
  lake env lean -t 0 ../reviews/2026-12-12-pair-exact.lean
-/
namespace EndpointClient
open FrontierResearch FrontierResearch.Problem5 FrontierResearch.Problem5.Omega
open FrontierResearch.Lowering Subject SingleRedex NormalHead
open FreeHeadLowering (bottom)
open CriticalDemands (context)
open PairType (canonical)
open FixedOperator (occurrences)

private abbrev x := Term.var 0
private abbrev y := Term.var 1
private abbrev I := Term.identity
private abbrev D := Term.selfApp
private abbrev ii := Term.app I I
private abbrev idTy := Ty.all .star (.arr (.var 0) (.var 0))
private abbrev R := Term.lam (.app I x)
private abbrev late (v : Term) := Term.app ii v

theorem common (first : Develop m n) (second : Develop n w)
    (other : Develop a c) (last : Develop c w) (nf : redexes w = 0)
    (sz : freeWidth m ≤ k) (sa : freeWidth a ≤ k) :
    F1.HasType [] (context k) m (canonical w) ∧
    F1.HasType [] (context k) a (canonical w) :=
  ⟨PairExact.typing first second nf sz,PairExact.typing other last nf sa⟩

private theorem reduce (a : Term) : Develop (.app I a) a :=
  .beta (.var _) (.refl _) (by decide)

private theorem first (v : Term) : Develop (late v) (.app I v) :=
  .app (reduce I) (.refl _)

-- The last round exposes the lambda. A leading argument can
-- survive across a second type quantifier.
theorem before_last (v : Term) (nv : redexes v = 0) (sz : freeWidth v = 0) :
    F1.HasType [] [] (late v) (canonical v) :=
  PairExact.typing (k := 0) (first v) (reduce v) nv (by simp [I,Term.identity,freeWidth,sz])

example : F1.HasType [] [] (late (.lam (.lam y)))
    (.all .star (.arr (.var 0) (.all .star (.arr (.var 0) (.var 1))))) :=
  before_last _ rfl rfl

example : F1.HasType [] [] (late (.lam (.lam (.app y x))))
    (.arr bottom (.all .star (.arr (.var 0) bottom))) :=
  before_last _ rfl rfl

-- The supplier is duplicated before its body is normalized.
theorem duplicated : F1.HasType [] [] (.app D R) idTy ∧
    F1.HasType [] [] (late I) idTy := by
  have copy : Develop (.app D R) (.app R R) := .beta (.refl _) (.refl _) (by decide)
  have out : Develop (.app R R) I := .beta (reduce x) (.lam (reduce x)) (by decide)
  exact common (k := 0) copy out (first I) (reduce I) rfl (by decide) (by decide)

-- The literal domain of the endpoint type of Δ cannot type I.
-- A different declaration for d succeeds and gives the desired final type.
private abbrev example3 := Term.app (.lam (.app x I)) D

theorem diagnostic : canonical D = Ty.arr bottom bottom ∧
    (¬ F1.HasType [] [canonical D] I bottom) ∧
    Develop example3 (.app D I) ∧ Develop (.app D I) ii ∧ Develop ii I ∧
    F1.HasType [] [] example3 (canonical I) := by
  have ki : F1.HasKind [] idTy .star := .all (.arr (.var rfl) (.var rfl))
  have delta : F1.HasType [] [] D (.arr idTy idTy) :=
    .lam ki (.app (.inst (.var rfl ki) ki) (.var rfl ki))
  have identity : F1.HasType [] [Ty.arr idTy idTy] I idTy :=
    .gen (.lam (.var rfl) (.var rfl (.var rfl)))
  exact ⟨rfl,fun val => FreeHeadLowering.lambda_not_bottom (F1.Embedding.hasType_embed val),
    .beta (.refl _) (.refl _) (by decide),.beta (.refl _) (.refl _) (by decide),reduce I,
    .app (.lam (.arr ki ki) (.app (.var rfl (.arr ki ki)) identity)) delta⟩

-- λx.h x receives ∀A B.A → B before any call, even if its lambda
-- was hidden until the last step. Use this raw term under the actual d.
private abbrev L := Term.lam (.app y x)
private abbrev B := Term.app x y
private abbrev args := [(1,late L)]

theorem independent : F1.HasType [] (context 1) (late L)
    (.all .star (.all .star (.arr (.var 1) (.var 0)))) :=
  (PairOffers.provides (n := 1) (first L) (reduce L) rfl (by decide)).2
    (fun h => h.elim) (fun h => h rfl) (by decide)

private theorem prep : SelfPath.Prepared B args := by
  intro a ha
  obtain rfl := List.mem_singleton.mp ha
  exact ⟨.app I L,first L,L,.app x x,reduce L,.beta (.refl _) (.refl _) (by decide),rfl⟩

private theorem inputs : PairList.Inputs args := by
  intro a ha
  obtain rfl := List.mem_singleton.mp ha
  exact ⟨by decide,.app I L,L,first L,reduce L,rfl⟩

theorem late_clients :
    F1.Typable (NestPath.program B args) ∧
    (∀ k, F1.Typable (SelfClient.nested B args k)) := by
  have path := (SelfPath.ordinary (b := B) (xs := args) rfl (by decide)
    (by simp [args]) (by decide)).mpr prep
  have self : SelfSteps.Three (SelfClient.nested B args 0) := by
    apply (SelfPath.nested rfl (by decide)).mpr
    exact ⟨prep,.app x x,.beta (.refl _) (.refl _) (by decide),rfl⟩
  exact ⟨PairList.ordinary rfl (by decide) inputs path,PairList.all_depths rfl (by decide) inputs self⟩

theorem actual (nf : redexes b = 0) (used : 0 < occurrences 0 b)
    (ok : ∀ a ∈ xs, 0 < a.1 ∧ ∃ t u, Develop a.2 t ∧ Develop t u ∧ redexes u = 0)
    (run : ∃ l r w, Develop (SelfClient.nested b xs k) l ∧ Develop l r ∧
      Develop r w ∧ redexes w = 0) :
    F1.Typable (SelfClient.nested b xs k) :=
  PairList.all_depths nf used ok run k

#print axioms independent
#print axioms late_clients
#print axioms actual
#print axioms PairList.uniform
#print axioms PairFlexible.typing
#print axioms common
#print axioms before_last
#print axioms duplicated
#print axioms diagnostic
end EndpointClient
