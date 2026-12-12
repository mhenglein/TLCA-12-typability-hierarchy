import TLCA12.Basic
import FrontierResearch.Lowering.ConversionCore

/-! Recover the intrinsic conversion relation from raw β-convertibility.
Only the endpoints have to be kinded. -/
namespace TLCA12
open FrontierResearch.Problem5 FrontierResearch.Problem5.Omega
open FrontierResearch.Lowering.ConversionCore
open FomegaCollapse (KVar Con)

variable {V : List FomegaCollapse.Kind} {j k : FomegaCollapse.Kind}

private theorem idx_unique (x : KVar V k) (y : KVar V j) (e : idx x = idx y) :
    k = j ∧ HEq x y := by
  induction x generalizing j with
  | top =>
    cases y <;> simp [idx] at e
    exact ⟨rfl, HEq.rfl⟩
  | old _ ih =>
    cases y <;> simp [idx] at e
    obtain ⟨rfl, h⟩ := ih _ e
    cases eq_of_heq h
    exact ⟨rfl, HEq.rfl⟩

private theorem kind_unique {i j : FomegaCollapse.Kind} (e : readKind i = readKind j) :
    i = j := by
  simpa only [encode_readKind] using congrArg encodeKind e

/-- The unannotated argument of an application still determines its index. -/
private theorem unique (a : Con V k) (b : Con V j) (e : read a = read b) :
    k = j ∧ HEq a b := by
  induction a generalizing j with
  | var x =>
    cases b <;> simp [read] at e
    obtain ⟨rfl, h⟩ := idx_unique x _ e
    cases eq_of_heq h
    exact ⟨rfl, HEq.rfl⟩
  | ap _ _ ih jh =>
    cases b <;> simp [read] at e
    obtain ⟨rfl, h⟩ := jh _ e.2
    obtain ⟨r, g⟩ := ih _ e.1
    injection r with _ z
    cases z
    cases eq_of_heq h
    cases eq_of_heq g
    exact ⟨rfl, HEq.rfl⟩
  | lam _ ih =>
    cases b <;> simp [read] at e
    cases kind_unique e.1
    obtain ⟨rfl, h⟩ := ih _ e.2
    cases eq_of_heq h
    exact ⟨rfl, HEq.rfl⟩
  | arr _ _ ih jh =>
    cases b <;> simp [read] at e
    cases eq_of_heq (ih _ e.1).2
    cases eq_of_heq (jh _ e.2).2
    exact ⟨rfl, HEq.rfl⟩
  | all _ _ ih =>
    cases b <;> simp [read] at e
    cases kind_unique e.1
    cases eq_of_heq (ih _ e.2).2
    exact ⟨rfl, HEq.rfl⟩

theorem read_injective {a b : Con V k} (e : read a = read b) : a = b :=
  eq_of_heq (unique a b e).2

/-- Lift each parallel reduction from its well-kinded start, including
simultaneous reduction of the body and argument of a β-redex. -/
theorem parLift {s t : Ty} (r : Par s t) (a : Con V k) (e : read a = s) :
    ∃ b : Con V k, read b = t ∧ Con.Conv a b := by
  induction r generalizing V k with
  | var => exact ⟨a, e, .refl _⟩
  | arr _ _ ih jh =>
    cases a <;> simp [read] at e
    obtain ⟨b, rfl, f⟩ := ih _ e.1
    obtain ⟨c, rfl, g⟩ := jh _ e.2
    exact ⟨.arr b c, rfl, .arr f g⟩
  | all _ ih =>
    cases a <;> simp [read] at e
    obtain ⟨rfl, h⟩ := e
    obtain ⟨b, rfl, f⟩ := ih _ h
    exact ⟨.all _ b, rfl, .all f⟩
  | abs _ ih =>
    cases a <;> simp [read] at e
    obtain ⟨rfl, h⟩ := e
    obtain ⟨b, rfl, f⟩ := ih _ h
    exact ⟨.lam b, rfl, .lam f⟩
  | app _ _ ih jh =>
    cases a <;> simp [read] at e
    obtain ⟨b, rfl, f⟩ := ih _ e.1
    obtain ⟨c, rfl, g⟩ := jh _ e.2
    exact ⟨.ap b c, rfl, .ap f g⟩
  | beta _ _ ih jh =>
    cases a <;> simp [read] at e
    rename_i arg fn
    obtain ⟨ef, ex⟩ := e
    cases fn <;> simp [read] at ef
    obtain ⟨b, rfl, f⟩ := ih _ ef.2
    obtain ⟨c, rfl, g⟩ := jh _ ex
    exact ⟨b.openAt c, readOpen b c, .trans (.ap (.lam f) g) (.beta b c)⟩

theorem starLift {s t : Ty} (r : Star s t) (a : Con V k) (e : read a = s) :
    ∃ b : Con V k, read b = t ∧ Con.Conv a b := by
  induction r with
  | refl => exact ⟨_, e, .refl _⟩
  | tail _ p ih =>
    obtain ⟨b, eb, f⟩ := ih
    obtain ⟨c, ec, g⟩ := parLift p b eb
    exact ⟨c, ec, .trans f g⟩

theorem encodeConv {a b : Con V k} (r : Conv (read a) (read b)) : Con.Conv a b := by
  obtain ⟨_, p, q⟩ := convJoin r
  obtain ⟨_, e, f⟩ := starLift p a rfl
  obtain ⟨_, d, g⟩ := starLift q b rfl
  cases read_injective (e.trans d.symm)
  exact .trans f (.symm g)

end TLCA12
