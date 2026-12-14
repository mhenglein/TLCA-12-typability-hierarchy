import TLCA12.RayTestGain

/-! An infinite backward walk uses one port at every visit to a
vertex. For each deterministic choice, every finite gain at a vertex
on its infinite walk is the gain of some finite prefix from that vertex. -/
namespace TLCA12.Offset.RayTest
open FomegaCollapse Scheme Network Adapter WalkTest CrossTest PairShape.Probe

variable {X V E : Type} {D : Alphabet X} {G : Diagram V E X}
  {s t : List X} {p : List E} {e : E} {u v : V} {x : X} {i j n : Nat}

variable {R : V → E → Prop}

def Follows (G : Diagram V E X) (R : V → E → Prop) (a : Nat → V) (b : Nat → E) :=
  ∀ i, R (a i) (b i) ∧ G.src (b i) = a (i+1)

variable [DecidableEq X]

def total (G : Diagram V E X) (x : X) (b : Nat → E) (i : Nat) : Nat → Int
  | 0 => 0
  | n+1 => weight G x (b i) + total G x b (i+1) n

theorem prefixGain {a : Nat → V} {b : Nat → E} (h : Follows G R a b) (i n : Nat) :
    Gain G x R (a i) (total G x b i n) := by
  induction n generalizing i with
  | zero => exact .stop _
  | succ n ih =>
    rw [total]
    apply Gain.step (h i).1
    rw [(h i).2]
    exact ih (i+1)

theorem gainPrefix {a : Nat → V} {b : Nat → E} (det : Single R)
    (h : Follows G R a b) {z : Int} (p : Gain G x R v z)
    {i : Nat} (eq : v = a i) :
    ∃ n, total G x b i n = z := by
  induction p generalizing i with
  | stop => exact ⟨0,rfl⟩
  | @step v e z r _ ih =>
    subst v
    obtain rfl := det _ e (b i) r (h i).1
    obtain ⟨n,c⟩ := ih (h i).2
    refine ⟨n+1,?_⟩
    rw [total,c]

def Rising (G : Diagram V E X) (x : X) (b : Nat → E) :=
  ∀ k : Nat, ∃ n, (k : Int) < total G x b 0 n

theorem ray_iff (det : Single R) :
    ¬ Solved G x R ↔ ∃ a b, Follows G R a b ∧ Rising G x b := by
  rw [high_iff]
  constructor
  · rintro ⟨v,h⟩
    let B := {u : V // High G x R u}
    obtain ⟨c,p⟩ := Classical.axiomOfChoice (fun w : B => High.predecessor det w.property)
    let step : B → B := fun w => ⟨G.src (c w),(p w).2⟩
    let walk : Nat → B := Nat.rec ⟨v,h⟩ (fun _ w => step w)
    let a (n : Nat) := (walk n).val
    let b (n : Nat) := c (walk n)
    have path : Follows G R a b := fun n => ⟨(p (walk n)).1,rfl⟩
    refine ⟨a,b,path,fun k => ?_⟩
    obtain ⟨z,g,l⟩ := h k
    obtain ⟨n,eq⟩ := gainPrefix det path g (i := 0) rfl
    exact ⟨n,by rwa [eq]⟩
  · rintro ⟨a,b,f,r⟩
    refine ⟨a 0,fun k => ?_⟩
    obtain ⟨n,l⟩ := r k
    exact ⟨_,prefixGain f 0 n,l⟩

def Ray (G : Diagram V E X) (x : X) :=
  ∃ a b, Follows G (Inputs G) a b ∧ (∀ i j, a i = a j → b i = b j) ∧ Rising G x b

theorem ray_test : ¬ Policies G x ↔ Ray G x := by
  constructor
  · intro fail
    apply Classical.byContradiction
    intro no
    apply fail
    intro R used det
    apply Classical.byContradiction
    intro bad
    obtain ⟨a,b,f,r⟩ := (ray_iff det).mp bad
    apply no
    refine ⟨a,b,fun i => ⟨used _ _ (f i).1,(f i).2⟩,?_,r⟩
    intro i j eq
    exact det _ _ _ (f i).1 (eq.symm ▸ (f j).1)
  · rintro ⟨a,b,f,s,r⟩ all
    let R v e := ∃ i, a i = v ∧ b i = e
    have used : Uses G R := by
      rintro _ _ ⟨i,rfl,rfl⟩
      exact (f i).1
    have det : Single R := by
      rintro _ _ _ ⟨i,rfl,rfl⟩ ⟨j,eq,rfl⟩
      exact s _ _ eq.symm
    exact (ray_iff det).mpr ⟨a,b,fun i => ⟨⟨i,rfl,rfl⟩,(f i).2⟩,r⟩ (all R used det)

end TLCA12.Offset.RayTest
