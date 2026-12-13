import TLCA12.AdapterNetwork

/-! A single ordinary term for an entire finite diagram. The
encoding does not inspect the words or use any type assignment. -/
namespace TLCA12.Offset.Adapter
open FomegaCollapse Scheme Network

variable {V E X Y : Type} {D : Alphabet X} {G : Diagram V E X}
  {r i : Nat} {u v : List X} {p : V → Option Tm}

def compile (G : Diagram V E X) (vs : Table V) (es : Table E) (p : V → Option Tm) :=
  term (body es.n (field G vs es p)) (route (supplier G vs es))

theorem compiler (vs : Table V) (es : Table E) (same : Uniform G u v)
    (h : At D i G p) : Ordinary i 0 (compile G vs es p) :=
  encode (forward vs es same h)

theorem order_iff [DecidableEq X] (vs : Table V) (es : Table E) (same : Uniform G u v)
    (inc : ¬ Compatible D u v) (hr : 1 ≤ r) :
    At D r G p ↔ Ordinary r 0 (compile G vs es p) :=
  (equivalent vs es same).trans (exact_order inc hr)

/-- Replace the giving and taking words at all ports. -/
def withWords (G : Diagram V E X) (a b : List Y) : Diagram V E Y :=
  ⟨G.slots,G.src,fun _ => a,fun _ => b⟩

theorem changeAlphabet [DecidableEq Y] {F : Alphabet Y} {a b : List Y}
    (fin : FiniteGraph V) (ports : FiniteGraph E) (same : Uniform G u v)
    (inc : ¬ Compatible F a b) (hr : 1 ≤ r) (h : At D i G p) :
    At F r (withWords G a b) p := by
  obtain ⟨vs⟩ := table fin
  obtain ⟨es⟩ := table ports
  have un : Uniform (withWords G a b) a b := ⟨fun _ => rfl,fun _ => rfl⟩
  apply backward vs es un
  have e : field (withWords G a b) vs es p = field G vs es p := by
    funext j
    unfold field
    cases vs.item j with
    | none => rfl
    | some w => cases p w <;> rfl
  rw [e]
  have source := forward vs es same h
  exact transport inc hr source

theorem incompatible [DecidableEq X] (fin : FiniteGraph V) (ports : FiniteGraph E)
    (same : Uniform G u v) (inc : ¬ Compatible D u v) (hr : 1 ≤ r) :
    Lowers (fun i => At D i G) r := by
  obtain ⟨vs⟩ := table fin
  obtain ⟨es⟩ := table ports
  rintro p ⟨_,h⟩
  exact backward vs es same (transport inc hr (forward vs es same h))

end TLCA12.Offset.Adapter
