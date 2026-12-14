import TLCA12.AperiodicWord

/-! A controller moves toward one of two stacks, reading a new
symbol from it and pushing a symbol on the opposite stack.
The state may include the symbol under a Turing machine head. -/
namespace TLCA12.Offset.Aperiodic
open Scheme Return LongPath Fold

variable {A V : Type}

abbrev Config (V A : Type) := V × Tape A

structure Machine (V A : Type) where
  move : V → Bool
  write : V → A
  next : V → A → V

namespace Machine

variable (M : Machine V A)

def read (c : Config V A) : A := c.2 (M.move c.1) 0

def step (c : Config V A) : Config V A :=
  (M.next c.1 (M.read c), fun d =>
    if d = M.move c.1 then fun i => c.2 d (i+1) else put (M.write c.1) (c.2 d))

def run (c : Config V A) : Nat → Config V A
  | 0 => c
  | n+1 => run (M.step c) n

def events (c : Config V A) : Nat → List (V × A)
  | 0 => []
  | n+1 => (c.1,M.read c) :: events (M.step c) n

theorem events_length (c : Config V A) (n : Nat) : (M.events c n).length = n := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih => simp [events,ih]

theorem events_add (c : Config V A) (n m : Nat) :
    M.events c (n+m) = M.events c n ++ M.events (M.run c n) m := by
  induction n generalizing c with
  | zero => simp [events,run]
  | succ n ih => simp [Nat.succ_add,events,run,ih]

def Periodic := ∃ c : Config V A, ∃ n : Nat, M.run c (n+1) = c

variable [DecidableEq V] (ports : List (V × A))

/-- Enumerating the incoming edges at the destination keeps
the guessed new symbol consistent with the updated controller. -/
def graph : Diagram V (V × A) (Letter A) where
  slots v := ports.filter fun e => decide (M.next e.1 e.2 = v)
  src := Prod.fst
  give e := [(M.move e.1,e.2)]
  take e := [(!M.move e.1,M.write e.1)]

theorem step_load (e : V × A) (w : Tape A) :
    M.step (e.1, load ((M.graph ports).give e) w) =
      (M.next e.1 e.2, load ((M.graph ports).take e) w) := by
  apply Prod.ext
  · simp [step,read,load,graph,side,push,put]
  · funext d
    cases b : M.move e.1 <;> cases d <;> simp [step,load,graph,side,push,put,b]

theorem simulate {x y : V} {es : List (V × A)} {u v : List (Letter A)}
    (r : LongPath.Route (M.graph ports) x es y)
    (h : Path (stacks A) (M.graph ports).give (M.graph ports).take es u v)
    (w : Tape A) :
    M.run (x,load u w) es.length = (y,load v w) := by
  induction r generalizing u with
  | nil =>
    exact congrArg (Prod.mk _) (load_same h w)
  | @cons z y e es mem _ ih =>
    obtain ⟨m,⟨q,p,b⟩,k⟩ := h
    have dest : M.next e.1 e.2 = z := by simpa [graph] using (List.mem_filter.mp mem).2
    rw [List.length_cons,run,load_same p,load_append]
    change M.run (M.step (e.1,_)) _ = _
    rw [step_load,dest,← load_append,← load_same b]
    exact ih k

theorem periodic_of_twice [DecidableEq A] (a : A) {x : V} {es : List (V × A)}
    (ne : es ≠ []) (r : LongPath.Route (M.graph ports) x es x)
    (h : Twice (stacks A) (M.graph ports).give (M.graph ports).take es) :
    M.Periodic := by
  obtain ⟨u,v,form,ok⟩ := twice_iff.mp h
  obtain ⟨w,eq⟩ := fixed a ok
  have p := M.simulate ports r ((form u v).mpr
    ⟨[],by rw [List.append_nil]; exact .refl _,by rw [List.append_nil]; exact .refl _⟩) w
  rw [eq] at p
  cases es with
  | nil => contradiction
  | cons _ es => exact ⟨_,es.length,p⟩

theorem periodic_of_tour [DecidableEq A] (w : Tour (M.graph ports))
    (h : Twice (stacks A) (M.graph ports).give (M.graph ports).take w.ports) :
    M.Periodic :=
  M.periodic_of_twice ports (w.port 0).2
    (by simp [Tour.ports,List.range_eq_nil]) (cycle w) h

end Machine
end TLCA12.Offset.Aperiodic
