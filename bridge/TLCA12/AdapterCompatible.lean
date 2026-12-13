import TLCA12.AdapterNetwork
import TLCA12.ReturnCoverage

/-! Compatible uniform words give two traversals on every selected list of
ports.  The construction consumes one copy of the giving suffix at every
port and inserts one copy of the taking suffix. -/
namespace TLCA12.Offset.Adapter

open FomegaCollapse Scheme Network Return

variable {V E X : Type} [DecidableEq X]
  {G : Diagram V E X} {D : Alphabet X} {u v : List X}

private def power (w : List X) : Nat → List X
  | 0 => []
  | n + 1 => w ++ power w n

omit [DecidableEq X] in
private theorem power_succ (w : List X) (n : Nat) :
    power w (n + 1) = w ++ power w n := rfl

omit [DecidableEq X] in
private theorem power_add (w : List X) (m n : Nat) :
    power w (m + n) = power w m ++ power w n := by
  induction m with
  | zero => simp [power]
  | succ m ih =>
    simp only [power_succ, Nat.succ_add]
    rw [ih, List.append_assoc]

omit [DecidableEq X] in
private theorem power_mem {w : List X} {n : Nat} {a : X}
    (h : a ∈ power w n) : a ∈ w := by
  induction n with
  | zero => cases h
  | succ n ih =>
    simp only [power_succ, List.mem_append] at h
    cases h with
    | inl h => exact h
    | inr h => exact ih h

omit [DecidableEq X] in
private theorem power_apart (apart : Apart D x y) (m n : Nat) :
    Apart D (power x m) (power y n) := by
  intro a ha b hb
  exact apart a (power_mem ha) b (power_mem hb)

omit [DecidableEq X] in
private theorem power_swap (apart : Apart D x y) (m n : Nat) :
    Same D (power x m ++ power y n) (power y n ++ power x m) :=
  exchange (power_apart apart m n)

private theorem replace_step {p x y : List X}
    (hu : Same D u (p ++ x)) (hv : Same D v (p ++ y))
    (apart : Apart D x y) {a b : Nat} (ha : 1 ≤ a) :
    Replace D u v
      (p ++ power x a ++ power y b)
      (p ++ power x (a - 1) ++ power y (b + 1)) := by
  let w := power x (a - 1) ++ power y b
  have ex : power x a = x ++ power x (a - 1) := by
    cases a with
    | zero => omega
    | succ n => simp [power]
  refine ⟨w, ?_, ?_⟩
  · rw [ex]
    simpa only [w, List.append_assoc] using (hu.post w).symm
  · have ey : power y (b + 1) = y ++ power y b := power_succ y b
    rw [ey]
    have e := power_swap apart (a - 1) 1
    have e' := e.pre p |>.post (power y b)
    have e'' : Same D
        (p ++ (power y 1 ++ power x (a - 1)) ++ power y b)
        (p ++ y ++ w) := by
      simp [w, power, List.append_assoc]
      exact .refl _
    have e0 : Same D
        (p ++ power x (a - 1) ++ (y ++ power y b))
        (p ++ (power x (a - 1) ++ power y 1) ++ power y b) := by
      simp [power, List.append_assoc]
      exact .refl _
    exact e0.trans (e'.trans (e''.trans (hv.post w).symm))

private theorem path_power {p x y : List X}
    (same : Uniform G u v) (hu : Same D u (p ++ x))
    (hv : Same D v (p ++ y)) (apart : Apart D x y)
    (es : List E) {a b : Nat} (ha : es.length ≤ a) :
    Path D G.give G.take es
      (p ++ power x a ++ power y b)
      (p ++ power x (a - es.length) ++ power y (b + es.length)) := by
  induction es generalizing a b with
  | nil => exact .refl _
  | cons e es ih =>
    simp only [List.length_cons] at ha
    have ha1 : 1 ≤ a := by omega
    have first : Replace D (G.give e) (G.take e)
        (p ++ power x a ++ power y b)
        (p ++ power x (a - 1) ++ power y (b + 1)) := by
      simpa only [same.give e, same.take e] using replace_step hu hv apart ha1
    refine ⟨_, first, ?_⟩
    have rest : es.length ≤ a - 1 := by omega
    have ihrest := ih (a := a - 1) (b := b + 1) rest
    have ea : a - 1 - es.length = a - (es.length + 1) := by omega
    have eb : b + 1 + es.length = b + (es.length + 1) := by omega
    simpa only [List.length_cons, ea, eb] using ihrest

private theorem path_twice_nonempty {p x y : List X}
    (same : Uniform G u v) (hu : Same D u (p ++ x))
    (hv : Same D v (p ++ y)) (apart : Apart D x y)
    (es : List E) (hne : es ≠ []) :
    Twice D G.give G.take es := by
  let k := es.length
  have hk : 0 < k := by
    apply Nat.pos_of_ne_zero
    dsimp [k]
    intro hz
    apply hne
    exact List.eq_nil_of_length_eq_zero hz
  have first := path_power same hu hv apart es (a := 2 * k) (b := 0) (by omega)
  have second := path_power same hu hv apart es
    (a := k) (b := k) (by omega)
  have first' : Path D G.give G.take es
      (p ++ power x (2*k) ++ power y 0)
      (p ++ power x k ++ power y k) := by
    have ea : 2 * k - es.length = k := by dsimp [k]; omega
    have eb : 0 + es.length = k := by dsimp [k]; omega
    simpa only [ea, eb] using first
  have second' : Path D G.give G.take es
      (p ++ power x k ++ power y k)
      (p ++ power x 0 ++ power y (2*k)) := by
    have ea : k - es.length = 0 := by dsimp [k]; omega
    have eb : k + es.length = 2 * k := by dsimp [k]; omega
    simpa only [ea, eb] using second
  exact ⟨p ++ power x (2*k) ++ power y 0,
    p ++ power x k ++ power y k,
    p ++ power x 0 ++ power y (2*k), first', second'⟩

theorem uniform_twice {p x y : List X}
    (same : Uniform G u v) (hu : Same D u (p ++ x))
    (hv : Same D v (p ++ y)) (apart : Apart D x y)
    (es : List E) : Twice D G.give G.take es := by
  cases es with
  | nil => exact ⟨p, p, p, .refl _, .refl _⟩
  | cons e es =>
      exact path_twice_nonempty same hu hv apart (e :: es) (by simp)

theorem feedback (h : Uniform G u v) (ok : Compatible D u v)
    (cyc : ¬ Acyclic G.d) : Feedback D G := by
  obtain ⟨p,x,y,hu,hv,apart⟩ := factor ok
  obtain ⟨sel⟩ := Return.select cyc
  obtain ⟨es,lap⟩ := sel.exists_lap
  exact ⟨sel,es,lap,uniform_twice h hu hv apart es⟩

end TLCA12.Offset.Adapter
