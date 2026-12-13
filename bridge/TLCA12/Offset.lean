import TLCA12.Network
import TLCA12.SchemeWords

/-!
Each slot and its producer may have different declarations.
After a pair of substitution words an ordinary variable use must
connect them. The letters act simultaneously on the whole diagram.
-/
namespace TLCA12.Offset
open FomegaCollapse Scheme Network

structure Diagram (V E X : Type) where
  slots : V → List E
  src : E → V
  give : E → List X
  take : E → List X

variable {V E X : Type} {r : Nat} {K : List Kind} {D : Alphabet X}
  {G : Diagram V E X} {p : V → Option Tm} {S : Action D r K}

def Diagram.d (G : Diagram V E X) (v : V) := (G.slots v).map G.src

/-- Supply the requested declaration, with all the ordinary rules
available at the variable. No syntactic equality is assumed. -/
structure Realizes (G : Diagram V E X) (p : V → Option Tm)
    (S : Action D r K) (A : V → Con K .star) (B : E → Con K .star) : Prop where
  out : ∀ v, (A v).Fits r
  input : ∀ e, (B e).Fits r
  term : ∀ v t, p v = some t → Ranked r ((G.slots v).map B) t (A v)
  edge : ∀ e, Ranked r [S.run (G.give e) (A (G.src e))] (.var 0)
    (S.run (G.take e) (B e))

def At (D : Alphabet X) (r : Nat) (G : Diagram V E X) (p : V → Option Tm) :=
  ∃ (K : List Kind) (S : Action D r K) (A : V → Con K .star) (B : E → Con K .star), Realizes G p S A B

theorem free (D : Alphabet X) (h : AtOrder r G.d p) : At D r G p := by
  obtain ⟨K,A,sol⟩ := h
  refine ⟨K,.idle ..,A,fun e => A (G.src e),fun v => (sol v).1,
    fun e => (sol _).1,?_,?_⟩
  · intro v t eq
    simpa only [Diagram.d,List.map_map,Function.comp_def] using (sol v).2 t eq
  · intro e
    simp only [Action.idle_run]
    exact .var rfl (sol _).1

def Swap (D : Alphabet X) (a b : List X) := Same D (a ++ b) (b ++ a)

variable {a b c : List X}

theorem post (h : Same D a b) (w : List X) : Same D (a ++ w) (b ++ w) := by
  induction h with
  | refl => exact .refl _
  | cons _ ih => exact .cons ih
  | swap e => exact .swap e
  | trans _ _ ih jh => exact .trans ih jh

theorem Swap.flip (h : Swap D a b) : Swap D b a := Same.symm h

theorem Swap.nil (D : Alphabet X) (a : List X) : Swap D a [] := by
  simp only [Swap,List.append_nil,List.nil_append]
  exact .refl _

theorem Swap.cat (h : Swap D a b) (g : Swap D a c) : Swap D a (b ++ c) := by
  unfold Swap at *
  rw [← List.append_assoc,List.append_assoc b]
  apply Same.trans (post h c)
  rw [List.append_assoc]
  exact g.pre b

theorem Swap.comm (h : Swap D a b) (S : Action D r K) :
    Commute (S.seq a) (S.seq b) := by
  intro T
  simp only [Action.seq_eq]
  rw [← S.apply_append,← S.apply_append]
  exact S.congr h _

def Cross (D : Alphabet X) (G : Diagram V E X) :=
  ∀ e f, Swap D (G.give e) (G.take f)

def Joint (D : Alphabet X) (G : Diagram V E X) :=
  Cross D G ∧ ∀ e f, Swap D (G.take e) (G.take f)

/-- Accumulate whole words. In particular a word commutes with itself. -/
inductive Product (f : E → List X) : List X → Prop where
  | nil : Product f []
  | one (e : E) : Product f (f e)
  | cat {a b : List X} : Product f a → Product f b → Product f (a ++ b)

theorem Product.swap {f g : E → List X} (h : ∀ e i, Swap D (f e) (g i))
    (ha : Product f a) (hb : Product g b) : Swap D a b := by
  have aux (e) : Swap D (f e) b := by
    induction hb with
    | nil => exact .nil ..
    | one i => exact h e i
    | cat _ _ ih jh => exact ih.cat jh
  apply Swap.flip
  induction ha with
  | nil => exact .nil ..
  | one e => exact (aux e).flip
  | cat _ _ ih jh => exact ih.cat jh

/-- Change the declaration of a single slot by a variable derivation. -/
theorem changeInput {A B C : Con K .star} {t : Tm}
    (use : Ranked r [A] (.var 0) B) (h : Ranked r [B] t C) :
    Ranked r [A] t C := by
  rw [← Tm.sub_id t]
  apply h.cut
  intro i T eq _
  cases i with
  | zero =>
    have e : B = T := by simpa using eq
    exact e ▸ use
  | succ i => simp at eq

theorem act {A B : Con K .star} {t : Tm}
    (h : Ranked r [A] t B) (S : Action D r K) (w : List X) :
    Ranked r [S.run w A] t (S.run w B) := by
  simpa only [List.map_cons,List.map_nil,Action.seq_eq] using h.sub (S.seq w) (S.bound w)

end TLCA12.Offset
