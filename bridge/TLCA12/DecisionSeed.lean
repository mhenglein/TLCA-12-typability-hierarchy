import TLCA12.DecisionStop
import TLCA12.DecisionWitness

/-! An explicit presentation of a finite graph and one round
of link generation. Store each matrix before the next round. -/
namespace TLCA12.Offset.Pattern.Decision
variable {V : Type} {x y z a b c d v u : V} {i j k l : Int}

structure Input (V : Type) where
  vertices : List V
  forks : List (V × V × V)
  requests : List (V × V)

variable {W : Type} [DecidableEq V]

def lookup (fallback : W) : List (V × V × W) → V → V → W
  | [],_,_ => fallback
  | (a,b,w) :: ws,x,y => if (x,y) = (a,b) then w else lookup fallback ws x y

def store (xs : List V) (fallback : W) (f : V → V → W) : V → V → W :=
  lookup fallback ((grid xs).map (fun z => (z.1,z.2,f z.1 z.2)))

theorem store.eq {xs : List V} (fin : ∀ v, v ∈ xs) (fallback : W) (f : V → V → W) :
    store xs fallback f = f := by
  funext x y
  suffices ∀ zs : List (V × V), (x,y) ∈ zs →
      lookup fallback (zs.map (fun z => (z.1,z.2,f z.1 z.2))) x y = f x y from
    this _ (grid.mem fin x y)
  intro zs e
  induction zs with
  | nil => cases e
  | cons z zs ih =>
    obtain ⟨a,b⟩ := z
    rw [List.map_cons,lookup]
    split
    · rename_i h
      cases h
      rfl
    · rename_i h
      exact ih ((List.mem_cons.mp e).resolve_left h)

namespace Input
variable (D : Input V)

def graph : Graph V where
  fork x a b := (x,a,b) ∈ D.forks
  ask x y := (x,y) ∈ D.requests

def projects (p q : V × V × V) (x y : V) (T : Tags V) :=
  if (x,y) = (p.2.1,q.2.1) ∨ (x,y) = (p.2.2,q.2.2) then T p.1 q.1 else Tag.absent

def descend (T : Tags V) : Tags V := fun x y =>
  Tag.collect D.forks fun p => Tag.collect D.forks fun q => projects p q x y T

def base (x y : V) : Tag :=
  (if x = y then Tag.single 0 else .absent).merge
    (if (x,y) ∈ D.requests then Tag.single 1 else .absent)

def more (T : Tags V) : Tags V := fun x y =>
  (D.base x y).merge ((T y x).neg.merge ((D.descend T x y).merge
    (Tag.collect D.vertices fun v => (T x v).plus (T v y))))

def round (T : Tags V) : Tags V := store D.vertices .absent (extend T (D.more T))

def links := run D.round (2 * (grid D.vertices).length)

def Full := ∀ v, v ∈ D.vertices

theorem closed (fin : D.Full) (x y : V) {k} (h : (D.more D.links x y).allows k) :
    (D.links x y).allows k := by
  have eq : D.round D.links = D.links :=
    stable fin (fun T => ⟨_,store.eq fin _ _⟩)
  rw [round, store.eq fin] at eq
  exact (show (extend D.links (D.more D.links) x y).allows k from Tag.right _ h) |>
    fun w => by rwa [eq] at w

end Input
end TLCA12.Offset.Pattern.Decision
