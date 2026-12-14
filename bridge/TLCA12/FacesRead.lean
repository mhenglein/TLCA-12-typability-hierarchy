import TLCA12.FacesCoordinates
import TLCA12.PaletteReduction

/-! A single depth for all vertex and port judgements. A coordinate of
the finite context is read at a projection chosen by the color. -/
namespace TLCA12.Offset.Faces
open FomegaCollapse Network Palette Scheme Coordinates

variable {V E X C : Type} {G : Diagram V E X} {p : V → Option Tm} {l : Codes G C}

def Observed (l : Codes G C) (p : V → Option Tm) :=
  ∃ (A : V → Tree) (B : E → Tree) (δ : C → Dim),
    (∀ v m, p v = some m → Good ((G.slots v).map B) m (A v)) ∧
    ∀ e, Good [(A (G.src e)).act (δ (l.send e))] (.var 0) ((B e).act (δ (l.recv e)))

/-- The generic types fit one. Each color has a single closed substitution
which is shared by every producer and every consumer. -/
def Templates (l : Codes G C) (p : V → Option Tm) :=
  ∃ (W : List Kind) (A : V → Con W .star) (B : E → Con W .star) (f : C → KSub W []),
    (∀ c, KSub.Fits 1 (f c)) ∧ (∀ v, (A v).Fits 1) ∧ (∀ e, (B e).Fits 1) ∧
    (∀ v m, p v = some m → Ranked 1 ((G.slots v).map B) m (A v)) ∧
    ∀ e, Ranked 1 [(A (G.src e)).sub (f (l.send e))] (.var 0) ((B e).sub (f (l.recv e)))

private theorem bound {Z : Type} (fin : FiniteGraph Z) (P : Z → Nat → Prop)
    (h : ∀ z, ∃ d, ∀ k, d ≤ k → P z k) : ∃ d, ∀ k, d ≤ k → ∀ z, P z k := by
  obtain ⟨xs,nd,all⟩ := fin
  suffices ∃ d, ∀ k, d ≤ k → ∀ z ∈ xs, P z k by
    obtain ⟨d,hd⟩ := this
    exact ⟨d,fun k hk z => hd k hk z (all z)⟩
  clear all nd
  induction xs with
  | nil => exact ⟨0,by simp⟩
  | cons z xs ih =>
    obtain ⟨d,hd⟩ := ih
    obtain ⟨e,he⟩ := h z
    refine ⟨max d e,fun k hk w mem => ?_⟩
    rcases List.mem_cons.mp mem with rfl | m
    · exact he k (by omega)
    · exact hd k (by omega) w m

private theorem edge {n k : Nat} {u v : Dim} {t b : Tree}
    (ht : Target.support t ≤ n) (hb : Target.support b ≤ n)
    (h : Target.Mini [Target.eval k (t.act u) Target.initial] (.var 0)
      (Target.eval k (b.act v) Target.initial)) :
    Ranked 1 [(displayTree n k t).sub (images n (bit u))] (.var 0)
      ((displayTree n k b).sub (images n (bit v))) := by
  have start := (fits n k t).sub (images_fit n (bit u))
  have stop := (fits n k b).sub (images_fit n (bit v))
  have cutIn := Ranked.conv (.var (Γ := [(displayTree n k t).sub (images n (bit u))])
    (i := 0) rfl start) (face u k t ht) (Target.read_fits _ _)
  exact .conv (changeInput cutIn (h.has.toRanked Target.singletonNames)) (face v k b hb).symm stop

theorem read (fin : FiniteGraph V) (ports : FiniteGraph E) (h : Observed l p) :
    Templates l p := by
  obtain ⟨A,B,δ,term,test⟩ := h
  obtain ⟨a,ha⟩ := bound fin (fun v n => Target.support (A v) ≤ n) (fun _ => ⟨_,fun _ h => h⟩)
  obtain ⟨b,hb⟩ := bound ports (fun e n => Target.support (B e) ≤ n) (fun _ => ⟨_,fun _ h => h⟩)
  let n := max a b
  let varTyping (e : E) (k : Nat) :=
    Target.Mini [Target.eval k ((A (G.src e)).act (δ (l.send e))) Target.initial] (.var 0)
      (Target.eval k ((B e).act (δ (l.recv e))) Target.initial)
  let labTyping (v : V) (k : Nat) :=
    ∀ m, p v = some m → Target.Mini (Target.display k (env n) ((G.slots v).map B)) m
      (Target.eval k (A v) (env n))
  have termBound (v) : ∃ d, ∀ k, d ≤ k → labTyping v k := by
    cases eq : p v with
    | none =>
      refine ⟨0,fun _ _ _ e => ?_⟩
      rw [eq] at e
      contradiction
    | some m =>
      obtain ⟨d,g⟩ := term v m eq
      refine ⟨d,fun k hk m' e => ?_⟩
      rw [eq] at e
      cases e
      exact g k hk (env n)
  obtain ⟨d,hd⟩ := bound fin labTyping termBound
  obtain ⟨e,he⟩ := bound ports varTyping (by
    intro i
    obtain ⟨q,hq⟩ := test i
    exact ⟨q,fun k hk => hq k hk Target.initial⟩)
  let k := max d e
  let s := KSub.first (bot [])
  let f (c : C) : KSub (kinds n) [] := fun ⦃_⦄ y => (images n (bit (δ c)) y).sub s
  have fs : KSub.Fits 1 s := KSub.Fits.first botFits
  refine ⟨kinds n,fun v => displayTree n k (A v),fun i => displayTree n k (B i),f,
    fun c => (images_fit n (bit (δ c))).comp fs,fun _ => fits ..,fun _ => fits ..,?_,?_⟩
  · intro v m eq
    have g := (hd k (Nat.le_max_left ..) v m eq).has.toRanked (names n)
    simpa only [Target.display,List.map_map,Function.comp_def,displayTree] using g
  · intro i
    have h := edge (ha n (Nat.le_max_left ..) (G.src i)) (hb n (Nat.le_max_right ..) i)
      (he k (Nat.le_max_right ..) i)
    simpa only [List.map_cons,List.map_nil,Con.sub_sub,f] using h.sub s fs

end TLCA12.Offset.Faces
