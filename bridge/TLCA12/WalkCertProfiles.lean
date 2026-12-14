import TLCA12.WalkCertQuad

/-! A finite enumeration for related argument tuples. The first
vector supplies projection offsets, shared in all four observations.
The second supplies constants, which can differ. -/
namespace TLCA12.Offset.Pattern.WalkRay.Response.Scale
open FomegaCollapse Spine
variable {K : List Kind} {i j k : Kind} {I : Type}

abbrev State := (Nat → Nat) × (Nat → Nat)
abbrev Choice (k : Kind) := Nat → Nat → Dom k
abbrev Plan (k : Kind) := State → Args k

def choices (k : Kind) : List (Choice k) :=
  (fun _ z => constant k z) ::
    (slots k).map (fun u p _ => curry k (fun a => u a + p))

def plans : (k : Kind) → Nat → List (Plan k)
  | .star,_ => [fun _ => ()]
  | .arr i j,n => (choices i).flatMap (fun g =>
      (plans j (n+1)).map (fun h w => (g (w.1 n) (w.2 n),h w)))

def arity : Kind → Nat
  | .star => 0
  | .arr _ j => arity j + 1

theorem order (e : (i.arr j).order ≤ 2) : i.order ≤ 1 ∧ j.order ≤ 2 := by
  simp [Kind.order] at e
  omega

theorem flat {f : Dom k} (h : Flat k f) : constant k (read k f (empty k)) = f := by
  apply ext
  intro a
  rw [read_constant,h (empty k) a]

theorem choose {f g u v : Dom k} {C} (e : k.order ≤ 1) (h : Q C k f g u v) :
    ∃ s ∈ choices k, ∃ p a b c d, s p a = f ∧ s p b = g ∧ s p c = u ∧ s p d = v := by
  rcases split e h with ⟨a,b,c,d⟩|⟨rfl,rfl,rfl⟩
  · exact ⟨_,List.mem_cons_self,0,_,_,_,_,flat a,flat b,flat c,flat d⟩
  rcases shape e h.1 with ⟨d,v⟩|⟨w,l,d,v⟩
  · have y : constant k d = f := ext fun a => (read_constant _ _).trans (v a).symm
    exact ⟨_,List.mem_cons_self,0,d,d,d,d,y,y,y,y⟩
  · have y : curry k (fun a => w a + d) = f := ext fun a =>
      (read_curry _ _).trans (v a).symm
    exact ⟨_,List.mem_cons_of_mem _ (List.mem_map_of_mem l),d,0,0,0,0,y,y,y,y⟩

def put (a : Nat → Nat) (n i : Nat) : Nat → Nat :=
  fun j => if j = n then i else a j

theorem later_plan {h : Plan k} {n m} (l : h ∈ plans k n) (e : m < n)
    (p z : Nat → Nat) (x y : Nat) :
    h (put p m x,put z m y) = h (p,z) := by
  induction k generalizing n with
  | star => rfl
  | arr i j _ ih =>
    rw [plans] at l
    obtain ⟨_,_,v⟩ := List.mem_flatMap.mp l
    obtain ⟨_,g,rfl⟩ := List.mem_map.mp v
    simp only [ih g (by omega),put,ite_eq_right (show n ≠ m by omega)]
    rfl

theorem cover {C} {a b c d : Args k} (e : k.order ≤ 2) (u : Inputs C k a b c d) (n) :
    ∃ h ∈ plans k n, ∃ p y z r t,
        h (p,y) = a ∧ h (p,z) = b ∧ h (p,r) = c ∧ h (p,t) = d := by
  induction k generalizing n with
  | star => exact ⟨_,List.mem_cons_self,fun _ => 0,fun _ => 0,fun _ => 0,
      fun _ => 0,fun _ => 0,rfl,rfl,rfl,rfl⟩
  | arr i j _ ih =>
    obtain ⟨l,m⟩ := order e
    obtain ⟨g,G,x,y,z,r,t,A,B,D,E⟩ := choose l u.1
    obtain ⟨f,F,p,Y,Z,R,T,a',b',c',d'⟩ := ih m u.2 (n+1)
    rw [plans]
    refine ⟨_,List.mem_flatMap.mpr ⟨g,G,List.mem_map_of_mem F⟩,put p n x,
      put Y n y,put Z n z,put R n r,put T n t,?_⟩
    simp only [later_plan F (Nat.lt_succ_self n),a',b',c',d']
    simp [put,A,B,D,E]
    exact ⟨rfl,rfl,rfl,rfl⟩

theorem plan_input (R : Family I) {h : Plan k} {n} (e : k.order ≤ 2)
    (l : h ∈ plans k n) (w : I → State)
    (add : ∀ j < n + arity k, ∀ f, R.rel f → R.rel (fun x => f x + (w x).1 j))
    (val : ∀ j < n + arity k, R.rel (fun x => (w x).2 j)) :
    R.inputs k (fun x => h (w x)) := by
  induction k generalizing n with
  | star => trivial
  | arr i j _ ih =>
    rw [plans] at l
    obtain ⟨g,G,v⟩ := List.mem_flatMap.mp l
    obtain ⟨f,F,rfl⟩ := List.mem_map.mp v
    obtain ⟨lo,m⟩ := order e
    rw [arity] at add val
    refine ⟨R.intro (fun a p => ?_),ih m F (fun j q => add _ (by omega)) (fun j q => val _ (by omega))⟩
    rcases List.mem_cons.mp G with rfl | q
    · simp only [read_constant]
      exact val n (by omega)
    obtain ⟨u,T,rfl⟩ := List.mem_map.mp q
    simp only [read_curry]
    exact add n (by omega) _ ((columns R lo a).mp p u T)

end TLCA12.Offset.Pattern.WalkRay.Response.Scale
