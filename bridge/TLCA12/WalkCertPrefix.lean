import TLCA12.WalkCertEncode

/-! An exact prefix test at every fixed order. The initial data are
finite. Each individual test just examines a finite normal form. -/
namespace TLCA12.Offset.Pattern.WalkRay
open FomegaCollapse Scheme SpanTest Spine
variable {V : Type} {K : List Kind} {G : Graph V} {D : Nat → Nat} {r : Nat}

/-- A single nonnegative grading suffices to eliminate the right action. -/
def OneSided (G : Graph V) (r : Nat) :=
  ∃ (K : List Kind) (A : V → Ty K) (s : KSub K K),
    Bounded r K ∧ (∀ x, (A x).Fits r) ∧ KSub.Fits r s ∧
    (∀ ⦃x a b⦄, G.fork x a b → (A x).Conv (.arr (A a) (A b))) ∧
    (∀ ⦃x y⦄, G.ask x y → ((A x).sub s).Conv (A y))

theorem remove (h : V → Nat)
    (f : ∀ ⦃x a b⦄, G.fork x a b → h a = h x ∧ h b = h x)
    (g : ∀ ⦃x y⦄, G.ask x y → h y = h x + 1) :
    G.Solution r ↔ OneSided G r := by
  constructor
  · rintro ⟨K,A,s,t,k,p,u,v,c,l,e⟩
    refine ⟨K,fun x => iterate t (h x) (A x),s,k,fun x => iterate_fits (p x) v _,u,?_,?_⟩
    · intro x a b q
      obtain ⟨z,w⟩ := f q
      dsimp only
      rw [z,w,← Graph.Observe.arr]
      exact Graph.Observe.conv _ _ (l q)
    · intro x y q
      dsimp only
      rw [g q]
      have cross : Commute t s := fun a => (c a).symm
      exact (Graph.Observe.swap cross _ _).trans (Graph.Observe.powers c (e q) 0 _)
  · rintro ⟨K,A,s,k,p,u,fork,ask⟩
    refine ⟨K,A,s,KSub.identity,k,p,u,fun ⦃_⦄ _ h => h,?_,fork,?_⟩
    · intro a
      rw [Con.sub_id,Con.sub_id]
      exact .refl _
    · intro x y q
      rw [Con.sub_id]
      exact ask q

theorem nf_pile (n : Nat) (A : Ty K) : nf (pile n A) = pile n (nf A) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change nf (.arr (pile n A) (pile n A)) = _
    rw [nf_arr,ih]
    rfl

theorem cancel {n : Nat} {A B : Ty K} (e : (pile n A).Conv (pile n B)) : A.Conv B := by
  have h := nf_eq e
  rw [nf_pile,nf_pile] at h
  have inj (i : Nat) (a b : Ty K) (eq : pile i a = pile i b) : a = b := by
    induction i with
    | zero => exact eq
    | succ _ ih => exact ih (Con.arr.inj eq).1
  exact (conv_nf A).trans (by rw [inj _ _ _ h]; exact (conv_nf B).symm)

theorem strip {A : Ty K} {n : Nat} (h : (pile n A).Fits r) : A.Fits r := by
  induction n with
  | zero => exact h
  | succ _ ih => exact ih h.1

def Prefix (D : Nat → Nat) (r : Nat) :=
  ∃ (K : List Kind) (A : Ty K) (s : KSub K K),
    Bounded r K ∧ A.Fits r ∧ KSub.Fits r s ∧
    ∀ n, ∃ B, nf (iterate s n A) = pile (total D n) B

theorem prefix_iff : (graph D).Solution r ↔ Prefix D r := by
  constructor
  · intro sol
    have u : OneSided (graph D) r :=
      (remove (G := graph D) Prod.fst
        (by rintro _ _ _ ⟨_,_,rfl,rfl,rfl⟩; exact ⟨rfl,rfl⟩)
        (by rintro _ _ ⟨_,rfl,rfl⟩; rfl)).mp sol
    obtain ⟨K,A,s,k,p,h,f,g⟩ := u
    have expand (n j : Nat) : (A (n,j)).Conv (pile j (A (n,0))) := by
      induction j with
      | zero => exact .refl _
      | succ j ih =>
        exact (f (a := (n,j)) (b := (n,j)) ⟨n,j,rfl,rfl,rfl⟩).trans (.arr ih ih)
    have each (n : Nat) : (iterate s n (A (0,0))).Conv (pile (total D n) (A (n,0))) := by
      induction n with
      | zero => exact .refl _
      | succ n ih =>
        have a := ih.sub s
        rw [pile_sub] at a
        rw [total,pile_add]
        exact a.trans (pile_conv ((g (y := (n+1,D n)) ⟨n,rfl,rfl⟩).trans (expand _ _)) _)
    refine ⟨K,A (0,0),s,k,p _,h,fun n => ⟨nf (A (n,0)),?_⟩⟩
    rw [nf_eq (each n),nf_pile]
  · rintro ⟨K,A,s,k,p,u,e⟩
    let B := fun n => (e n).choose
    have eq (n) : nf (iterate s n A) = pile (total D n) (B n) := (e n).choose_spec
    have actual (n) : (iterate s n A).Conv (pile (total D n) (B n)) := by
      rw [← eq]
      exact conv_nf _
    refine graph_iff.mpr ⟨K,B,s,KSub.identity,k,?_,u,fun ⦃_⦄ _ h => h,?_,?_⟩
    · intro n
      have h := nf_fits (iterate_fits p u n)
      rw [eq] at h
      exact strip h
    · intro a
      rw [Con.sub_id,Con.sub_id]
      exact .refl _
    · intro n
      rw [Con.sub_id]
      have t := ((actual n).sub s).symm.trans (actual (n+1))
      rw [pile_sub,total,pile_add] at t
      exact cancel t

theorem tiny_prefix : Tiny (graph D) r ↔ Prefix D r := tiny_iff.trans prefix_iff

theorem judgement_prefix : Judgements D r ↔ Prefix D r :=
  judgement.trans (graph_iff.symm.trans prefix_iff)

end TLCA12.Offset.Pattern.WalkRay
