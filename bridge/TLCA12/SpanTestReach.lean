import TLCA12.SpanTestIter

/-! A sufficiently long path in a substituted tree passes a free leaf in the original. -/
namespace TLCA12.Offset.SpanTest.Tree

variable {X Y Z : Type}

abbrev Path := List Bool

def copies (p : Path) : Nat → Path
  | 0 => []
  | n+1 => p ++ copies p n

theorem copies.add (p : Path) (m n : Nat) :
    copies p (m+n) = copies p m ++ copies p n := by
  induction m with
  | zero => simp [copies]
  | succ m ih => rw [Nat.succ_add,copies,copies,ih,List.append_assoc]

theorem copies.long {p : Path} (h : p ≠ []) (n : Nat) :
    n ≤ (copies p n).length := by
  have : 0 < p.length := by cases p <;> simp_all
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih => rw [copies,List.length_append]; omega

theorem copies.decompose {p q : Path} {m : Nat} (h : q <+: copies p m) :
    ∃ n r, r <+: p ∧ q = copies p n ++ r := by
  induction m generalizing q with
  | zero =>
    have e := h.eq_of_length (by have := h.length_le; simp [copies] at *; assumption)
    exact ⟨0,[],⟨p,rfl⟩,e⟩
  | succ m ih =>
    obtain ⟨s,hs⟩ := h
    rw [copies] at hs
    rcases List.append_eq_append_iff.mp hs with ⟨r,e,_⟩|⟨t,e,f⟩
    · exact ⟨0,q,⟨r,e.symm⟩,rfl⟩
    · obtain ⟨n,r,u,v⟩ := ih (q := t) ⟨s,f.symm⟩
      exact ⟨n+1,r,u,by rw [e,v,copies,List.append_assoc]⟩

theorem through {s : X → Tree Y} {A : Tree X} {B : Tree Y} {p : Path}
    (h : At (act s A) p B) (l : A.nodes ≤ p.length) :
    ∃ q x, q <+: p ∧ At A q (leaf x) := by
  induction A generalizing p with
  | leaf x => exact ⟨[],x,⟨p,rfl⟩,.root⟩
  | idx k => cases h; simp [nodes] at l
  | arr A C a b =>
    cases h with
    | root => simp [nodes] at l
    | left h =>
      obtain ⟨q,x,⟨u,rfl⟩,e⟩ := a h (by simp [nodes] at l; omega)
      exact ⟨false::q,x,⟨u,rfl⟩,.left e⟩
    | right h =>
      obtain ⟨q,x,⟨u,rfl⟩,e⟩ := b h (by simp [nodes] at l; omega)
      exact ⟨true::q,x,⟨u,rfl⟩,.right e⟩
  | all A a =>
    cases h with
    | root => simp [nodes] at l
    | under h =>
      obtain ⟨q,x,⟨u,rfl⟩,e⟩ := a h (by simp [nodes] at l; omega)
      exact ⟨false::q,x,⟨u,rfl⟩,.under e⟩

end TLCA12.Offset.SpanTest.Tree
