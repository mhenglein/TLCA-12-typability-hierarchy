import TLCA12.ReturnPath

/-! Two traversals are enough. The initial word can depend on the
number of traversals. No fixed point or infinite run is asserted. -/
namespace TLCA12.Offset.Return
open Scheme

variable {X E : Type} [DecidableEq X] {D : Alphabet X}
  {u v s t : List X} {f g : E → List X} {es : List E}

def Laps (D : Alphabet X) (f g : E → List X) (es : List E) :
    Nat → List X → List X → Prop
  | 0, s, t => s = t
  | n+1, s, t => ∃ m, Laps D f g es n s m ∧ Path D f g es m t

omit [DecidableEq X] in
private theorem append_laps (form : Form D f g es u v) {n : Nat}
    (r : Laps D f g es n s t) (x : List X) : Laps D f g es n (s ++ x) (t ++ x) := by
  induction n generalizing t with
  | zero => exact congrArg (· ++ x) (show s = t from r)
  | succ k ih =>
    obtain ⟨m,steps,h⟩ := r
    obtain ⟨w,left,right⟩ := (form _ _).mp h
    exact ⟨m ++ x,ih steps,(form _ _).mpr
      ⟨w ++ x,by simpa using left.post x,by simpa using right.post x⟩⟩

theorem repeatable (can : Twice D f g es) (n : Nat) :
    ∃ s t, Laps D f g es n s t := by
  obtain ⟨a,b,h,ok⟩ := twice_iff.mp can
  obtain ⟨p,x,y,l,r,apart⟩ := factor ok
  suffices ∃ s q, Apart D x q ∧ Laps D f g es n s (p ++ q) by
    obtain ⟨s,q,_,steps⟩ := this
    exact ⟨s,_,steps⟩
  induction n with
  | zero => exact ⟨p,[],by simp [Apart],by simp [Laps]⟩
  | succ n ih =>
    obtain ⟨s,q,old,steps⟩ := ih
    refine ⟨s ++ x,y ++ q,?_,(p ++ q) ++ x,append_laps h steps x,(h _ _).mpr ⟨q,?_,?_⟩⟩
    · intro a ha b hb
      rcases List.mem_append.mp hb with hl|hr
      · exact apart a ha b hl
      · exact old a ha b hr
    · have eq := (exchange old).symm.pre p
      rw [List.append_assoc]
      exact eq.trans (by simpa using l.symm.post q)
    · simpa using r.symm.post q

theorem unbounded_iff : (∀ n, ∃ s t, Laps D f g es n s t) ↔ Twice D f g es := by
  refine ⟨?_,repeatable⟩
  intro all
  obtain ⟨s,t,m,⟨a,_,left⟩,right⟩ := all 2
  exact ⟨a,m,t,left,right⟩

theorem compatible_path_iff :
    (∃ s t, Path D f g es s t ∧ Compatible D s t) ↔ Twice D f g es := by
  constructor
  · rintro ⟨s,t,path,ok⟩
    obtain ⟨u,v,form⟩ := compress path
    obtain ⟨w,hs,ht⟩ := (form _ _).mp path
    apply twice_iff.mpr
    refine ⟨u,v,form,?_⟩
    intro a b dep
    have left : watch a b u <+: watch a b s := ⟨watch a b w,by
      simpa [watch] using (hs.watch_eq dep).symm⟩
    have right : watch a b v <+: watch a b t := ⟨watch a b w,by
      simpa [watch] using (ht.watch_eq dep).symm⟩
    rcases ok a b dep with h|h
    · exact List.prefix_or_prefix_of_prefix (left.trans h) right
    · exact List.prefix_or_prefix_of_prefix left (right.trans h)
  · intro twice
    obtain ⟨u,v,form,ok⟩ := twice_iff.mp twice
    exact ⟨u,v,(form _ _).mpr ⟨[],by simp [Same.refl],by simp [Same.refl]⟩,ok⟩

end TLCA12.Offset.Return
