import TLCA12.ReturnJoin

/-! A finite sequence of prefix replacements on traces is either
empty as a relation or again a single prefix replacement. -/
namespace TLCA12.Offset.Return
open Scheme
variable {X E : Type} [DecidableEq X] {D : Alphabet X}
  {u v s t : List X} {f g : E → List X} {es : List E}

def Replace (D : Alphabet X) (u v s t : List X) : Prop :=
  ∃ w, Same D s (u ++ w) ∧ Same D t (v ++ w)

def Path (D : Alphabet X) (f g : E → List X) : List E → List X → List X → Prop
  | [], s, t => Same D s t
  | e :: es, s, t => ∃ r, Replace D (f e) (g e) s r ∧ Path D f g es r t

def Form (D : Alphabet X) (f g : E → List X) (es : List E) (u v : List X) :=
  ∀ s t, Path D f g es s t ↔ Replace D u v s t

theorem compress (h : Path D f g es s t) : ∃ u v, Form D f g es u v := by
  induction es generalizing s with
  | nil =>
    refine ⟨[],[],fun a b => ?_⟩
    constructor
    · intro eq
      exact ⟨b,eq,.refl _⟩
    · rintro ⟨q,x,y⟩
      exact x.trans y.symm
  | cons e es ih =>
    obtain ⟨r,⟨w,_,hw⟩,tail⟩ := h
    obtain ⟨a,b,rep⟩ := ih tail
    obtain ⟨z,hz,_⟩ := (rep _ _).mp tail
    obtain ⟨x,y,same,least⟩ := Return.join (overlap (hw.symm.trans hz))
    refine ⟨f e ++ x,b ++ y,?_⟩
    intro start finish
    constructor
    · rintro ⟨m,⟨w',hs,hm⟩,rest⟩
      obtain ⟨z',hp,ht⟩ := (rep _ _).mp rest
      obtain ⟨q,l,r⟩ := least w' z' (hm.symm.trans hp)
      exact ⟨q,by simpa using hs.trans (l.pre (f e)),by simpa using ht.trans (r.pre b)⟩
    · rintro ⟨q,hs,ht⟩
      refine ⟨(g e ++ x) ++ q,⟨x ++ q,by simpa using hs,?_⟩,(rep _ _).mpr ?_⟩
      · rw [List.append_assoc]
        exact .refl _
      · refine ⟨y ++ q,?_,by simpa using ht⟩
        simpa using same.post q

def Twice (D : Alphabet X) (f g : E → List X) (es : List E) :=
  ∃ s m t, Path D f g es s m ∧ Path D f g es m t

theorem twice_iff : Twice D f g es ↔ ∃ u v, Form D f g es u v ∧ Compatible D u v := by
  constructor
  · rintro ⟨s,m,t,left,right⟩
    obtain ⟨u,v,h⟩ := compress left
    obtain ⟨w,_,l⟩ := (h _ _).mp left
    obtain ⟨z,r,_⟩ := (h _ _).mp right
    exact ⟨u,v,h,overlap (r.symm.trans l)⟩
  · rintro ⟨u,v,h,ok⟩
    obtain ⟨x,y,p,_⟩ := Return.join ok
    exact ⟨u ++ y,v ++ y,v ++ x,(h _ _).mpr ⟨y,.refl _,.refl _⟩,
      (h _ _).mpr ⟨x,p.symm,.refl _⟩⟩

end TLCA12.Offset.Return
