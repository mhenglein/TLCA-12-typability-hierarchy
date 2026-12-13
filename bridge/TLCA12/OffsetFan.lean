import TLCA12.SchemeExamples
import TLCA12.Offset

/-!
A client has an ordered list of slots. Check each supplier after its
own substitution word. Exactly when is simultaneous cut safe?
-/
namespace TLCA12.Offset.Fan
open FomegaCollapse Scheme

variable {E X : Type} {D : Alphabet X} {r : Nat} {es : List E}
  {w : E → List X} {f : E → Tm} {m : Tm}

/-- No word on the result. Slot names may repeat. -/
def Checked (D : Alphabet X) (r : Nat) (es : List E) (w : E → List X)
    (f : E → Tm) (m : Tm) :=
  ∃ (K : List Kind) (S : Action D r K) (B : E → Con K .star) (T : Con K .star),
    Ranked r (es.map B) m T ∧ ∀ e ∈ es, (B e).Fits r ∧ Ranked r [] (f e) (S.run (w e) (B e))

def Ordinary (r : Nat) (es : List E) (f : E → Tm) (m : Tm) :=
  ∃ (K : List Kind) (B : E → Con K .star) (T : Con K .star),
    Ranked r (es.map B) m T ∧ ∀ e ∈ es, Ranked r [] (f e) (B e)

def delta : Tm := .lam (.ap (.var 0) (.var 0))

def plug (es : List E) (f : E → Tm) (m : Tm) :=
  m.sub (fun i => ((es[i]?).map f).getD delta)

theorem admit (h : Ordinary r es f m) (D : Alphabet X) (w : E → List X) :
    Checked D r es w f m := by
  obtain ⟨K,B,T,t,g⟩ := h
  exact ⟨K,.idle ..,B,T,t,by simpa only [Action.idle_run] using fun e he => And.intro (g e he).fits (g e he)⟩

theorem cut (h : Ordinary r es f m) :
    ∃ (K : List Kind) (T : Con K .star), Ranked r [] (plug es f m) T := by
  obtain ⟨K,B,T,t,g⟩ := h
  refine ⟨K,T,t.cut _ ?_⟩
  intro i A hi _
  rw [List.getElem?_map] at hi
  obtain ⟨e,get,rfl⟩ := Option.map_eq_some_iff.mp hi
  simpa only [get,Option.map_some,Option.getD_some] using g e (List.mem_of_getElem? get)

theorem align (h : Checked D r es w f m)
    (joint : ∃ z, ∀ u ∈ es.map w, ∃ s, Same D (u ++ s) z) : Ordinary r es f m := by
  obtain ⟨z,hz⟩ := joint
  obtain ⟨K,S,B,T,t,g⟩ := h
  refine ⟨K,fun e => S.run z (B e),S.run z T,?_,?_⟩
  · simpa only [List.map_map,Function.comp_def,Action.seq_eq] using
      t.sub (S.seq z) (S.bound _)
  · intro e he
    obtain ⟨s,hs⟩ := hz (w e) (List.mem_map_of_mem he)
    have term := (g e he).2.sub (S.seq s) (S.bound _)
    rw [List.map_nil,S.seq_eq,← S.apply_append] at term
    exact term.conv (S.congr hs _) (S.fit _ (g e he).1)

def name (K : List Kind) : Con K .star :=
  .all .star (.arr (.var .top) (.var .top))

theorem good (K : List Kind) (r : Nat) : (name K).Fits r :=
  ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩

theorem duplicate (K : List Kind) (r : Nat) :
    Ranked r [] delta (.arr (name K) (name K)) := by
  have var : Ranked r [name K] (.var 0) (name K) := .var rfl (good _ _)
  have use : Ranked r [name K] (.var 0) (.arr (name K) (name K)) :=
    .inst (name K) var (good _ _)
  exact .lam (.ap use var) (good _ _)

variable [DecidableEq X]

/-- Any failing pair gives the same normal supplier at all slots
and a normal two-variable application as client. -/
theorem clash {a b : E} (ha : a ∈ es) (hb : b ∈ es)
    (bad : ¬ Compatible D (w a) (w b)) :
    ∃ t, t.Normal ∧ plug es (fun _ => delta) t = .ap delta delta ∧
      ∀ i, Checked D i es w (fun _ => delta) t := by
  classical
  have ne : b ≠ a := by
    rintro rfl
    exact bad (fun _ _ _ => Or.inl ⟨[],List.append_nil _⟩)
  let t := Tm.ap (.var (es.idxOf a)) (.var (es.idxOf b))
  have atA : es[es.idxOf a]? = some a := by
    simp [List.idxOf_lt_length_iff.mpr ha,List.getElem_idxOf (List.idxOf_lt_length_iff.mpr ha)]
  have atB : es[es.idxOf b]? = some b := by
    simp [List.idxOf_lt_length_iff.mpr hb,List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hb)]
  refine ⟨t,by simp [t,Tm.Normal],by simp [plug,t,Tm.sub,atA,atB],?_⟩
  intro i
  obtain ⟨K,S,P,p,left,right⟩ :=
    (separation D [w a] (w b) i).mpr (by simp [Free,bad])
      (name []) (.arr (name []) (name [])) (good _ _) ⟨good _ _,good _ _⟩
  let B (e : E) := if e = a then Con.arr P (name K)
    else if e = b then P else Con.arr (name K) (name K)
  refine ⟨K,S,B,name K,.ap (a := P) (.var (by simp [atA,B]) ⟨p,good _ _⟩)
    (.var (by simp [atB,B,ne]) p),?_⟩
  intro e _
  refine ⟨?_,?_⟩
  · unfold B
    split
    · exact ⟨p,good _ _⟩
    split
    · exact p
    · exact ⟨good _ _,good _ _⟩
  have fixed (u : List X) (A : Con K .star) :
      S.run u (.arr A (name K)) = .arr (S.run u A) (name K) := by
    rw [← S.seq_eq,Con.sub,S.seq_eq]
    rfl
  by_cases first : e = a
  · subst e
    rw [show B a = .arr P (name K) from ite_eq_left rfl,fixed,left _ List.mem_cons_self]
    exact duplicate K i
  by_cases second : e = b
  · subst e
    rw [show B b = P by simp [B,ne],right]
    exact duplicate K i
  rw [show B e = .arr (name K) (name K) by simp [B,first,second],← S.seq_eq]
  exact duplicate K i

end TLCA12.Offset.Fan
