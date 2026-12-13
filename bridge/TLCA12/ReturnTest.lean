import TLCA12.ReturnCoverage

/-! Read the selected list twice. At every step, a pending word is a
prefix required on arrival. Extra suffixes can always be carried
through the path, so a least join suffices. -/
namespace TLCA12.Offset.Return
open Scheme

variable {X E : Type} [DecidableEq X] {D : Alphabet X}
  {s t z : List X} {a b : X} {f g : E → List X} {es : List E}

def pass (a b : X) (f g : E → List X) : List E → List X → Bool
  | [], _ => true
  | e :: rest, p =>
    decide (p <+: watch a b (f e) ∨ watch a b (f e) <+: p) &&
      pass a b f g rest (watch a b (g e) ++ p.drop (watch a b (f e)).length)

theorem necessary (h : Path D f g es s t) (dep : D.dep a b)
    (p : List X) (le : p <+: watch a b s) : pass a b f g es p = true := by
  induction es generalizing s p with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨r,⟨w,hs,hr⟩,tail⟩ := h
    have eq : watch a b s = watch a b (f e) ++ watch a b w := by
      simpa [watch] using hs.watch_eq dep
    rw [eq] at le
    rw [pass,Bool.and_eq_true,decide_eq_true_eq]
    refine ⟨List.prefix_or_prefix_of_prefix le (List.prefix_append ..),ih tail _ ?_⟩
    have lb := Cyclic.dropMono le (watch a b (f e)).length
    rw [List.drop_left] at lb
    obtain ⟨q,hq⟩ := lb
    refine ⟨q,?_⟩
    rw [List.append_assoc,hq]
    simpa [watch] using (hr.watch_eq dep).symm

theorem sufficient (h : ∀ a b, D.dep a b → pass a b f g es (watch a b z) = true) :
    ∃ w t, Path D f g es (z ++ w) t := by
  induction es generalizing z with
  | nil => exact ⟨[],_,Same.refl _⟩
  | cons e es ih =>
    have compat : Compatible D (f e) z := by
      intro a b dep
      have ok := h a b dep
      rw [pass,Bool.and_eq_true,decide_eq_true_eq] at ok
      exact ok.1.symm
    obtain ⟨x,⟨y,eq⟩,rep⟩ := Dual.residual compat
    have next : ∀ a b, D.dep a b → pass a b f g es (watch a b (g e ++ x)) = true := by
      intro a b dep
      have ok := h a b dep
      rw [pass,Bool.and_eq_true] at ok
      rw [show watch a b (g e ++ x) = watch a b (g e) ++ watch a b x
        from List.filter_append _ _,rep a b dep]
      exact ok.2
    obtain ⟨q,t,path⟩ := ih next
    refine ⟨y ++ q,t,_,⟨x ++ q,?_,?_⟩,path⟩
    · simpa using eq.symm.post q
    · rw [List.append_assoc]
      exact .refl _

theorem path_iff :
    (∃ s t, Path D f g es s t) ↔ ∀ a b, D.dep a b → pass a b f g es [] = true := by
  constructor
  · rintro ⟨s,t,h⟩ a b dep
    exact necessary h dep _ List.nil_prefix
  · intro h
    obtain ⟨x,t,run⟩ := sufficient (D := D) (f := f) (g := g) (es := es) (z := []) h
    exact ⟨_,_,run⟩

omit [DecidableEq X] in
theorem concat {rest : List E} :
    Path D f g (es ++ rest) s t ↔ ∃ r, Path D f g es s r ∧ Path D f g rest r t := by
  induction es generalizing s with
  | nil =>
    refine ⟨fun h => ⟨s,.refl _,h⟩,?_⟩
    rintro ⟨r,hr,tail⟩
    cases rest with
    | nil => exact (show Same D s r from hr).trans tail
    | cons e es =>
      obtain ⟨m,⟨q,eq,h⟩,next⟩ := tail
      exact ⟨m,⟨q,(show Same D s r from hr).trans eq,h⟩,next⟩
  | cons e es ih =>
    constructor
    · rintro ⟨m,first,path⟩
      obtain ⟨r,p,q⟩ := ih.mp path
      exact ⟨r,⟨m,first,p⟩,q⟩
    · rintro ⟨r,⟨m,first,p⟩,q⟩
      exact ⟨m,first,ih.mpr ⟨r,p,q⟩⟩

theorem scan_iff :
    Twice D f g es ↔ ∀ a b, D.dep a b → pass a b f g (es ++ es) [] = true := by
  rw [← path_iff]
  constructor
  · rintro ⟨s,m,t,l,r⟩
    exact ⟨s,t,concat.mpr ⟨m,l,r⟩⟩
  · rintro ⟨s,t,h⟩
    obtain ⟨m,l,r⟩ := concat.mp h
    exact ⟨s,m,t,l,r⟩

end TLCA12.Offset.Return
