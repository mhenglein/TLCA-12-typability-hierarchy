import TLCA12.ParameterFunds

/-! A pending argument passes to the environment intact. An
abstraction without pending arguments takes a proper type. -/
namespace TLCA12.Offset.Pattern.Parameter.Third
open TLCA12.Cost FomegaCollapse Spine Scheme SpanTest Raw
variable {K V W : List Kind} {i j k : Kind} {s t : KSub K K} {D : List (Ty K)}
variable {M N : Nat}

variable {X : Sources V K} {q : Calls K j i}

theorem Funds.pop {a : Con (k :: V) i} {b : Source K k}
    (g : Funds s t a N (extend X b) q) :
    Funds s t (.lam a) N X (.push b q) := by
  obtain ⟨E,r,w⟩ := g
  refine ⟨E,r,?_⟩
  intro D sub u h p m
  cases m with
  | @push _ _ x _ p _ e a' =>
    have y := w sub (h.extend e) a'
    apply y.conv
    apply Args.conv
    rw [Con.sub,← plug a u x]
    exact (Con.Conv.beta _ _).symm

theorem Funds.lam {a : Con (.star :: V) i}
    (g : Funds s t a N (extend X (plain s t (blank K .star))) (.nil : Calls K i i)) :
    Funds s t (.lam a) N X (.nil : Calls K (.arr .star i) (.arr .star i)) := by
  obtain ⟨E,r,w⟩ := g
  refine ⟨E,r,?_⟩
  intro D sub u h p m
  cases m
  intro x z
  have f : Forest s t D x := z
  have e : (plain s t (blank K .star)).accepts D x := ⟨f.root.link _,z⟩
  have y := w sub (h.extend e) .nil
  apply y.conv
  rw [Args.run,Args.run,Con.sub,← plug a u x]
  exact (Con.Conv.beta _ _).symm

variable {g : Con V (.arr k i)} {a : Con V k}

theorem Funds.low {L : Nat} (v : Fits s t L X)
    (w : Funds s t g M X (.push (plain s t (a.sub (refs X))) q))
    (y : Funds s t a N X (.nil : Calls K k k)) :
    Funds s t (g.ap a) (M+N) X q := by
  obtain ⟨E,l,h⟩ := w
  obtain ⟨F,r,z⟩ := y
  refine ⟨E++F,?_,?_⟩
  · rw [List.length_append];exact Nat.add_le_add l r
  intro D sub u e p c
  have b := z (fun _ h => sub (List.mem_append_right _ h)) e .nil
  exact h (fun _ z => sub (List.mem_append_left _ z)) e (.push ⟨v.link e a,b⟩ c)

theorem Funds.high (h : Funds s t g M X (.push (instances X a) q)) :
    Funds s t (g.ap a) M X q := by
  obtain ⟨E,l,v⟩ := h
  refine ⟨E,l,?_⟩
  intro D sub u e p c
  exact v sub e (.push ⟨u,e,rfl⟩ c)

end TLCA12.Offset.Pattern.Parameter.Third
