import TLCA12.SpectrumCongr

/-! The one input declaration must serve several users before the
selector is set. Use the disjoint parameter blocks to realize all
the users' word extensions independently, one color at a time. -/
namespace TLCA12.Offset.Spectrum
open FomegaCollapse Scheme Palette LiftSite

variable {K L W Z : List Kind} {r : Nat} {X C : Type} {D : Alphabet X}
  {j : Kind} {cs : List C}

private theorem seqAppend (S : Action D (r+1) K) (u v : List X) (x : KVar K j) :
    (S.seq u x).sub (S.seq v) = S.seq (u ++ v) x := by
  induction u generalizing j with
  | nil => rfl
  | cons a u ih =>
    simp only [Action.seq,List.cons_append,Con.sub_sub]
    congr 1
    funext k y
    exact ih y

private theorem localAct (s : KSub L Z) (r : KSub W Z) (A : Con L j) :
    (A.ren (localRen L W)).sub (appendSub s r) = A.sub s := by
  rw [Con.ren_sub]
  congr 1
  funext k x
  exact appendLeft s r x

variable (p : Copies (r+1) C K L) (cs : List C) (S : Action D (r+1) K)
  {u v : C → List X}

/-- Instantiation is relative to the free selectors. -/
theorem factor (pre : ∀ c, ∃ q, Same D (v c) (u c ++ q)) :
    ∃ s : KSub L (L ++ names r cs K), KSub.Fits (r+1) s ∧
      ∀ A : Con K .star,
        ((A.sub (mix p cs S u)).sub
          (appendSub s (outerRen L (names r cs K)).toSub)).Conv (A.sub (mix p cs S v)) := by
  obtain ⟨q,eq⟩ := Classical.axiomOfChoice pre
  let W := names r cs K
  let f : C → KSub K (L ++ W) := fun c ⦃_⦄ x =>
    ((S.seq (q c) x).ren (p.put c)).ren (localRen L W)
  have ok (c) : KSub.Fits (r+1) (f c) := fun ⦃_⦄ x hx => ((S.bound _ x hx).ren _).ren _
  obtain ⟨s,hs,act⟩ := p.split f ok
  refine ⟨s,hs,?_⟩
  intro A
  rw [Con.sub_sub]
  apply Con.sub_congr
  intro j x
  simp only [mix,Stop.sub,localAct]
  have fixed :
      ((Con.var (index r cs x)).ren (outerRen L W)).sub
        (appendSub s (outerRen L W).toSub) = (Con.var (index r cs x)).ren (outerRen L W) :=
    appendRight s (outerRen L W).toSub _
  rw [fixed]
  apply Stop.congr
  intro c
  have move : ((S.seq (u c) x).ren (p.put c)).sub s =
      ((S.seq (u c ++ q c) x).ren (p.put c)).ren (localRen L W) := by
    rw [Con.ren_sub,← seqAppend,Con.sub_ren,Con.sub_ren]
    congr 1
    funext k y
    exact act c y
  rw [move]
  exact ((images S (eq c).symm x).ren _).ren _

end TLCA12.Offset.Spectrum
