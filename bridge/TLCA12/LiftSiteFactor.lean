import TLCA12.LiftSitePack

/-! The one input declaration must serve several users before the
selector is set. Use the disjoint parameter blocks to realize all
the users' word extensions independently, one color at a time. -/
namespace TLCA12.Offset.LiftSite.Copies
open FomegaCollapse Scheme Palette

variable {K L W Z : List Kind} {i : Nat} {X C : Type} {D : Alphabet X}
  {j : Kind} {cs : List C}

private theorem congrFeed (q : Con W (Choice.arity j cs)) (f g : C → Con W j)
    (h : ∀ c, (f c).Conv (g c)) :
    (Choice.feed cs q f).Conv (Choice.feed cs q g) := by
  suffices ∀ r, q.Conv r → (Choice.feed cs q f).Conv (Choice.feed cs r g) from this q (.refl _)
  induction cs with
  | nil => exact fun _ e => e
  | cons c cs ih => exact fun r e => ih (q.ap (f c)) (r.ap (g c)) (.ap e (h c))

private theorem seqAppend (S : Action D i K) (u v : List X) (x : KVar K j) :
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

variable (p : Copies i C K L) (cs : List C) (S : Action D i K)
  {u v : C → List X}

/-- Instantiation is relative to the free selectors. -/
theorem factor (pre : ∀ c, ∃ q, Same D (v c) (u c ++ q)) :
    ∃ s : KSub L (L ++ selectors cs K), KSub.Fits (i+1) s ∧
      ∀ A : Con K .star,
        ((A.sub (p.mix cs S u)).sub
          (appendSub s (outerRen L (selectors cs K)).toSub)).Conv (A.sub (p.mix cs S v)) := by
  obtain ⟨q,eq⟩ := Classical.axiomOfChoice pre
  let W := selectors cs K
  let f : C → KSub K (L ++ W) := fun c ⦃_⦄ x =>
    ((S.seq (q c) x).ren (p.put c)).ren (localRen L W)
  have ok (c) : KSub.Fits i (f c) := fun ⦃_⦄ x hx => ((S.bound _ x hx).ren _).ren _
  obtain ⟨s,hs,act⟩ := p.split f ok
  refine ⟨s,fun ⦃_⦄ x _ => (hs x (bound p.bounded x)).mono (Nat.le_succ _),?_⟩
  intro A
  rw [Con.sub_sub]
  apply Con.sub_congr
  intro j x
  simp only [mix,Choice.feedSub,localAct]
  have fixed :
      ((Con.var (name cs x)).ren (outerRen L W)).sub
        (appendSub s (outerRen L W).toSub) = (Con.var (name cs x)).ren (outerRen L W) :=
    appendRight s (outerRen L W).toSub _
  rw [fixed]
  apply congrFeed
  intro c
  have move : ((S.seq (u c) x).ren (p.put c)).sub s =
      ((S.seq (u c ++ q c) x).ren (p.put c)).ren (localRen L W) := by
    rw [Con.ren_sub,← seqAppend,Con.sub_ren,Con.sub_ren]
    congr 1
    funext k y
    exact act c y
  rw [move]
  exact ((images S (eq c).symm x).ren _).ren _

end TLCA12.Offset.LiftSite.Copies
