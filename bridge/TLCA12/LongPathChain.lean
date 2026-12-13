import TLCA12.LongPathRoute

/-! A route need never revisit the same occurrence. Each visited
node yields the same branch test at every incoming slot. Retain
one unreduced type while composing the selected steps. -/
namespace TLCA12.Offset.LongPath
open FomegaCollapse Scheme Network Return Spine Cost

variable {V E X : Type} {G : Diagram V E X} {K : List Kind}
  {D : Alphabet X} {r j H q L M k n : Nat} {S : Action D r K}
  {A : V → Con K .star} {B : E → Con K .star}
  {w : X → Nat} {s t : List X} {v z : V} {es : List E}

structure Track (r j q N n : Nat) (U : Con K .star) (W : List Kind) where
  domain : Con W .star
  last : Con W .star
  fits : domain.Fits r
  orig : Origin r domain 0 U
  depth : height last ≤ N+n*span q N
  testAt : Ranked r [domain] (Cost.test j n) last

def Done (r j q N n : Nat) :=
  ∃ (W : List Kind) (C : Con W .star), height C ≤ N+(n+1)*span q N ∧
    Ranked r [] (Tm.tail j (Tm.chain j n)) C

theorem follow [DecidableEq X]
    (h : Budget G S A B j H q L) (hw : ∀ x, Shallow (w x) (S.op x))
    (wt : ∀ e, mass w (G.take e) ≤ k)
    (eq : ∀ a b, Same D a b → mass w a = mass w b)
    (walk : Route G v es z) (run : Path D G.give G.take es s t)
    (small : mass w s + k * es.length ≤ M)
    {W : List Kind} (start : Track r j q (cap L H M) n (S.run s (A v)) W)
    (ne : es ≠ []) : Done r j q (cap L H M) (n+es.length-1) := by
  induction walk generalizing n W s with
  | nil => contradiction
  | @cons v z e es mem _ ih =>
    obtain ⟨u,⟨a,hs,hu⟩,rest⟩ := run
    have left := eq _ _ hs
    have right := eq _ _ hu
    simp only [mass,List.map_append,List.sum_append] at left right
    have take := wt e
    rw [List.length_cons,Nat.mul_succ] at small
    have bound : mass w a ≤ M ∧ mass w u + k*es.length ≤ M := by
      unfold mass at *
      omega
    have prev := through h hw a bound.1 hs hu start.orig
    obtain ⟨Z,⟨b⟩⟩ := observe h hw v (show mass w u ≤ M by omega)
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp mem
    have slot : ((G.slots v).map (fun f => S.run u (B f)))[i]? =
        some (S.run u (B e)) := by simp [List.getElem?_eq_getElem hi,he]
    have scaleStep {σ : KSub W Z} (ds : Shallow (span q (cap L H M)) σ) :
        height (start.last.sub σ) ≤ cap L H M+(n+1)*span q (cap L H M) := by
      rw [Nat.succ_mul,← Nat.add_assoc]
      exact Nat.le_trans (sub_height _ _ ds) (Nat.add_le_add_right start.depth _)
    by_cases last : es = []
    · rw [last,List.length_singleton,Nat.add_sub_cancel]
      obtain ⟨σ,ok,d,seed⟩ := b.start slot start.fits prev
      refine ⟨_,_,scaleStep d,?_⟩
      have p := (start.testAt.sub σ ok).beta seed
      rwa [test_start] at p
    · rw [List.length_cons,show n + (es.length+1) = n+1+es.length by omega]
      obtain ⟨σ,ok,d,square⟩ := b.move slot start.fits prev
      refine ih rest bound.2 (W := Z) ?_ last
      refine ⟨b.domain,start.last.sub σ,b.fits,b.source,scaleStep d,?_⟩
      rw [← test_step]
      apply (start.testAt.sub σ ok).cut
      intro i R hi _
      cases i with
      | zero =>
        have e : start.domain.sub σ = R := by simpa using hi
        exact e ▸ square
      | succ i => simp at hi

end TLCA12.Offset.LongPath
