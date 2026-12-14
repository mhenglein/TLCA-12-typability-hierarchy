import TLCA12.PatternTest

/-! Pair a nonempty list into one arrow pattern at each end.
The first pair occurs once more at the end of the two spines. -/
namespace TLCA12.Offset.Pattern
open FomegaCollapse Scheme SpanTest
variable {V X : Type} {K W : List Kind} {i : Kind} {xs : List V}
namespace Pairs
variable {ps : Pairs X} {r : Nat} {a b : Form X}

def spine (f : Form X × Form X → Form X) (a : Form X) (ps : Pairs X) :=
  ps.foldr (fun p t => Form.arr (f p) t) a

def Holds (f : X → Ty K) (s t : KSub K K) (a b : Form X) :=
  ((a.read f).sub s).Conv ((b.read f).sub t)

theorem arrow {c d : Form X} {f : X → Ty K} {s t : KSub K K} :
    Holds f s t (.arr a b) (.arr c d) ↔ Holds f s t a c ∧ Holds f s t b d := by
  constructor
  · intro h
    have e : Con.arr (Spine.nf ((a.read f).sub s)) (Spine.nf ((b.read f).sub s)) =
        Con.arr (Spine.nf ((c.read f).sub t)) (Spine.nf ((d.read f).sub t)) := by
      rw [← Spine.nf_arr,← Spine.nf_arr]
      exact Spine.nf_eq h
    obtain ⟨i,j⟩ := Con.arr.inj e
    constructor
    · unfold Holds
      exact (Spine.conv_nf _).trans (i ▸ (Spine.conv_nf _).symm)
    · unfold Holds
      exact (Spine.conv_nf _).trans (j ▸ (Spine.conv_nf _).symm)
  · exact fun h => .arr h.1 h.2

theorem all {f : X → Ty K} {s t : KSub K K} :
    Holds f s t (spine Prod.fst a ps) (spine Prod.snd b ps) ↔
      Holds f s t a b ∧ ∀ l m, (l,m) ∈ ps → Holds f s t l m := by
  induction ps with
  | nil => simp [spine]
  | cons p ps ih =>
    change Holds _ _ _ (.arr p.1 (spine Prod.fst a ps)) (.arr p.2 (spine Prod.snd b ps)) ↔ _
    rw [arrow,ih]
    constructor
    · rintro ⟨q,h,u⟩
      refine ⟨h,?_⟩
      intro l m e
      rcases List.mem_cons.mp e with rfl|v
      · exact q
      · exact u _ _ v
    · exact fun h => ⟨h.2 _ _ List.mem_cons_self,h.1,fun _ _ e => h.2 _ _ (List.mem_cons_of_mem _ e)⟩

theorem collect (e : (a,b) ∈ ps) :
    Test (spine Prod.fst a ps) (spine Prod.snd b ps) r ↔ ps.Solvable r := by
  rw [test]
  constructor
  · rintro ⟨K,f,s,t,d,u,fs,ft,c,h⟩
    exact ⟨K,f,s,t,d,u,fs,ft,c,(all.mp (h _ _ List.mem_cons_self)).2⟩
  · rintro ⟨K,f,s,t,d,u,fs,ft,c,h⟩
    refine ⟨K,f,s,t,d,u,fs,ft,c,?_⟩
    intro l m a
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp a)
    exact all.mpr ⟨h _ _ e,h⟩

end Pairs
end TLCA12.Offset.Pattern
