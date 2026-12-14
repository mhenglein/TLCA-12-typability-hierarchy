import TLCA12.PatternTable

/-! At two adjacent times one can use the later positive cut or the
earlier negative cut. In all other cases the same arrow can be read. -/
namespace TLCA12.Offset.Pattern
variable {V X Y : Type}
namespace Graph
variable {G : Graph V} {x y z a b c d : V} {i j k : Int}
variable {M : Nat} {t u w : Int}
variable {A B : Shape (G.Token M)}
variable {p q : G.Token M}

theorem Cut.sameSign (s : G.Safe) (h : G.Cut M x t p) (g : G.Cut M x u q) :
    p.sign = q.sign := by
  obtain ⟨_,a,hp⟩ := p.info
  obtain ⟨_,b,hq⟩ := q.info
  have r := Down.move h a
  have d := Down.move g b
  exact Bool.eq_iff_iff.mpr
    (hp.trans ((Iff.intro (s.sameSign r d) (s.sameSign d r)).trans hq.symm))

theorem Cut.later (h : G.Cut M x t p) (e : p.sign = true) :
    ∃ q : G.Token M, G.Cut M x (t+1) q := by
  obtain ⟨i,a,b⟩ := p.stop
  simp only [Token.sign,decide_eq_true_eq] at e
  refine ⟨⟨p.v,p.time+1,_,a,by omega⟩,?_⟩
  change G.Link x ((p.time+1)-(t+1)) p.v
  rw [show (p.time+1)-(t+1) = p.time-t by omega]
  exact h

theorem Cut.earlier (h : G.Cut M x (t+1) p) (e : p.sign = false) :
    ∃ q : G.Token M, G.Cut M x t q := by
  obtain ⟨i,a,b⟩ := p.stop
  simp only [Token.sign,decide_eq_false_iff_not] at e
  refine ⟨⟨p.v,p.time-1,_,a,by omega⟩,?_⟩
  change G.Link x (p.time-1-t) p.v
  rw [show p.time-1-t = p.time-(t+1) by omega]
  exact h

theorem ForkAt.shift (f : G.ForkAt x (t+1) a b u) :
    G.ForkAt x t a b (u-1) := by
  obtain ⟨y,h,c⟩ := f
  exact ⟨y,by rwa [show u-1-t = u-(t+1) by omega],c⟩

theorem ForkAt.raise (f : G.ForkAt x t a b u) :
    G.ForkAt x (t+1) a b (u+1) := by
  obtain ⟨y,h,c⟩ := f
  exact ⟨y,by rwa [show u+1-(t+1) = u-t by omega],c⟩

end Graph
end TLCA12.Offset.Pattern
