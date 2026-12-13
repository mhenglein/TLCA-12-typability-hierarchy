import TLCA12.DualChoice
import TLCA12.DualRoute

/-! Use a common table of suffixes for the giving and taking words.
A giving word can extend its supplier's chosen word: once the closed
seed has been reached, additional substitutions do nothing. -/
namespace TLCA12.Offset.Dual
open FomegaCollapse Scheme Network Rejoin

variable {V E X : Type} [DecidableEq X] {D : Alphabet X} {G : Diagram V E X}
  {s : V → List X} {a b : X} {v : V} {e f : E} {K : List Kind} {n : Nat}

def words (a b : X) (G : Diagram V E X) (s : V → List X) (es : List E) :=
  es.map (block a b G s) ++ es.map (fun i => s (G.src i))

theorem listed {es : List E} (all : ∀ e, e ∈ es) (i : E) :
    Fork.Known (words a b G s es) (block a b G s i) ∧
    Fork.Known (words a b G s es) (s (G.src i)) :=
  ⟨⟨_,List.mem_append_left _ (List.mem_map_of_mem (all i)),⟨[],rfl⟩⟩,
   ⟨_,List.mem_append_right _ (List.mem_map_of_mem (all i)),⟨[],rfl⟩⟩⟩

theorem balance {es : List E} (all : ∀ i, i ∈ es)
    (S : Table D a b K) (code : List X → Con K .star)
    (start : code [] = seed n K)
    (peel : ∀ (u w : List X), Fork.Known (words a b G s es) (watch a b u ++ w) →
      S.act.run u (code (watch a b u ++ w)) = code w)
    (i : E) (h : Matches a b G s i) :
    S.act.run (G.take i) (code (block a b G s i)) =
      S.act.run (G.give i) (code (s (G.src i))) := by
  obtain ⟨recv,send⟩ := listed (a := a) (b := b) (G := G) (s := s) all i
  unfold block
  rw [peel _ _ recv]
  rcases h with ⟨x,hx⟩ | pre
  · rw [← hx] at send ⊢
    rw [peel _ _ send,List.drop_left]
  · rw [List.drop_eq_nil_of_le pre.length_le]
    obtain ⟨u,⟨w,hw⟩,eq⟩ := List.prefix_filter_iff.mp pre
    have h0 : watch a b u ++ [] = s (G.src i) := (List.append_nil _).trans eq.symm
    have hx := peel u [] (by rw [h0]; exact send)
    rw [h0] at hx
    rw [← hw,S.act.apply_append,hx,start,← S.act.seq_eq,seed,wrap_sub]
    rfl

theorem fork (fin : FiniteGraph V) (ports : FiniteGraph E) (ac : Acyclic G.d)
    (dep : D.dep a b) (supply : ∀ u, Supply a b G s u)
    (he : e ∈ G.slots v) (hf : f ∈ G.slots v)
    (me : Matches a b G s e) (mf : Matches a b G s f)
    (diff : ¬ Comparable (block a b G s e) (block a b G s f)) : Failure D G := by
  obtain ⟨F,p,order⟩ := Fork.split diff
  obtain ⟨es,_,all⟩ := id ports
  let ws := words a b G s es
  obtain ⟨n,limit⟩ := F.ceiling ws
  let K := F.ctx ws
  let A (u : V) := F.code ws n (s u)
  let B (i : E) := F.code ws n (block a b G s i)
  let S : Table D a b K :=
    ⟨dep,F.action ws dep 0,Table.ground _,fun _ h => ite_eq_right h⟩
  have clash (j k : E) (hj : block a b G s j = p ++ F.left)
      (hk : block a b G s k = p ++ F.right) :
      B j = .arr (B k) (Fan.name K) := by
    have size := limit _ (listed all k).1
    rw [hk] at size
    unfold B
    rw [hj,hk,F.force p size]
  have path : Route G v n (Matches a b G s) A B := by
    refine ⟨fun _ => Fork.code_fits _,fun _ => Fork.code_fits _,?_,?_⟩
    · intro u
      rcases supply u with hz|⟨i,hi,ok,eq⟩
      · exact .inl (by unfold A; rw [hz,F.zero]; rfl)
      · exact .inr ⟨i,hi,ok,congrArg (F.code ws n) eq⟩
    · rcases order with ⟨l,r⟩|⟨l,r⟩
      · exact ⟨e,he,me,.inr ⟨f,hf,mf,clash e f l r⟩⟩
      · exact ⟨f,hf,mf,.inr ⟨e,he,me,clash f e l r⟩⟩
  apply path.failure fin ports ac S
  exact balance all S (F.code ws n) (F.zero ws n) (fun u _ h => Fork.peel dep limit u h)

end TLCA12.Offset.Dual
