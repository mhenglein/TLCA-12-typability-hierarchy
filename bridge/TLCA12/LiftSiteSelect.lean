import TLCA12.LiftSiteGraph

namespace TLCA12.Offset.LiftSite
open FomegaCollapse Scheme Network Palette Faces Mismatch

variable {V E X C : Type} {G : Diagram V E X} {D : Alphabet X}
  {p : V → Option Tm} {r : Nat}

namespace Mark

variable {m : Mark G C}
variable [DecidableEq C] [DecidableEq X]

private theorem labelMachineAt (cs : List C) (nodup : cs.Nodup)
    (ts : List (List X × C)) (target : C → Con [] j)
    (cover : ∀ u c, (u,c) ∈ ts → c ∈ cs)
    (incompatible : ∀ {c d}, c ∈ cs → d ∈ cs → c ≠ d →
      ∀ {u v}, (u,c) ∈ ts → (v,d) ∈ ts → ¬ Compatible D v u)
    (fit : ∀ c, c ∈ cs → (target c).Fits r) :
    ∃ F : MachineAt D r j, ∀ u c, (u,c) ∈ ts → F.read u = some (target c) := by
  induction cs generalizing ts with
  | nil =>
    refine ⟨voidMachineAt D r j, ?_⟩
    intro u c h
    have bad : False := by simpa using cover u c h
    exact bad.elim
  | cons c cs ih =>
    have hc : c ∉ cs := (List.nodup_cons.mp nodup).1
    have nd : cs.Nodup := (List.nodup_cons.mp nodup).2
    let ys := (ts.filter (fun z => z.2 = c)).map Prod.fst
    let ns := (ts.filter (fun z => z.2 ≠ c)).map Prod.fst
    have clash : ∀ u ∈ ys, ∀ v ∈ ns, ¬ Compatible D v u := by
      intro u hu v hv e
      obtain ⟨⟨u',c'⟩, hu', rfl⟩ := List.mem_map.mp hu
      obtain ⟨⟨v',d'⟩, hv', rfl⟩ := List.mem_map.mp hv
      have hu'' := (List.mem_filter.mp hu').1
      have huc : c' = c := by
        simpa only [decide_eq_true_eq] using (List.mem_filter.mp hu').2
      have hv'' := (List.mem_filter.mp hv').1
      have hdc : d' ≠ c := by
        simpa only [decide_eq_true_eq] using (List.mem_filter.mp hv').2
      have hcc : c' ∈ c :: cs := cover u' c' hu''
      have hdd : d' ∈ c :: cs := cover v' d' hv''
      have hne : c' ≠ d' := by
        intro eq
        apply hdc
        exact eq ▸ huc
      exact incompatible hcc hdd hne hu'' hv'' e
    obtain ⟨M, yes, no⟩ := cuts ys ns clash
    let tail := ts.filter (fun z => z.2 ≠ c)
    have tailCover : ∀ u d, (u,d) ∈ tail → d ∈ cs := by
      intro u d h
      have hts := (List.mem_filter.mp h).1
      have hne : d ≠ c := by
        simpa only [decide_eq_true_eq] using (List.mem_filter.mp h).2
      exact (List.mem_cons.mp (cover u d hts)).resolve_left hne
    obtain ⟨F, out⟩ := ih (ts := tail) nd
      tailCover
      (fun {d e} hd he hne u v hu hv =>
        incompatible (List.mem_cons_of_mem _ hd) (List.mem_cons_of_mem _ he)
          hne (List.mem_filter.mp hu).1 (List.mem_filter.mp hv).1)
      (fun d hd => fit d (List.mem_cons_of_mem _ hd))
    refine ⟨attachAt M F (target c) (fit c List.mem_cons_self), ?_⟩
    intro u d h
    by_cases eq : d = c
    · subst d
      exact pickedAt M F (target c) (fit c List.mem_cons_self)
        (yes u (List.mem_map.mpr ⟨(u,c),List.mem_filter.mpr ⟨h,by simp⟩,rfl⟩))
    · rw [skippedAt M F (target c) (fit c List.mem_cons_self)
        (no u (List.mem_map.mpr ⟨(u,d),List.mem_filter.mpr ⟨h,by simp [eq]⟩,rfl⟩))]
      exact out u d (List.mem_filter.mpr ⟨h,by simp [eq]⟩)

theorem realize (ports : FiniteGraph E) (colors : FiniteGraph C)
    (ok : m.Matches D) (hr : 1 ≤ r) (h : Faces.Templates m.code p) :
    At D r G p := by
  obtain ⟨W,A,B,f,hf,ha,hb,term,test⟩ := h
  obtain ⟨es,nd,all⟩ := ports
  obtain ⟨cs,cd,call⟩ := colors
  let ts := m.demands es
  have cover : ∀ u c, (u,c) ∈ ts → c ∈ cs := by
    intro u c h
    apply call
  have incompatible : ∀ {c d}, c ∈ cs → d ∈ cs → c ≠ d →
      ∀ {u v}, (u,c) ∈ ts → (v,d) ∈ ts → ¬ Compatible D v u := by
    intro c d hc hd hne u v hu hv e
    exact hne (ok es v d hv u c hu e).symm
  let target (c : C) := projection cs c []
  have fit (c : C) (hc : c ∈ cs) : (target c).Fits r :=
    (chooseFits c cs botFits).mono hr
  obtain ⟨F,out⟩ := labelMachineAt (D := D) cs cd ts target cover incompatible fit
  obtain ⟨K,S,q,hq,read⟩ := F.realize (j := arity cs)
    (Nat.le_trans (low cs) hr)
  have picked (u : List X) (c : C) (huc : (u,c) ∈ ts) :
      q.sub (S.seq u) = projection cs c K := by
    rw [← runAt_seq]
    simpa only [target,projectionRen] using read u (target c) (out u c huc)
  let σ : KSub W K := mergeSub q f
  have hs : KSub.Fits r σ := mergeFits hr hq hf
  have chosen (u : List X) (c : C) (T : Con W .star) (ht : T.Fits 1)
      (huc : (u,c) ∈ ts) :
      (S.run u (T.sub σ)).Conv ((T.sub (f c)).ren (fromEmpty K)) := by
    rw [← S.seq_eq]
    exact atChoice (call c) f (picked u c huc) ht
  have fa (v) := ((ha v).mono hr).sub hs
  have fb (e) := ((hb e).mono hr).sub hs
  refine ⟨K,S,fun v => (A v).sub σ,fun e => (B e).sub σ,fa,fb,?_,?_⟩
  · intro v m hm
    simpa only [List.map_map,Function.comp_def,Mark.simple] using
      ((term v m hm).mono hr).sub σ hs
  · intro e
    have give : (G.give e,m.send e) ∈ ts := by
      change (G.give e,m.send e) ∈ es.flatMap
        (fun e => [(G.give e,m.send e),(G.take e,m.recv e)])
      apply List.mem_flatMap.mpr
      refine ⟨e,all e,?_⟩
      simp
    have take : (G.take e,m.recv e) ∈ ts := by
      change (G.take e,m.recv e) ∈ es.flatMap
        (fun e => [(G.give e,m.send e),(G.take e,m.recv e)])
      apply List.mem_flatMap.mpr
      refine ⟨e,all e,?_⟩
      simp
    have use := Ranked.conv (.var (i := 0)
      (Γ := [S.run (G.give e) ((A (G.src e)).sub σ)]) rfl
      (S.fit _ (fa _)))
      (chosen (G.give e) (m.send e) _ (ha _) give)
      ((((ha (G.src e)).sub (hf (m.send e))).mono hr).ren _)
    have g := ((test e).mono hr).ren (fromEmpty K)
    have use' := changeInput use g
    exact .conv use' (chosen (G.take e) (m.recv e) _ (hb _ ) take).symm
      (S.fit _ (fb e))

end Mark
end TLCA12.Offset.LiftSite
