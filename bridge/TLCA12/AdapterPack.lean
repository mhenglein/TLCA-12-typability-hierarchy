import TLCA12.AdapterTable
import TLCA12.FoldExpose
import TLCA12.WalkNormalTuple

/-! One input tuple, one output tuple and a return term projecting
each supplier into every requested position. -/
namespace TLCA12.Offset.Adapter
open FomegaCollapse Fold Scheme

variable {K : List Kind} {r n k : Nat}
  {A B : Con K .star} {Γ : OCtx K}

def body (k : Nat) (ts : Fin n → Tm) :=
  bind 1 (List.ofFn (fun i : Fin k => project i.val (.var 0))) (tuple (List.ofFn ts))

def route (f : Fin k → Fin n) :=
  tuple (List.ofFn (fun i => project (f i).val (.var 0)))

theorem openBody {ts : Fin n → Tm} (h : Ranked r [B] (body k ts) A) :
    ∃ (U : Fin k → Con K .star) (T : Fin n → Con K .star),
      (∀ i, Ranked r [B] (project i.val (.var 0)) (U i)) ∧
      (∀ j, Ranked r (List.ofFn U) (ts j) (T j)) ∧ Ranked r (List.ofFn T) (pack n) A := by
  obtain ⟨_,inputs,all⟩ := (bind_iff rfl).mp h
  obtain ⟨U,rfl,read⟩ := unpack inputs
  obtain ⟨_,outputs,prod⟩ := tuple_split all
  obtain ⟨T,rfl,parts⟩ := unpack outputs
  exact ⟨U,T,read,parts,by simpa only [List.length_ofFn] using prod⟩

theorem openRoute {f : Fin k → Fin n} (h : Ranked r [A] (route f) B) :
    ∃ U : Fin k → Con K .star,
      (∀ i, Ranked r [A] (project (f i).val (.var 0)) (U i)) ∧
      Ranked r (List.ofFn U) (pack k) B := by
  obtain ⟨_,inputs,prod⟩ := tuple_split h
  obtain ⟨U,rfl,read⟩ := unpack inputs
  exact ⟨U,read,by simpa only [List.length_ofFn] using prod⟩

theorem packed {T : Fin n → Con K .star} (ok : ∀ j, (T j).Fits r) :
    ∀ P ∈ List.ofFn T, P.Fits r := by
  intro P h
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp h
  exact ok j

theorem read {T : Fin n → Con K .star} (ok : ∀ j, (T j).Fits r) (i : Fin n) :
    Ranked r [packTy (List.ofFn T)] (project i.val (.var 0)) (T i) :=
  project_typed (packed ok) (Fold.get T i) (.var rfl (pack_fits (packed ok)))

theorem build {ts : Fin n → Tm} {U : Fin k → Con K .star} {T : Fin n → Con K .star}
    (ok : ∀ i, (U i).Fits r) (h : ∀ j, Ranked r (List.ofFn U) (ts j) (T j)) :
    Ranked r [packTy (List.ofFn U)] (body k ts) (packTy (List.ofFn T)) :=
  (bind_iff rfl).mpr ⟨List.ofFn U,fields (read ok),tuple_intro (fields h)⟩

private theorem sub_pack (ps : OCtx K) (s : KSub K K) :
    (packTy ps).sub s = packTy (ps.map (Con.sub s)) := by
  induction ps with
  | nil => rfl
  | cons P ps ih => simp only [packTy,pairTy,Con.sub,List.map_cons,Con.sub_wk,ih,KSub.lift]

variable {X : Type} {D : Alphabet X} {S : Action D r K} {u v : List X}

theorem run_pack (S : Action D r K) (u : List X) (T : Fin n → Con K .star) :
    S.run u (packTy (List.ofFn T)) = packTy (List.ofFn (fun j => S.run u (T j))) := by
  rw [← S.seq_eq,sub_pack,List.map_ofFn]
  simp only [Function.comp_def,Action.seq_eq]

theorem send {U : Fin k → Con K .star} {T : Fin n → Con K .star}
    (f : Fin k → Fin n) (ok : ∀ j, (T j).Fits r)
    (h : ∀ i, Ranked r [S.run u (T (f i))] (.var 0) (S.run v (U i))) :
    Ranked r [S.run u (packTy (List.ofFn T))] (route f) (S.run v (packTy (List.ofFn U))) := by
  rw [run_pack,run_pack]
  exact tuple_intro (fields (fun i => Mismatch.useAt (h i)
    (read (T := fun j => S.run u (T j)) (fun j => S.fit u (ok j)) (f i))))

theorem extract {ts : Fin n → Tm} {f : Fin k → Fin n}
    (h : Ranked r [B] (body k ts) A) (e : Ranked r [S.run u A] (route f) (S.run v B)) :
    ∃ (U : Fin k → Con K .star) (T : Fin n → Con K .star),
      (∀ i, (U i).Fits r) ∧ (∀ j, Ranked r (List.ofFn U) (ts j) (T j)) ∧
      ∀ i, Ranked r [S.run u (T (f i))] (.var 0) (S.run v (U i)) := by
  obtain ⟨U,T,inputs,parts,out⟩ := openBody h
  obtain ⟨C,reads,ret⟩ := openRoute e
  refine ⟨U,T,fun i => (inputs i).fits,parts,fun i => ?_⟩
  have q := expose S u [] T (f i) out (.var rfl (S.fit u out.fits)) (reads i)
  have p := expose S [] v C i ret (.var rfl ret.fits) (inputs i)
  exact Mismatch.useAt p q

end TLCA12.Offset.Adapter
