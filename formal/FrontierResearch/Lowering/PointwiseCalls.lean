import FrontierResearch.Lowering.PointwiseSource
import FrontierResearch.Lowering.PointwiseCarrier

/-! Calling an inferred carrier at a source specialization. Pad the caller's
coordinates inside the call, then remove the padding from its result. -/
namespace FrontierResearch.Lowering.PointwiseCalls

open Problem5 Problem5.Omega ConversionCore FiniteClients TransportFamily
open Finite (SlotExpr)
open TransportBoundaryMap (relabel)
open GenericInterfaceSelectors GenericInterfaceSelectorsSource LocalKinding

private theorem relabel_twice {xs ys zs : List Ty}
    (r : Fin xs.length → Fin ys.length) (s : Fin ys.length → Fin zs.length) (e : SlotExpr xs) :
    relabel s (relabel r e) = relabel (fun i => s (r i)) e := by
  induction e with
  | slot => rfl
  | arr _ _ l u => simp only [relabel, l, u]
  | all _ ih => exact congrArg SlotExpr.all ih

/-- Taking first occurrences gives a list without duplicate constructors. -/
theorem distinct_keys (xs : List Ty) : xs.eraseDups.Nodup := by
  cases xs with
  | nil => exact .nil
  | cons t ts =>
    rw [List.eraseDups_cons, List.nodup_cons]
    exact ⟨by simp [List.mem_eraseDups], distinct_keys _⟩
termination_by xs.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

/-- Removing the padding recovers each actual source conversion class. -/
theorem unpad {v : Fin n → Ty} (hv : ∀ i, HasKind d (v i) Finite.unaryKind)
    (j : Fin (keys hv).length) : column hv (firstOriginal hv j) = j := by
  apply Fin.ext
  change (keys hv).idxOf (ConversionKeys.key (hv (firstOriginal hv j))).val = j.val
  rw [original_value]
  exact List.Nodup.idxOf_getElem (distinct_keys _) j.val j.isLt

def grouped {xs : List Ty} {v : Fin xs.length → Ty}
    (hv : ∀ i, HasKind d (v i) Finite.unaryKind) (e : SlotExpr xs) : Ty :=
  lowScheme (keys hv) (relabel (column hv) e)

/-- The function keeps its fixed declaration. Its application returns a
computed value with exactly the caller's grouping, ready for another call. -/
theorem apply_grouped {xs : List Ty} {v : Fin xs.length → Ty}
    (hv : ∀ i, HasKind d (v i) Finite.unaryKind) (a b : SlotExpr xs)
    (hf : F1.HasType k g f (carrierScheme xs.length a b))
    (hp : F1.HasType k g p (grouped hv a)) :
    F1.HasType k g (.app f p) (grouped hv b) := by
  let pack := firstOriginal hv
  let part := column hv
  let padded := fun i => pack (part i)
  have arg := TransportBoundaryMap.reindex (relabel part a) pack hp
  rw [relabel_twice] at arg
  have result := apply_carrier a b padded hf arg
  have final := TransportBoundaryMap.reindex (relabel padded b) part result
  rw [relabel_twice] at final
  have eq : (fun i => part (padded i)) = part := funext (fun i => unpad hv (part i))
  rw [eq] at final
  exact final

private theorem append_target (h : F1.HasType d g m a) (extra : List Ty) :
    F1.HasType d (g ++ extra) m a := by
  induction h generalizing extra with
  | var look hk =>
    obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp look
    exact .var (by simpa [List.getElem?_append, lt] using look) hk
  | lam hk _ ih => exact .lam hk (ih extra)
  | app _ _ f u => exact .app (f extra) (u extra)
  | gen _ ih => apply F1.HasType.gen; rw [List.map_append]; exact ih _
  | inst _ hk ih => exact .inst (ih extra) hk
  | conv _ c hk ih => exact .conv (ih extra) c hk

/-- Check a closed producer only after its source inputs have been grouped. -/
def checkProducer {xs : List Ty} {v : Fin xs.length → Ty}
    (hv : ∀ i, HasKind d (v i) Finite.unaryKind) (e : SlotExpr xs) (p : Term) :=
  let ys := keys hv
  SchemeIntro.checkAt (List.replicate ys.length .star) [] p ((relabel (column hv) e).first ys 0)

theorem producer {xs : List Ty} {v : Fin xs.length → Ty}
    (hv : ∀ i, HasKind d (v i) Finite.unaryKind) (e : SlotExpr xs)
    (ok : checkProducer hv e p = true) :
    HasType d g p (scheme v e) ∧ F1.HasType [] G p (grouped hv e) := by
  have hs := PointwiseSource.source_producer (g := g) (key_kind_at hv) (relabel (column hv) e) ok
  have ht : F1.HasType [] [] p (grouped hv e) :=
    Producers.generalize_many (keys hv).length (by simpa using SchemeIntro.checkAt_sound ok)
  exact ⟨.conv hs (Conv.all (grouped_body e hv)).sym (scheme_kind hv e), by simpa using append_target ht G⟩

/-- Apply a single source declaration at a caller's parameter. The exact
result is another high scheme on the source side and a grouped F₁ scheme on
the target side. The argument may itself be an application. -/
theorem call {xs : List Ty} {v : Fin xs.length → Ty}
    (hv : ∀ i, HasKind (q :: d) (v i) Finite.unaryKind) (hx : HasKind d x q)
    (a b : SlotExpr xs)
    (fs : HasType d g f (.all q (.arr (scheme v a) (scheme v b))))
    (ft : F1.HasType k G f (carrierScheme xs.length a b))
    (ps : HasType d g p (scheme (fun i => instantiate (v i) x) a))
    (pt : F1.HasType k G p (grouped (fun i => kind_inst (hv i) hx) a)) :
    HasType d g (.app f p) (scheme (fun i => instantiate (v i) x) b) ∧
    F1.HasType k G (.app f p) (grouped (fun i => kind_inst (hv i) hx) b) := by
  have use := HasType.inst fs hx
  change HasType _ _ _ (.arr ((scheme v a).subst (oneSub x)) ((scheme v b).subst (oneSub x))) at use
  rw [scheme_sub, scheme_sub] at use
  exact ⟨.app use ps, apply_grouped _ a b ft pt⟩

/-- Compute g (f p) on each branch, bind each shared function once, and
supply the first projection as the final continuation. -/
def program (f g p₀ p₁ : Term) : Term :=
  let branch := fun p => Term.app (.var 1) (.app (.var 2) p)
  let client := Term.lam (.lam (.lam (.app (.app (.var 0) (branch p₀)) (branch p₁))))
  .app (.app (.app client f) g) Term.kestrel

abbrev sourceDecl {xs : List Ty} (q : Kind) (v : Fin xs.length → Ty) (a b : SlotExpr xs) :=
  Ty.all q (.arr (scheme v a) (scheme v b))

private theorem program_typed {xs : List Ty} {v : Fin xs.length → Ty}
    (hv : ∀ i, HasKind [q] (v i) Finite.unaryKind) (hx : HasKind [] x q) (hy : HasKind [] y q)
    (a b c : SlotExpr xs)
    (fs : HasType [] [] f (sourceDecl q v a b)) (ft : F1.HasType [] [] f (carrierScheme xs.length a b))
    (gs : HasType [] [] g (sourceDecl q v b c)) (gt : F1.HasType [] [] g (carrierScheme xs.length b c))
    (p₀ok : checkProducer (fun i => kind_inst (hv i) hx) a p₀ = true)
    (p₁ok : checkProducer (fun i => kind_inst (hv i) hy) a p₁ = true) :
    HasType [] [] (program f g p₀ p₁) (scheme (fun i => instantiate (v i) x) c) ∧
    F1.HasType [] [] (program f g p₀ p₁) (grouped (fun i => kind_inst (hv i) hx) c) := by
  let sx := scheme (fun i => instantiate (v i) x) c
  let sy := scheme (fun i => instantiate (v i) y) c
  let tx := grouped (fun i => kind_inst (hv i) hx) c
  let ty := grouped (fun i => kind_inst (hv i) hy) c
  let sk := Ty.arr sx (.arr sy sx)
  let tk := Ty.arr tx (.arr ty tx)
  let src := [sk, sourceDecl q v b c, sourceDecl q v a b]
  let dst := [tk, carrierScheme xs.length b c, carrierScheme xs.length a b]
  have fs' : HasType [] src (.var 2) (sourceDecl q v a b) := .var rfl (proper fs)
  have gs' : HasType [] src (.var 1) (sourceDecl q v b c) := .var rfl (proper gs)
  have ft' : F1.HasType [] dst (.var 2) (carrierScheme xs.length a b) := .var rfl (F1.Boundary.typing_is_proper ft)
  have gt' : F1.HasType [] dst (.var 1) (carrierScheme xs.length b c) := .var rfl (F1.Boundary.typing_is_proper gt)
  have p := producer (g := src) (G := dst) _ a p₀ok
  have r := producer (g := src) (G := dst) _ a p₁ok
  have fx := call hv hx a b fs' ft' p.1 p.2
  have fy := call hv hy a b fs' ft' r.1 r.2
  have gx := call hv hx b c gs' gt' fx.1 fx.2
  have gy := call hv hy b c gs' gt' fy.1 fy.2
  have xk := proper gx.1
  have yk := proper gy.1
  have xt := F1.Boundary.typing_is_proper gx.2
  have yt := F1.Boundary.typing_is_proper gy.2
  have ksrc : HasKind [] sk .star := .arr xk (.arr yk xk)
  have kdst : F1.HasKind [] tk .star := .arr xt (.arr yt xt)
  have ks : HasType [] [] Term.kestrel sk := .lam xk (.lam yk (.var rfl xk))
  have kt : F1.HasType [] [] Term.kestrel tk := .lam xt (.lam yt (.var rfl xt))
  have bs := HasType.app (HasType.app (HasType.var (g := src) (i := 0) rfl ksrc) gx.1) gy.1
  have bt := F1.HasType.app (F1.HasType.app (F1.HasType.var (g := dst) (i := 0) rfl kdst) gx.2) gy.2
  exact ⟨.app (.app (.app (.lam (proper fs) (.lam (proper gs) (.lam ksrc bs))) fs) gs) ks,
    .app (.app (.app (.lam (F1.Boundary.typing_is_proper ft)
      (.lam (F1.Boundary.typing_is_proper gt) (.lam kdst bt))) ft) gt) kt⟩

/-- A single check constructs the declaration from the two source types
and the implementation. The number of distinct observations fixes its width. -/
def infer (ha : HasKind d a .star) (hb : HasKind d b .star) (m : Term) : Option Ty := do
  let z ← PointwiseSource.recoverInterface ha hb
  if PointwiseSource.checkBody z.domain z.result m then
    return carrierScheme z.inputs.length z.domain z.result
  else none

/-- A successful inference supplies both judgments for the same raw
function. Its only proof inputs describe the source types and the check. -/
theorem lower (ha : HasKind d a .star) (hb : HasKind d b .star)
    (ok : infer ha hb m = some t) :
    HasType d [] (.lam m) (.arr a b) ∧ F1.HasType kd [] (.lam m) t := by
  obtain ⟨z, hit, yes⟩ := Option.bind_eq_some_iff.mp ok
  split at yes
  next checked =>
    cases yes
    exact ⟨PointwiseSource.source_from_read ha hb hit checked,
      PointwiseCarrier.from_slots z.inputs.length z.domain z.result m kd checked⟩
  next => contradiction

/-- The second checked function consumes the output of the first, with
a separate grouping at each of the two calls. All four success premises
are checks of raw bodies or arguments against source patterns. -/
theorem closed_two_calls {xs : List Ty} {v : Fin xs.length → Ty}
    (hv : ∀ i, HasKind [q] (v i) Finite.unaryKind) (hx : HasKind [] x q) (hy : HasKind [] y q)
    (a b c : SlotExpr xs)
    (hf : PointwiseSource.checkBody a b m = true) (hg : PointwiseSource.checkBody b c n = true)
    (p₀ok : checkProducer (fun i => kind_inst (hv i) hx) a p₀ = true)
    (p₁ok : checkProducer (fun i => kind_inst (hv i) hy) a p₁ = true) :
    HasType [] [] (program (.lam m) (.lam n) p₀ p₁) (scheme (fun i => instantiate (v i) x) c) ∧
    F1.HasType [] [] (program (.lam m) (.lam n) p₀ p₁) (grouped (fun i => kind_inst (hv i) hx) c) :=
  program_typed hv hx hy a b c (.gen (PointwiseSource.source_carrier hv a b m hf))
    (PointwiseCarrier.from_slots xs.length a b m [] hf) (.gen (PointwiseSource.source_carrier hv b c n hg))
    (PointwiseCarrier.from_slots xs.length b c n [] hg) p₀ok p₁ok

namespace Example

open ConversionNormal ConversionKeys

private abbrev U := Rigid.unitTy
private abbrev UU := Ty.arr U U
private abbrev xs : List Ty := [.abs .star (.var 1), .abs .star U]
private def ab : SlotExpr xs := .arr (.slot 0) (.arr (.slot 1) (.slot 0))
private def twiceB : SlotExpr xs := .arr (.slot 0) (.arr (.slot 1) (.arr (.slot 1) (.slot 0)))
private theorem uk : HasKind d U .star := .all (.arr (.var rfl) (.var rfl))
private theorem kinds (i : Fin xs.length) : HasKind [.star] (xs.get i) Finite.unaryKind := by
  obtain ⟨n, h⟩ := i
  match n with
  | 0 => exact .abs (.var rfl)
  | 1 => exact .abs uk
  | n+2 => exact False.elim (by change n+2 < 2 at h; omega)

/-- Under p, the first implementation computes λa.λb.λc.p (p a b) c. -/
def twiceBody : Term :=
  let p := Term.var 3
  let a := Term.var 2
  let b := Term.var 1
  let c := Term.var 0
  .lam (.lam (.lam (.app (.app p (.app (.app p a) b)) c)))

/-- Under q, the second implementation computes λa.λb.q a b b. -/
def repeatBody : Term := .lam (.lam (.app (.app (.app (.var 2) (.var 1)) (.var 0)) (.var 0)))

private def second : Term := .lam (.lam (.var 0))

private def sourceIn := scheme xs.get ab
private def sourceOut := scheme xs.get twiceB
private theorem si : HasKind [.star] sourceIn .star := scheme_kind kinds ab
private theorem so : HasKind [.star] sourceOut .star := scheme_kind kinds twiceB

private def pair : PointwiseSource.Interface [.star] := ⟨xs, kinds, ab, twiceB⟩
private theorem joint_read : PointwiseSource.recoverInterface si so = some pair := by
  unfold PointwiseSource.recoverInterface
  rw [key_of_normal si ((isNormal_iff _).mp rfl) .refl, key_of_normal so ((isNormal_iff _).mp rfl) .refl]
  rfl

private def back : PointwiseSource.Interface [.star] := ⟨xs, kinds, twiceB, ab⟩
private theorem return_read : PointwiseSource.recoverInterface so si = some back := by
  unfold PointwiseSource.recoverInterface
  rw [key_of_normal so ((isNormal_iff _).mp rfl) .refl, key_of_normal si ((isNormal_iff _).mp rfl) .refl]
  rfl

/-- The two raw bodies and their source types determine both target
declarations, including which coordinates are shared across the arrow. -/
theorem inferred_declarations :
    infer si so twiceBody = some (carrierScheme xs.length ab twiceB) ∧
    infer so si repeatBody = some (carrierScheme xs.length twiceB ab) := by
  constructor
  · unfold infer
    rw [joint_read]
    rfl
  · unfold infer
    rw [return_read]
    rfl

private abbrev xk := (uk : HasKind [] U .star)
private abbrev yk : HasKind [] UU .star := .arr xk xk
private theorem xActual (i : Fin xs.length) : HasKind [] (instantiate (xs.get i) U) Finite.unaryKind := kind_inst (kinds i) xk
private theorem yActual (i : Fin xs.length) : HasKind [] (instantiate (xs.get i) UU) Finite.unaryKind := kind_inst (kinds i) yk

private theorem xkey (i : Fin xs.length) : (key (xActual i)).val = .abs .star U := by
  apply key_of_normal _ ((isNormal_iff _).mp rfl)
  obtain ⟨i, h⟩ := i
  match i with
  | 0 | 1 => exact .refl
  | i+2 => exact False.elim (by change i+2 < 2 at h; omega)

private theorem ykey (i : Fin xs.length) :
    (key (yActual i)).val = (if i.val = 0 then Ty.abs .star UU else .abs .star U) := by
  obtain ⟨i, h⟩ := i
  match i with
  | 0 => exact key_of_normal _ ((isNormal_iff _).mp rfl) .refl
  | 1 => exact key_of_normal _ ((isNormal_iff _).mp rfl) .refl
  | i+2 => exact False.elim (by change i+2 < 2 at h; omega)

private theorem xslots : keys xActual = [.abs .star U] := by
  unfold keys
  simp only [xkey]
  rfl

private theorem yslots : keys yActual = [.abs .star UU, .abs .star U] := by
  unfold keys
  simp only [ykey]
  rfl

/-- Different producer shapes are accepted after specialization. The first
call merges both columns. The second keeps two and rejects the second projection. -/
theorem producer_checks :
    (keys xActual).length = 1 ∧ (keys yActual).length = 2 ∧
    checkProducer xActual ab second = true ∧
    checkProducer yActual ab Term.kestrel = true ∧ checkProducer yActual ab second = false := by
  refine ⟨by rw [xslots]; rfl, by rw [yslots]; rfl, ?_, ?_, ?_⟩
  · change SchemeIntro.checkAt (List.replicate (keys xActual).length _) [] second
      (.arr (.var (0 + (keys xActual).idxOf (key (xActual 0)).val))
        (.arr (.var (0 + (keys xActual).idxOf (key (xActual 1)).val)) (.var (0 + (keys xActual).idxOf (key (xActual 0)).val)))) = true
    rw [xslots, xkey, xkey]
    rfl
  · change SchemeIntro.checkAt (List.replicate (keys yActual).length _) [] Term.kestrel
      (.arr (.var (0 + (keys yActual).idxOf (key (yActual 0)).val))
        (.arr (.var (0 + (keys yActual).idxOf (key (yActual 1)).val)) (.var (0 + (keys yActual).idxOf (key (yActual 0)).val)))) = true
    rw [yslots, ykey, ykey]
    rfl
  · change SchemeIntro.checkAt (List.replicate (keys yActual).length _) [] second
      (.arr (.var (0 + (keys yActual).idxOf (key (yActual 0)).val))
        (.arr (.var (0 + (keys yActual).idxOf (key (yActual 1)).val)) (.var (0 + (keys yActual).idxOf (key (yActual 0)).val)))) = false
    rw [yslots, ykey, ykey]
    rfl

/-- The declarations for both supplied functions come from their raw bodies
and their source types. Both computed branches type in the two calculi. -/
theorem closed_from_source :
    let m := program (.lam twiceBody) (.lam repeatBody) second Term.kestrel
    HasType [] [] m (scheme (fun i => instantiate (xs.get i) U) ab) ∧
      F1.HasType [] [] m (grouped xActual ab) := by
  obtain ⟨_, _, px, py, _⟩ := producer_checks
  have f := lower (kd := []) si so inferred_declarations.1
  have g := lower (kd := []) so si inferred_declarations.2
  exact program_typed kinds xk yk ab twiceB ab (.gen f.1) f.2 (.gen g.1) g.2 px py

private def onlyA : SlotExpr xs := .arr (.slot 0) (.slot 0)
private def extraB : SlotExpr xs := .arr (.slot 1) onlyA

/-- The result introduces an observation absent from the domain. Reading the
two sides reserves both slots and checks the actual implementation λp.λb.p. -/
theorem result_only_slot :
    infer (scheme_kind kinds onlyA) (scheme_kind kinds extraB) (.lam (.var 1)) =
      some (carrierScheme xs.length onlyA extraB) := by
  have hit : PointwiseSource.recoverInterface (scheme_kind kinds onlyA) (scheme_kind kinds extraB) =
      some (⟨xs, kinds, onlyA, extraB⟩ : PointwiseSource.Interface [.star]) := by
    unfold PointwiseSource.recoverInterface
    rw [key_of_normal (scheme_kind kinds onlyA) ((isNormal_iff _).mp rfl) .refl,
        key_of_normal (scheme_kind kinds extraB) ((isNormal_iff _).mp rfl) .refl]
    rfl
  unfold infer
  rw [hit]
  rfl

end Example

end FrontierResearch.Lowering.PointwiseCalls
