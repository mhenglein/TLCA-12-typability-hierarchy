import FrontierResearch.Lowering.ProbeRealization

/-! A selector under the leading quantifiers joins two requests.
Reopening a declaration uses the variable just bound by generalization,
so the result does not lose dependencies on its leading prefix. -/
namespace FrontierResearch.Lowering.ProbeJoin
open Problem5 Problem5.Omega ConversionCore FiniteClients
open ProbeRequests ProbeRealization BinderMaps SubjectPreservation

private theorem kind (h : Request r e t) : F1.HasKind e t .star :=
  F1.Boundary.typing_is_proper (of_request h)

private theorem move (h : Request r e t) (s : Nat → Nat)
    (ok : ∀ {i k}, e[i]? = some k → d[s i]? = some k) : Request r d (t.rename s) := by
  induction h generalizing d s with
  | arrow fr ha hb hc hd =>
    simp only [row,Ty.rename,quantify_rename]
    exact .arrow fr (F1.Boundary.kind_rename ha (lift_lookup r (lift_lookup r ok)))
      (F1.Boundary.kind_rename hb (lift_lookup r (lift_lookup r ok)))
      (F1.Boundary.kind_rename hc (lift_lookup r ok)) (F1.Boundary.kind_rename hd ok)
  | @all k e t fk h ih =>
    exact .all (ih (upRen s) (lift_lookup [k] ok))
  | conv _ cv ih =>
    have pair := F1.conv_wellKinded cv
    exact .conv (ih s ok) (ConversionReflection.reflect_conv
      (F1.Boundary.kind_rename pair.1 ok) (F1.Boundary.kind_rename pair.2 ok)
      (ConversionNormal.convRename (F1.Embedding.conv_embed cv) s))

/-- Under the new binder, reopen ∀k.p at that very variable. Its
older free variables moved one step when we entered the binder. -/
private theorem reopen [F1.FirstKind k] (kp : F1.HasKind (k :: e) p .star) :
    F1.HasType (k :: e) [(.all k p : Ty).rename Nat.succ] (.var 0) p := by
  have shifted := F1.Boundary.kind_rename (F1.HasKind.all kp)
    (e := k :: e) (r := Nat.succ) (fun pos => pos)
  have x := F1.HasType.var (g := [(.all k p : Ty).rename Nat.succ]) (i := 0) rfl shifted
  have use := F1.HasType.inst x (a := .var 0) (.var rfl)
  change F1.HasType _ _ _ ((p.rename (upRen Nat.succ)).subst (oneSub (.var 0))) at use
  have eq : (fun i => oneSub (.var 0) (upRen Nat.succ i)) = Ty.var := by
    funext i
    cases i <;> rfl
  rwa [tySR,eq,tyIdentity] at use

private theorem generalize [F1.FirstKind k] (kp : F1.HasKind (k :: e) p .star)
    (use : F1.HasType (k :: e) [p] (.var 0) t) :
    F1.HasType e [.all k p] (.var 0) (.all k t) := by
  apply F1.HasType.gen
  have wf : WellFormed (k :: e) [p] := by simpa [WellFormed] using kp
  apply typing_subst use wf (s := fun _ => .var 0)
  intro i a slot
  cases i with
  | zero => cases slot; exact reopen kp
  | succ i => simp at slot

private def Together (r e : List Kind) (t u : Ty) :=
  ∃ p, Request r e p ∧ F1.HasType e [p] (.var 0) t ∧ F1.HasType e [p] (.var 0) u

private theorem Together.swap (h : Together r e t u) : Together r e u t := by
  obtain ⟨p,req,a,b⟩ := h
  exact ⟨p,req,b,a⟩

private theorem Together.convert (h : Together r e t u) (cv : F1.Conv e .star t v) :
    Together r e v u := by
  obtain ⟨p,req,a,b⟩ := h
  exact ⟨p,req,.conv a cv (F1.conv_wellKinded cv).2,b⟩

private theorem Together.close [F1.FirstKind k] (h : Together r (k :: e) t (u.rename Nat.succ))
    (ku : F1.HasKind e u .star) : Together r e (.all k t) u := by
  obtain ⟨p,req,a,b⟩ := h
  have kp := kind req
  exact ⟨.all k p,.all req,generalize kp a,
    VacuousPrefix.remove [k] ⟨inferInstance,trivial⟩ ku (generalize kp b)⟩

private theorem join_one (req : Request r e t) (fr : F1.FirstContext r)
    (ha : F1.HasKind (r ++ (r ++ e)) a .star) (hb : F1.HasKind (r ++ (r ++ e)) b .star)
    (hc : F1.HasKind (r ++ e) c .star) (hd : F1.HasKind e d .star) :
    Together r e t (row r a b c d) := by
  induction req generalizing a b c d with
  | arrow _ x y z w => exact join_rows fr x y z w ha hb hc hd
  | @all k e t fk ht ih =>
    have ok : ∀ {i j}, e[i]? = some j → (k :: e)[Nat.succ i]? = some j := fun pos => pos
    have next := ih (F1.Boundary.kind_rename ha (lift_lookup r (lift_lookup r ok)))
      (F1.Boundary.kind_rename hb (lift_lookup r (lift_lookup r ok)))
      (F1.Boundary.kind_rename hc (lift_lookup r ok)) (F1.Boundary.kind_rename hd ok)
    have hit : Together r (k :: e) t ((row r a b c d).rename Nat.succ) := by
      simpa only [row,Ty.rename,quantify_rename] using next
    exact hit.close (kind (.arrow fr ha hb hc hd))
  | conv _ cv ih => exact (ih ha hb hc hd).convert cv

/-- Both outer prefixes can vary, including their order, length and kinds. -/
theorem join (a : Request r e t) (b : Request r e u) :
    ∃ p, Request r e p ∧ F1.HasType e [p] (.var 0) t ∧ F1.HasType e [p] (.var 0) u := by
  change Together r e t u
  induction a generalizing u with
  | arrow fr ha hb hc hd => exact (join_one b fr ha hb hc hd).swap
  | all _ ih => exact (ih (move b Nat.succ (fun pos => pos))).close (kind b)
  | conv _ cv ih => exact (ih b).convert cv

end FrontierResearch.Lowering.ProbeJoin
