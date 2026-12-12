import FrontierResearch.Lowering.ProbeLiveSupport
import FrontierResearch.Lowering.ProbeWide

/-! Exact sharing criterion when one endpoint of one request depends
on a variable that the other ignores. This works for arbitrary sets
of closed first-order requests. -/
namespace FrontierResearch.Lowering.ProbeLiveFamily

open Problem5 Problem5.Omega OmegaConstructorSound ProbeLiveSupport ArrowPrefixes
open CallDichotomy OpenObservations ProbeSelfInput BinderMaps

inductive Side where
  | input | output

def pick : Side → Ty → Ty → Ty
  | .input, a, _ => a
  | .output, _, b => b

def other : Side → Side
  | .input => .output
  | .output => .input

/-- At this request, the chosen side ignores some variables which
matter on the opposite side of the first arrow. -/
def Unequal (side : Side) (t : Ty) :=
  ∃ qs a b mark, Conv t (quantify qs (.arr a b)) ∧
    Ignores mark (pick side a b) ∧ ¬ Ignores mark (pick (other side) a b)

def AtSide (side : Side) (c a b : Ty) := Conv (pick side a b) c

abbrev Fixed (side : Side) (c t : Ty) := Form (AtSide side c) t

private theorem pickConv (side : Side) (l : Conv a u) (r : Conv b v) :
    Conv (pick side a b) (pick side u v) := by cases side <;> assumption

private theorem pickKind (side : Side) (l : F1.HasKind d a .star)
    (r : F1.HasKind d b .star) : F1.HasKind d (pick side a b) .star := by
  cases side <;> assumption

private theorem stable (side : Side) (hc : F1.HasKind [] c .star) :
    Stable (AtSide side c) := by
  constructor
  · intro a b cv s
    have go := Rigid.raw_sub cv s
    rw [Shared.closed_sub hc] at go
    cases side <;> exact go
  · intro a b u v old l r
    exact (pickConv side l r).sym.trans old

private theorem lock (hk : F1.FirstKind k) (ha : HasKind [k] a .star)
    (hb : HasKind [k] b .star) (ks : SubKinds [k] d s)
    (l : Conv (a.subst s) x) (r : Conv (b.subst s) y)
    (quiet : Ignores mark (pick side x y))
    (loud : ¬ Ignores mark (pick (other side) x y)) :
    Ignores (fun _ => True) (pick side a b) ∧
      Conv (pick side a b) (pick side x y) := by
  have hold : Ignores (fun _ => True) (pick side a b) := by
    cases side with
    | input =>
      exact constant_of_mismatch hk hb ha ks
        (fun z => loud (z.conv r)) (quiet.conv l.sym)
    | output =>
      exact constant_of_mismatch hk ha hb ks
        (fun z => loud (z.conv l)) (quiet.conv r.sym)
  refine ⟨hold,(fixed hold s).trans ?_⟩
  cases side <;> assumption

private theorem close (ht : F1.HasKind d t .star) (inv : Ignores (fun _ => True) t) :
    ∃ c, F1.HasKind [] c .star ∧ Conv t c := by
  let r := fun (i : Nat) => LookupHeads.firstConstant (d[i]?.getD .star) Rigid.unitTy
  refine ⟨_,F1.Boundary.kind_subst (s := r) ht ?_,fixed inv r⟩
  intro i k slot fk
  simp only [r,slot,Option.getD_some]
  exact LookupHeads.firstConstant_kind (.all (.arr (.var rfl) (.var rfl))) fk

/-- The declaration itself has a fixed closed endpoint. All further
lookups preserve it, with no restriction on the other uses. -/
theorem force (hk : F1.FirstKind k) (kp : HasKind [] p .star) (hp : Has [k] p)
    (kt : F1.HasKind [] t .star) (uneq : Unequal side t)
    (use : HasType [] [p] (.var 0) t) :
    ∃ c, F1.HasKind [] c .star ∧ Fixed side c p ∧
      ∀ {e g i u}, g[i]? = some p → HasType e g (.var i) u → Fixed side c u := by
  obtain ⟨a,b,body,eq⟩ := ProbeWidth.expose kp hp
  obtain ⟨qs,x,y,mark,cv,quiet,loud⟩ := uneq
  obtain ⟨ds,xs,u,v,_,args,ku,kv,one,two,res⟩ := ArrowRequests.extract kp eq use kt
  obtain ⟨rfl,cx,cy⟩ := parts (res.trans cv)
  have sub : SubKinds [k] ds (FiniteClients.prefixSub xs) := by
    intro i j pos
    cases i with
    | zero =>
      cases pos
      exact SimultaneousInputs.valid args (i := 0) rfl
    | succ i => simp at pos
  have same : Ignores (fun _ => True) (pick side a b) ∧
      Conv (pick side a b) (pick side u v) := by
    cases body with
    | all inner =>
      cases inner with
      | arr ka kb =>
        exact lock hk ka kb sub one two (quiet.conv (pickConv side cx cy).sym)
          (fun z => loud (z.conv (pickConv (other side) cx cy)))
  obtain ⟨c,kc,ec⟩ := close (pickKind side ku kv) (same.1.conv same.2)
  have shape : Fixed side c p := .all (.arrow (same.2.trans ec) .refl) eq.sym
  exact ⟨c,kc,shape,fun slot look => shape.lookup (stable side kc) slot look⟩

private def row (side : Side) (c x : Ty) : Ty :=
  .arr (pick side c x) (pick side x c)

private theorem row_kind (side : Side) (hc : F1.HasKind d c .star)
    (hx : F1.HasKind d x .star) : F1.HasKind d (row side c x) .star :=
  .arr (pickKind side hc hx) (pickKind side hx hc)

private theorem read_row (hk : F1.FirstKind k) (hc : F1.HasKind [] c .star)
    (ha : F1.HasKind d a .star) (hb : F1.HasKind d b .star) (cv : AtSide side c a b) :
    F1.HasType d [.all k (row side c (applyBottom k (.var 0)))] (.var 0) (.arr a b) := by
  letI := hk
  have kt := pickKind (other side) ha hb
  have kh := liveConstant_kind hk kt
  have x : F1.HasKind (k :: d) (applyBottom k (.var 0)) .star :=
    applyBottom_kind hk (.var rfl)
  have kp := F1.HasKind.all (row_kind side (Shared.closed_kind hc) x)
  have h := F1.HasType.inst (F1.HasType.var (i := 0) (g := [_]) rfl kp) kh
  apply F1.HasType.conv h _ (.arr ha hb)
  apply ConversionReflection.reflect_conv (F1.Boundary.typing_is_proper h) (.arr ha hb)
  let sub := FiniteClients.oneSub (liveConstant k (pick (other side) a b))
  have fixedC : Conv (c.subst sub) (pick side a b) := by
    rw [Shared.closed_sub hc]
    exact Conv.sym cv
  have free := slot_conversion (σ := sub) (i := 0) (a := pick (other side) a b) hk rfl
  cases side with
  | input => exact .arr fixedC free
  | output => exact .arr free fixedC

private theorem wrap (qp : F1.HasKind [] p .star) (fs : F1.FirstContext s)
    (h : F1.HasType (s ++ d) [p] (.var 0) t) :
    F1.HasType d [p] (.var 0) (quantify s t) := by
  induction s generalizing t with
  | nil => exact h
  | cons k s ih =>
    letI : F1.FirstKind k := fs.1
    have eq : p.rename Nat.succ = p := by
      rw [← ConversionNormal.substVarRename,Shared.closed_sub qp]
    apply ih fs.2 (t := .all k t)
    apply F1.HasType.gen
    simpa only [List.map_cons,List.map_nil,List.cons_append,eq] using h

/-- The converse works at every first-order kind, even proper kind.
It serves endpoints under an arbitrary additional caller context. -/
theorem supply (side : Side) (hk : F1.FirstKind k) (hc : F1.HasKind [] c .star) :
    ∃ q, F1.HasKind [] q .star ∧ Has [k] q ∧
      ∀ {e t}, F1.HasKind e t .star → Fixed side c t → F1.HasType e [q] (.var 0) t := by
  letI := hk
  have x : F1.HasKind [k] (applyBottom k (.var 0)) .star :=
    applyBottom_kind hk (.var rfl)
  have kp := F1.HasKind.all (row_kind side (Shared.closed_kind hc) x)
  refine ⟨_,kp,⟨_,_,.refl⟩,?_⟩
  intro e t kt fit
  obtain ⟨s,a,b,cv,h⟩ := unpack fit
  obtain ⟨fs,u,v,ku,kv,cu,cv'⟩ := ProbeReflection.expose kt cv
  have ok := (stable side hc).conv h cu cv'
  have eq := cv.trans (quantify_conv s (.arr cu cv'))
  exact .conv (wrap kp fs (read_row hk hc ku kv ok))
    (ConversionReflection.reflect_conv (quant_kind fs (.arr ku kv)) kt eq.sym) kt

/-- A single asymmetric request allows all first-order endpoints of
the original declaration to be replayed under one new declaration. -/
theorem lower (hk : F1.FirstKind k) (kp : HasKind [] p .star) (hp : Has [k] p)
    (kt : F1.HasKind [] t .star) (uneq : Unequal side t)
    (use : HasType [] [p] (.var 0) t) :
    ∃ q, F1.HasKind [] q .star ∧ Has [k] q ∧
      ∀ {e u}, F1.HasKind e u .star → HasType e [p] (.var 0) u →
        F1.HasType e [q] (.var 0) u := by
  obtain ⟨c,hc,_,all⟩ := force hk kp hp kt uneq use
  obtain ⟨q,hq,shape,read⟩ := supply side hk hc
  exact ⟨q,hq,shape,fun ku lookup => read ku (all rfl lookup)⟩

/-- An arbitrary family containing one asymmetric request shares
precisely when all its requests fix the indicated side at the same type. -/
theorem exact_iff {family : Ty → Prop} (hk : F1.FirstKind k)
    (first : ∀ t, family t → F1.HasKind [] t .star) (mem : family t)
    (uneq : Unequal side t) :
    (∃ p, HasKind [] p .star ∧ Has [k] p ∧
      ∀ u, family u → HasType [] [p] (.var 0) u) ↔
    (∃ c, F1.HasKind [] c .star ∧ ∀ u, family u → Fixed side c u) := by
  constructor
  · rintro ⟨p,kp,shape,uses⟩
    obtain ⟨c,kc,_,all⟩ := force hk kp shape (first t mem) uneq (uses t mem)
    exact ⟨c,kc,fun u m => all rfl (uses u m)⟩
  · rintro ⟨c,kc,all⟩
    obtain ⟨p,kp,hp,read⟩ := supply side hk kc
    exact ⟨p,F1.Embedding.hasKind_embed kp,hp,fun u m =>
      F1.Embedding.hasType_embed (read (first u m) (all u m))⟩

end FrontierResearch.Lowering.ProbeLiveFamily
