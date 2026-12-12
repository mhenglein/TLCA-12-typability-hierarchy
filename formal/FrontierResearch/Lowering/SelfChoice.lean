import FrontierResearch.Lowering.SelfSpec

/-!
Two indices suffice for #197 even with an arbitrary chain of calls to
the parameter. Start at T,T where T = B → A, then replace (s,t) by
(G s,s). At G = identity both indices still equal T. Thus the second
projection exhibits an instance W → W of the operator itself.
-/
namespace FrontierResearch.Lowering.SelfChoice
open Problem5 Problem5.Omega Subject SingleRedex FixedOperator
open CriticalDemands (context)
open FreeHeadLowering (bottom)
open NormalHead (Develop)
open BatchSpec (Active Returns Ready Once Limits unary fixed flexible mixed Serves)
open Batch (Offers)
open UniformArrowOperand (calls)
open NestSpec (Pair Iterates iterate endomorphism)
open NestPath (Ends)
open NestDepth (Neutral Uniform)
open SubjectPreservation (typing_weaken_head)

private theorem kb : F1.HasKind d bottom .star := .all (.var rfl)

open MixChoice (binary)
private abbrev A := Ty.var 1
private abbrev B := Ty.var 0
private abbrev T := Ty.arr B A
private abbrev W := Ty.all .star (.all .star T)
private abbrev pair (f t u : Ty) := Ty.app (.app f t) u
private abbrev F := Ty.var 3
private abbrev G := Ty.var 2
private abbrev advance (t : Ty) := Ty.app G t
private abbrev P := Ty.all .star (.all .star
  (.arr (pair F A B) (pair F (advance A) A)))
abbrev op (r : Ty) := Ty.all binary (.all unary (.arr P r))

private abbrev gs := [Kind.star,Kind.star,unary,binary]
private theorem ka : F1.HasKind (.star :: .star :: d) A .star := .var rfl
private theorem kB : F1.HasKind (.star :: .star :: d) B .star := .var rfl
private theorem kt : F1.HasKind (.star :: .star :: d) T .star := .arr kB ka
private theorem kw : F1.HasKind d W .star := .all (.all kt)
private theorem kF : F1.HasKind gs F binary := .var rfl
private theorem kG : F1.HasKind gs G unary := .var rfl
private theorem kP : F1.HasKind [unary,binary] P .star :=
  .all (.all (.arr (.app (.app kF ka) kB) (.app (.app kF (.app kG ka)) ka)))

private abbrev J := Ty.abs .star (.var 0)
private abbrev right := Ty.abs .star (.abs .star (.var 0))
private abbrev left := Ty.abs .star (.abs .star (.var 1))
private abbrev K (q : Ty) := Ty.abs .star (.abs .star q)
private abbrev arrow := Ty.arr bottom bottom
private theorem kj : F1.HasKind d J unary := .abs (.var rfl)

private theorem vr (a : F1.HasKind d s .star) (b : F1.HasKind d t .star) :
    F1.Conv d .star (pair right s t) t := by
  have step : F1.Conv d unary (.app right s) J :=
    .beta (.abs (.var rfl)) a kj
  exact .trans (.app step (.refl b)) (.beta (.var rfl) b b)

private theorem vj (a : F1.HasKind d s .star) : F1.Conv d .star (.app J s) s :=
  .beta (.var rfl) a a


private abbrev iter (q : Ty) := Ty.all .star (.all .star q)
private abbrev delta (q : Ty) := iter (.arr q q)
private abbrev d2 := [Kind.star,Kind.star]

private def Constant (q : Ty) := ∀ {a b},
  F1.HasKind d2 a .star → F1.HasKind d2 b .star →
  F1.Conv d2 .star (pair (K q) a b) q

private theorem atW : Constant W := by
  intro a b ha hb
  have cv : F1.Conv d2 unary (.app (K W) a) (.abs .star W) :=
    .beta (.abs kw) ha (.abs kw)
  exact .trans (.app cv (.refl hb)) (.beta kw hb kw)

private theorem atBottom : Constant bottom := by
  intro a b ha hb
  have cv : F1.Conv d2 unary (.app (K bottom) a) (.abs .star bottom) :=
    .beta (.abs kb) ha (.abs kb)
  exact .trans (.app cv (.refl hb)) (.beta kb hb kb)


private abbrev full (s t : Ty) := iter (pair F s t)

private def sub (v : Ty) : Nat → Ty
  | 0 => v
  | n+1 => .var n

private def plug (f g t : Ty) : Ty :=
  Ty.subst (liftSub (liftSub (sub g)))
    (Ty.subst (liftSub (liftSub (liftSub (sub f)))) t)

/-- The second index always gives B → A at the right projection.
In a direct call, the first index carries the same invariant. For
a plain body give the first index ⊥ instead, to admit more inputs. -/
def Output (direct : Prop) (r : Ty) :=
  ∃ u v, r = full u v ∧ F1.Conv d2 .star (plug right J v) T ∧ (¬ direct → u = bottom)

private def Index (t : Ty) := F1.HasKind gs t .star ∧ F1.Conv d2 .star (plug right J t) T
private def Chain (r : Ty) := ∃ s t, r = pair F s t ∧ Index s ∧ Index t
private abbrev P' := (P.rename Nat.succ).rename Nat.succ

private theorem kP' : F1.HasKind gs P' .star :=
  F1.Boundary.kind_rename (F1.Boundary.kind_rename
    (e := .star :: [unary,binary]) (r := Nat.succ) kP (fun {_ _} a => a))
    (r := Nat.succ) (fun {_ _} a => a)

private theorem step (fn : F1.HasType gs g (.var i) P')
    (arg : F1.HasType gs g a bottom ∨ ∃ t, F1.HasType gs g a t ∧ Chain t) :
    ∃ t, F1.HasType gs g (.app (.var i) a) t ∧ Chain t := by
  have seed : Index T := ⟨kt,.refl kt⟩
  obtain ⟨r,val,s,t,rfl,hs,ht⟩ : ∃ r, F1.HasType gs g a r ∧ Chain r := by
    rcases arg with h|h
    · exact ⟨pair F T T,.inst h (.app (.app kF kt) kt),T,T,rfl,seed,seed⟩
    · exact h
  have op := F1.HasType.inst (.inst fn hs.1) ht.1
  change F1.HasType gs g (.var i)
    (.arr (pair F (instantiate (s.rename Nat.succ) t) t)
      (pair F (advance (instantiate (s.rename Nat.succ) t)) (instantiate (s.rename Nat.succ) t))) at op
  have drop : instantiate (s.rename Nat.succ) t = s := by
    unfold instantiate
    rw [ConversionCore.tySR]
    exact ConversionCore.tyIdentity s
  rw [drop] at op
  have index : Index (advance s) :=
    ⟨.app kG hs.1,.trans (vj (F1.conv_wellKinded hs.2).1) hs.2⟩
  exact ⟨_,.app op val,_,_,rfl,index,hs⟩

theorem supply (nf : redexes b = 0) (hit : Active (.lam b)) (ne : Neutral b)
    (rv : Returns v) (one : Limits v 0 b) (args : Limits (.lam b) 0 b)
    (width : freeWidth b ≤ n+1) :
    ∃ r, F1.HasType [] (context n) (.lam b) (op r) ∧ Output (Once 0 b) r := by
  obtain ⟨r,h,next,out⟩ := BatchBody.chains Chain kP' rv hit nf width one args step
  have ctx : (context n).map (Ty.rename Nat.succ) = context n := by
    simp [context,bottom,Ty.rename,upRen]
  have finish {s t} (res : F1.HasType gs (P' :: context n) b (pair F s t))
      (cv : F1.Conv d2 .star (plug right J t) T) (alt : ¬ Once 0 b → s = bottom) :
      ∃ r, F1.HasType [] (context n) (.lam b) (op r) ∧ Output (Once 0 b) r := by
    refine ⟨full s t,.gen (.gen (.lam kP (.gen (.gen ?_)))),s,t,rfl,cv,alt⟩
    simp only [List.map_cons,ctx]
    exact res
  by_cases once : Once 0 b
  · obtain ⟨s,t,rfl,_,ht⟩ := next once
    exact finish h ht.2 (fun no => (no once).elim)
  · rw [out.1 ⟨ne,by rintro rfl;exact hit rfl,once⟩] at h
    exact finish (s := bottom) (t := T) (.inst h (.app (.app kF kb) kt)) (.refl kt) (fun _ => rfl)

private theorem shift {k : Kind} (h : F1.HasType d g m p) :
    F1.HasType (k :: d) (g.map (Ty.rename Nat.succ)) m (p.rename Nat.succ) := by
  have up := F1Abstraction.type_subst (e := k :: d)
    (s := fun i => .var (Nat.succ i)) h (by intro i k look _; exact .var look)
  have rename : Ty.subst (fun i => .var (Nat.succ i)) = Ty.rename Nat.succ :=
    funext fun t => ConversionNormal.substVarRename t Nat.succ
  rwa [rename] at up

private def applyFG (f g r : Ty) :=
  instantiate (r.subst (liftSub (sub f))) g

/-- The seed is chosen under two result quantifiers precisely so
this instance has equal domain and codomain. -/
private theorem right_instance (fn : F1.HasType [] g f (op r)) (out : Output direct r) :
    F1.HasType [] g f (.arr W W) := by
  obtain ⟨u,v,rfl,cv,_⟩ := out
  have head := F1.HasType.inst (.inst fn
    (show F1.HasKind [] right binary from .abs kj)) kj
  have dom : F1.Conv [] .star (applyFG right J P) W :=
    .all (.all (.arr (vr ka kB) (vr (.app kj ka) ka)))
  change F1.HasType [] g f (.arr (applyFG right J P)
    (iter (pair right (plug right J u) (plug right J v)))) at head
  have kr : F1.HasKind d2 (plug right J u) .star := by
    cases F1.Boundary.typing_is_proper head with
    | arr _ a => cases a with
      | all b => cases b with
        | all c => cases c with
          | app z _ => cases z with
            | app _ k => exact k
  have res := F1.Conv.trans (vr kr (F1.conv_wellKinded cv).1) cv
  exact .conv head (.arr dom (.all (.all res))) (.arr kw kw)

private theorem constant_domain (cv : Constant q) :
    F1.Conv [] .star
      (iter (.arr (pair (K q) A B) (pair (K q) (.app J A) A))) (delta q) :=
  .all (.all (.arr (cv ka kB) (cv (.app kj ka) ka)))

/-- The head itself and every subsequent self-call can supply W → W.
The second projection gives the initial arrow. Then use F constantly W. -/
theorem self (out : Output direct r) : SelfSpec.Repeats (op r) := by
  intro g f fn j
  refine iterate (fun z => F1.HasType [] g z (.arr W W)) (right_instance fn out) ?_ j
  intro z ww
  obtain ⟨u,v,rfl,_⟩ := out
  have all : F1.HasType [] g z (delta W) :=
    .gen (.gen (shift (shift ww)))
  have head := F1.HasType.inst (.inst fn
    (show F1.HasKind [] (K W) binary from .abs (.abs kw))) kj
  have cv := constant_domain atW
  have arg := F1.HasType.conv all cv.sym (F1.conv_wellKinded cv).1
  have result := F1.HasType.app head arg
  have take {s t} (h : F1.HasType [] g (.app f z) (iter (pair (K W) s t))) :
      F1.HasType [] g (.app f z) (.arr W W) := by
    cases F1.Boundary.typing_is_proper h with
    | all k => cases k with
      | all body => cases body with
        | app l kt => cases l with
          | app _ ks =>
            have res : F1.HasType [] g (.app f z) (iter W) :=
              .conv h (.all (.all (atW ks kt))) (.all (.all kw))
            have w : F1.HasType [] g (.app f z) W := .inst (.inst res kb) kb
            exact .inst (.inst w kw) kw
  exact ⟨take result,_,result⟩

private theorem mono_step (fn : F1.HasType [] g f (op r)) (out : Output direct r)
    (arg : F1.HasType [] g m arrow) : F1.HasType [] g (.app f m) bottom := by
  obtain ⟨u,v,rfl,_⟩ := out
  have head := F1.HasType.inst (.inst fn
    (show F1.HasKind [] (K bottom) binary from .abs (.abs kb))) kj
  have cv := constant_domain atBottom
  have all : F1.HasType [] g m (delta bottom) := .gen (.gen (shift (shift arg)))
  have val := F1.HasType.conv all cv.sym (F1.conv_wellKinded cv).1
  have result := F1.HasType.app head val
  have take {s t} (h : F1.HasType [] g (.app f m) (iter (pair (K bottom) s t))) :
      F1.HasType [] g (.app f m) bottom := by
    cases F1.Boundary.typing_is_proper h with
    | all k => cases k with
      | all body => cases body with
        | app l kt => cases l with
          | app _ ks =>
            have res : F1.HasType [] g (.app f m) (iter bottom) :=
              .conv h (.all (.all (atBottom ks kt))) (.all (.all kb))
            exact .inst (.inst res kb) kb
  exact take result

theorem mono (out : Output direct r) (val : F1.HasType [] (context n) m arrow) :
    Iterates n (op r) m := by
  intro f fn k
  refine iterate (fun a => F1.HasType [] (op r :: context n) a arrow)
    (typing_weaken_head val _) ?_ k
  intro a ha
  have step := mono_step fn out ha
  exact ⟨.inst step (.arr kb kb),_,step⟩

private theorem first (ha : F1.HasKind d2 a .star) (hb : F1.HasKind d2 b .star) :
    F1.Conv d2 .star (pair left a b) a := by
  have up := F1.Boundary.kind_rename (e := .star :: d2) (r := Nat.succ) ha (fun {_ _} h => h)
  have step : F1.Conv d2 unary (.app left a) (.abs .star (a.rename Nat.succ)) :=
    .beta (.abs (.var rfl)) ha (.abs up)
  have drop : instantiate (a.rename Nat.succ) b = a := by
    unfold instantiate
    rw [ConversionCore.tySR]
    exact ConversionCore.tyIdentity a
  have out : F1.HasKind d2 (instantiate (a.rename Nat.succ) b) .star := drop.symm ▸ ha
  have cv := F1.Conv.trans (.app step (.refl hb)) (.beta up hb out)
  rwa [drop] at cv

/-- First projection recovers an arbitrary unary family. Generalize
the second, unused index before passing the original argument. -/
private theorem family_step (fn : F1.HasType [] g f (op r))
    (arg : F1.HasType [] g m (.all .star (.arr (.var 0) q))) :
    ∃ k, F1.HasType [] g (.app f m) (applyFG left k r) := by
  obtain ⟨k,hk,val⟩ := BatchInput.family_input arg
  have head := F1.HasType.inst (.inst fn
    (show F1.HasKind [] left binary from .abs (.abs (.var rfl)))) hk
  refine ⟨k,.app head ?_⟩
  change F1.HasType [] g m (applyFG left k P)
  apply F1.HasType.gen
  apply F1.HasType.gen
  have k' : F1.HasKind d2 ((k.rename Nat.succ).rename Nat.succ) unary :=
    F1.Boundary.kind_rename
      (F1.Boundary.kind_rename (e := [.star]) (r := Nat.succ) hk (fun {_ _} h => h))
      (r := Nat.succ) (fun {_ _} h => h)
  have cv := F1.Conv.arr (first ka (kB (d := []))) (first (.app k' ka) ka)
  have up := shift (k := .star) (shift (k := .star) val)
  have use := F1.HasType.inst up (ka (d := []))
  have drop : instantiate ((((k.rename Nat.succ).rename Nat.succ).rename Nat.succ)) A =
      (k.rename Nat.succ).rename Nat.succ := by
    unfold instantiate
    rw [ConversionCore.tySR]
    exact ConversionCore.tyIdentity _
  have lift_eq (u : Ty) : Ty.rename (upRen Nat.succ) (u.rename Nat.succ) =
      (u.rename Nat.succ).rename Nat.succ := by
    simp only [ConversionCore.tyRR]
    rfl
  change F1.HasType _ _ m (.arr A (.app (instantiate
    (Ty.rename (upRen Nat.succ) (Ty.rename (upRen Nat.succ) (k.rename Nat.succ))) A) A)) at use
  rw [lift_eq,lift_eq] at use
  rw [drop] at use
  exact .conv use cv.sym (F1.conv_wellKinded cv).1

theorem family (h : F1.HasType [] (context n) m (.all .star (.arr (.var 0) q))) :
    Serves n (op r) m := by
  intro f fn
  obtain ⟨_,res⟩ := family_step fn (typing_weaken_head h _)
  exact ⟨_,res⟩

/-- At a plain result the first projection always gives bottom.
Thus even a supplier that starts with two lambdas can repeat. -/
theorem plain (out : Output direct r) (no : ¬ direct)
    (h : F1.HasType [] (context n) m (.all .star (.arr (.var 0) q))) :
    Iterates n (op r) m := by
  obtain ⟨s,t,rfl,_,inner⟩ := out
  obtain rfl := inner no
  intro f fn j
  let env := op (full bottom t) :: context n
  refine iterate (fun a => F1.HasType [] env a (.all .star (.arr (.var 0) q)))
    (typing_weaken_head h _) ?_ j
  intro a ha
  obtain ⟨k,res⟩ := family_step fn ha
  have take {u} (v : F1.HasType [] env (.app f a) (iter (pair left bottom u))) :
      F1.HasType [] env (.app f a) bottom := by
    cases F1.Boundary.typing_is_proper v with
    | all l => cases l with
      | all b => cases b with
        | app _ ku =>
          have value := F1.HasType.conv v (.all (.all (first kb ku))) (.all (.all kb))
          exact .inst (.inst value kb) kb
  have value := take res
  exact ⟨.inst value (F1.Boundary.typing_is_proper ha),_,value⟩

end FrontierResearch.Lowering.SelfChoice
