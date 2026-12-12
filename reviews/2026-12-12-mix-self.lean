import FrontierResearch.Lowering.Mix

/-!
#197. In λd.h (d d) (d L) (d (d Δ)), every d refers to a single
binder. Supply it once with λx.x (x h). Use no kind above order one.
From formal/ run
  lake build FrontierResearch.Lowering.Mix
  lake env lean -t 0 ../reviews/2026-12-12-mix-self.lean
-/
namespace MixSelf
open FrontierResearch FrontierResearch.Problem5 FrontierResearch.Problem5.Omega
open FrontierResearch.Lowering Subject SingleRedex FixedOperator NormalHead
open CriticalDemands (context)
open FreeHeadLowering (bottom)
open BatchSpec (unary)
open MixChoice (binary)

private abbrev x := Term.var 0
private abbrev h := Term.var 1
private abbrev b := Term.app x (.app x h)
private abbrev U := Term.lam b
private abbrev L := Term.lam (.lam (.app x h))
private abbrev D := Term.selfApp
private abbrev self := Term.app x x
private abbrev client :=
  Term.app (.app (.app h self) (.app x L)) (.app x (.app x D))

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
private abbrev R := Ty.all .star (.all .star
  (pair F (advance (advance T)) (advance T)))
abbrev p := Ty.all binary (.all unary (.arr P R))

private abbrev gs := [Kind.star,Kind.star,unary,binary]
private theorem kb : F1.HasKind d bottom .star := .all (.var rfl)
private theorem ka : F1.HasKind (.star :: .star :: d) A .star := .var rfl
private theorem kB : F1.HasKind (.star :: .star :: d) B .star := .var rfl
private theorem kt : F1.HasKind (.star :: .star :: d) T .star := .arr kB ka
private theorem kw : F1.HasKind d W .star := .all (.all kt)
private theorem kF : F1.HasKind gs F binary := .var rfl
private theorem kG : F1.HasKind gs G unary := .var rfl
private theorem kP : F1.HasKind [unary,binary] P .star :=
  .all (.all (.arr (.app (.app kF ka) kB) (.app (.app kF (.app kG ka)) ka)))

/-- Start at F T T. Carry the preceding index as the second argument.
The two calls give F (G T) T and F (G (G T)) (G T). -/
theorem supply : F1.HasType [] (context 1) U p := by
  apply F1.HasType.gen
  apply F1.HasType.gen
  apply F1.HasType.lam kP
  apply F1.HasType.gen
  apply F1.HasType.gen
  let q := (P.rename Nat.succ).rename Nat.succ
  let env := [q,bottom]
  have kq : F1.HasKind gs q .star :=
    F1.Boundary.kind_rename (F1.Boundary.kind_rename
      (e := .star :: [unary,binary]) (r := Nat.succ) kP (fun {_ _} a => a))
      (r := Nat.succ) (fun {_ _} a => a)
  have fn : F1.HasType gs env x q := .var rfl kq
  have seed : F1.HasType gs env h bottom := .var rfl kb
  have start : F1.HasType gs env h (pair F T T) := .inst seed (.app (.app kF kt) kt)
  have step : F1.HasType gs env (.app x h) (pair F (advance T) T) :=
    .app (.inst (.inst fn kt) kt) start
  exact .app (.inst (.inst fn (.app kG kt)) kt) step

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

/-- Specializing the same p to the second projection gives W → W. -/
theorem right_instance (fn : F1.HasType d g f p) : F1.HasType d g f (.arr W W) := by
  have head := F1.HasType.inst (.inst fn
    (show F1.HasKind d right binary from .abs kj)) kj
  have cv : F1.Conv d .star
      (.all .star (.all .star (.arr (pair right A B) (pair right (.app J A) A)))) W :=
    .all (.all (.arr (vr ka kB) (vr (.app kj ka) ka)))
  have out : F1.Conv d .star
      (.all .star (.all .star (pair right (.app J (.app J T)) (.app J T)))) W :=
    .all (.all (.trans (vr (.app kj (.app kj kt)) (.app kj kt)) (vj kt)))
  exact .conv head (.arr cv out) (.arr kw kw)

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

private theorem constant_conv (cv : Constant q) :
    F1.Conv [] .star
      (.arr (iter (.arr (pair (K q) A B) (pair (K q) (.app J A) A)))
        (iter (pair (K q) (.app J (.app J T)) (.app J T))))
      (.arr (delta q) (iter q)) :=
  .arr (.all (.all (.arr (cv ka kB) (cv (.app kj ka) ka))))
    (.all (.all (cv (.app kj (.app kj kt)) (.app kj kt))))

/-- Under two more type binders, the same d still has p. -/
private theorem bound : F1.HasType d [p,bottom] x p := by
  have kp := F1.Boundary.typing_is_proper supply
  have up := F1.Boundary.kind_rename (e := d) (r := id) kp (by simp)
  exact .var rfl (by simpa [Ty.rename,upRen,p,P,R,pair,F,G,A,B,T,advance] using up)

private abbrev gamma := [p,bottom]
private theorem head : F1.HasType [] gamma x p := bound

theorem self_call : F1.HasType [] gamma self (iter W) := by
  have op := F1.HasType.inst (.inst head
    (show F1.HasKind [] (K W) binary from .abs (.abs kw))) kj
  have cv := constant_conv atW
  have fn := F1.HasType.conv op cv (F1.conv_wellKinded cv).2
  have arg : F1.HasType [] gamma x (delta W) := by
    apply F1.HasType.gen
    apply F1.HasType.gen
    exact right_instance (g := gamma) (f := x) (bound (d := d2))
  exact .app fn arg

private theorem repeat_call (arg : F1.HasType [] gamma a (delta bottom)) :
    F1.HasType [] gamma (.app x a) bottom := by
  have op := F1.HasType.inst (.inst head
    (show F1.HasKind [] (K bottom) binary from .abs (.abs kb))) kj
  have cv := constant_conv atBottom
  have fn := F1.HasType.conv op cv (F1.conv_wellKinded cv).2
  have val := F1.HasType.app fn arg
  exact .inst (.inst val kb) kb

theorem twice : F1.HasType [] gamma (.app x (.app x D)) bottom := by
  have arg : F1.HasType [] gamma D (delta bottom) := by
    apply F1.HasType.gen
    apply F1.HasType.gen
    apply F1.HasType.lam kb
    have v : F1.HasType d2 (bottom :: gamma) x bottom := .var rfl kb
    exact .app (.inst v (.arr kb kb)) v
  exact repeat_call (.inst (repeat_call arg) (.all (.all (.arr kb kb))))

private abbrev H := Ty.abs .star arrow
private theorem kh : F1.HasKind d H unary := .abs (.arr kb kb)
private theorem fst_a :
    F1.Conv d2 .star (pair left A B) A := by
  have r : F1.Conv d2 unary (.app left A) (.abs .star (.var 2)) :=
    .beta (.abs (.var rfl)) ka (.abs (.var rfl))
  exact .trans (.app r (.refl kB)) (.beta (.var rfl) kB ka)

private theorem fst_out :
    F1.Conv d2 .star (pair left (.app H A) A) arrow := by
  have g : F1.Conv d2 .star (.app H A) arrow := .beta (.arr kb kb) ka (.arr kb kb)
  have r : F1.Conv d2 unary (.app left arrow) (.abs .star arrow) :=
    .beta (.abs (.var rfl)) (.arr kb kb) (.abs (.arr kb kb))
  exact .trans (.app (.app (.refl (.abs (.abs (.var rfl)))) g) (.refl ka))
    (.trans (.app r (.refl ka)) (.beta (.arr kb kb) ka (.arr kb kb)))

/-- The first projection accepts a passive input with two leading lambdas. -/
theorem single : ∃ t, F1.HasType [] gamma (.app x L) t := by
  have op := F1.HasType.inst (.inst head
    (show F1.HasKind [] left binary from .abs (.abs (.var rfl)))) kh
  have arg : F1.HasType [] gamma L (iter (.arr A arrow)) := by
    apply F1.HasType.gen
    apply F1.HasType.gen
    apply F1.HasType.lam ka
    apply F1.HasType.lam kb
    have v : F1.HasType d2 (bottom :: A :: gamma) x bottom := .var rfl kb
    have u : F1.HasType d2 (bottom :: A :: gamma) h A := .var rfl ka
    exact .app (.inst v (.arr ka kb)) u
  have cv := F1.Conv.sym (.all (.all (.arr fst_a fst_out)))
  have val := F1.HasType.conv arg cv (F1.conv_wellKinded cv).2
  exact ⟨_,.app op val⟩

private theorem append (fn : F1.HasType [] gamma a bottom)
    (arg : F1.HasType [] gamma m t) : F1.HasType [] gamma (.app a m) bottom :=
  .app (.inst fn (.arr (F1.Boundary.typing_is_proper arg) kb)) arg

/-- The same single binder is used in all five occurrences of d. -/
theorem program :
    F1.HasType [] (context 1) U p ∧
    F1.HasType [] (p :: context 1) client bottom ∧
    F1.HasType [] (context 1) (.app (.lam client) U) bottom := by
  obtain ⟨_,val⟩ := single
  have body := append (append (append (show F1.HasType [] gamma h bottom from .var rfl kb) self_call) val) twice
  exact ⟨supply,body,.app (.lam (F1.Boundary.typing_is_proper supply) body) supply⟩

private theorem tested (ok : (normalDevelopment (NestPath.expand b k m)).isSome = true) :
    NestPath.Ends b k m := by
  cases e : normalDevelopment (NestPath.expand b k m) with
  | none => simp [e] at ok
  | some w => exact ⟨m,w,.refl m,normalDevelopment_iff.mp e⟩

theorem tests :
    redexes U = 0 ∧ 0 < occurrences 0 b ∧
    NestPath.Ends b 1 U ∧ NestPath.Ends b 1 L ∧ NestPath.Ends b 2 D := by
  exact ⟨by decide,by decide,tested (by decide),tested (by decide),tested (by decide)⟩

#print axioms supply
#print axioms right_instance
#print axioms self_call
#print axioms single
#print axioms twice
#print axioms program
#print axioms tests

end MixSelf
