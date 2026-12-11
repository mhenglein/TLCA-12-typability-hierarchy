import FrontierResearch.Lowering.ProbeRequests

/-! Realizing matched prefixes on N. One binary constructor selects
the identity test at the first call and the requested output at the
other. Two unary constructors temporarily erase all payload dependence
while the parameter of G is applied to itself. -/
namespace FrontierResearch.Lowering.ProbeRealization
open Problem5 Problem5.Omega ConversionCore FiniteClients OpenObservations
open DomainProbe CallDichotomy FreeHeadLowering BinderMaps ProbeRequests

private abbrev un := Kind.arr .star .star
private abbrev bin := Kind.arr .star un
private abbrev ap (f a b : Ty) := Ty.app (.app f a) b
private abbrev idT := Ty.abs .star (.var 0)
private abbrev constT (a : Ty) := Ty.abs .star (a.rename Nat.succ)
private abbrev fst := Ty.abs .star (.abs .star (.var 1))
private abbrev snd := Ty.abs .star (.abs .star (.var 0))

-- Keep the four scopes explicit: A and B see both copies of r,
-- C just the outer copy, and D neither.
private structure Data (r : List Kind) where
  a : Ty
  b : Ty
  c : Ty
  d : Ty

private structure OK (e : List Kind) (p : Data r) : Prop where
  fr : F1.FirstContext r
  a : F1.HasKind (r ++ (r ++ e)) p.a .star
  b : F1.HasKind (r ++ (r ++ e)) p.b .star
  c : F1.HasKind (r ++ e) p.c .star
  d : F1.HasKind e p.d .star

private def Data.sub (p : Data r) (s : Nat → Ty) : Data r :=
  let u := liftSubN r.length s
  ⟨p.a.subst (liftSubN r.length u),p.b.subst (liftSubN r.length u),p.c.subst u,p.d.subst s⟩

private def Data.up (p : Data r) := p.sub (fun i => .var (i+1))

private theorem lifts (n : Nat) (s t : Nat → Ty) :
    (fun i => (liftSubN n s i).subst (liftSubN n t)) =
    liftSubN n (fun i => (s i).subst t) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext i
    cases i with
    | zero => rfl
    | succ i =>
      change ((liftSubN n s i).rename Nat.succ).subst (liftSub (liftSubN n t)) =
        (liftSubN n (fun i => (s i).subst t) i).rename Nat.succ
      rw [← ih, tyRS, tySR]
      rfl

private theorem twice (p : Data r) (s t : Nat → Ty) :
    (p.sub s).sub t = p.sub (fun i => (s i).subst t) := by
  simp only [Data.sub,tySS,lifts]

private theorem lift_id (n : Nat) : liftSubN n Ty.var = Ty.var := by
  induction n with
  | zero => rfl
  | succ n ih => rw [liftSubN,ih]; funext i; cases i <;> rfl

private theorem up_inst (p : Data r) (a : Ty) : p.up.sub (oneSub a) = p := by
  rw [Data.up,twice]
  change p.sub Ty.var = p
  simp only [Data.sub,lift_id,tyIdentity]

private theorem up_lift (p : Data r) (s : Nat → Ty) : p.up.sub (liftSub s) = (p.sub s).up := by
  rw [Data.up,Data.up,twice,twice]
  simp only [Ty.subst,liftSub,ConversionNormal.substVarRename]

private abbrev Valid (d e : List Kind) (s : Nat → Ty) :=
  ∀ {i k}, d[i]? = some k → F1.FirstKind k → F1.HasKind e (s i) k

private theorem lift_valid (r : List Kind) (h : Valid d e s) :
    Valid (r ++ d) (r ++ e) (liftSubN r.length s) := by
  induction r with
  | nil => exact h
  | cons k r ih =>
    intro i j pos hj
    cases i with
    | zero => exact .var pos
    | succ => exact F1.Boundary.kind_rename (ih pos hj) (fun hit => hit)

private theorem OK.up {p : Data r} (h : OK e p) : OK (k :: e) p.up := by
  have v : Valid e (k :: e) (fun i => .var (i+1)) := fun pos _ => .var pos
  have u := @lift_valid _ _ _ r v
  exact ⟨h.fr,F1.Boundary.kind_subst h.a (lift_valid r u),
    F1.Boundary.kind_subst h.b (lift_valid r u),
    F1.Boundary.kind_subst h.c u,F1.Boundary.kind_subst h.d v⟩

private abbrev raise (r : List Kind) (a : Ty) := renameDepth r.length a
private abbrev deep (r : List Kind) (a : Ty) := raise r (raise r a)

private theorem raise_kind (r : List Kind) (k : F1.HasKind e a j) :
    F1.HasKind (r ++ e) (raise r a) j := by
  rw [raise,shift_eq]
  exact shiftPast_kind (as := []) (rs := r) k

private def T (p : Data r) (z f g : Ty) :=
  let x := Ty.app (deep r f) p.a
  let y := Ty.app (deep r f) p.b
  quantify r (.arr (quantify r (.arr x (ap (deep r z) x y))) (.app (raise r g) p.c))

private def body (p : Data r) (z f g : Ty) := Ty.arr (T p z f g) (ap z (T p z f g) p.d)
private def W (p : Data r) (z : Ty) :=
  Ty.all un (.all un (body p.up.up (renameDepth 2 z) (.var 1) (.var 0)))
private def decl (p : Data r) := Ty.all bin (.arr (W p.up (.var 0)) (W p.up (.var 0)))

private theorem body_sub (p : Data r) (z f g : Ty) (s : Nat → Ty) :
    (body p z f g).subst s = body (p.sub s) (z.subst s) (f.subst s) (g.subst s) := by
  simp only [body,T,Data.sub,ap,deep,raise,Ty.subst,IdentityDomain.quantify_subst,
    ProducersSyntax.shift_lift]

private theorem W_sub (p : Data r) (z : Ty) (s : Nat → Ty) :
    (W p z).subst s = W (p.sub s) (z.subst s) := by
  unfold W
  change Ty.all un (.all un ((body _ _ _ _).subst (liftSubN 2 s))) = _
  rw [body_sub,ProducersSyntax.shift_lift]
  change Ty.all un (.all un (body (p.up.up.sub (liftSub (liftSub s))) _ (.var 1) (.var 0))) = _
  rw [up_lift,up_lift]

private theorem kt {p : Data r} (h : OK e p) (kz : F1.HasKind e z bin)
    (kf : F1.HasKind e f un) (kg : F1.HasKind e g un) : F1.HasKind e (T p z f g) .star := by
  have k := raise_kind r (raise_kind r kf)
  have x := F1.HasKind.app k h.a
  have y := F1.HasKind.app k h.b
  exact quant_kind h.fr (.arr (quant_kind h.fr
    (.arr x (.app (.app (raise_kind r (raise_kind r kz)) x) y))) (.app (raise_kind r kg) h.c))

private theorem kw {p : Data r} (h : OK e p) (kz : F1.HasKind e z bin) :
    F1.HasKind e (W p z) .star := by
  have k := raise_kind [un,un] kz
  have t := kt h.up.up k (f := .var 1) (g := .var 0) (.var rfl) (.var rfl)
  exact .all (.all (.arr t (.app (.app k t) h.up.up.d)))

private theorem kd {p : Data r} (h : OK e p) : F1.HasKind e (decl p) .star := by
  have k := kw (e := bin :: e) h.up (z := .var 0) (.var rfl)
  exact .all (.arr k k)

private theorem as_type (h : F1.HasType e g m t) (k : F1.HasKind e u .star)
    (cv : Conv t u) : F1.HasType e g m u :=
  .conv h (ConversionReflection.reflect_conv (F1.Boundary.typing_is_proper h) k cv) k

private theorem read_decl {p : Data r} (h : F1.HasType e g m (decl p)) (k : F1.HasKind e z bin) :
    F1.HasType e g m (.arr (W p z) (W p z)) := by
  have out := F1.HasType.inst h k
  change F1.HasType e g m (.arr ((W p.up (.var 0)).subst (oneSub z))
    ((W p.up (.var 0)).subst (oneSub z))) at out
  rw [W_sub,up_inst] at out
  exact out

private theorem drop_one (a b : Ty) : (a.rename Nat.succ).subst (oneSub b) = a := by
  rw [tySR]
  exact tyIdentity _

private theorem read_W {p : Data r} (h : F1.HasType e ctx m (W p z))
    (kf : F1.HasKind e f un) (kg : F1.HasKind e g un) :
    F1.HasType e ctx m (body p z f g) := by
  have use := F1.HasType.inst (.inst h kf) kg
  change F1.HasType e ctx m (((body p.up.up (renameDepth 2 z) (.var 1) (.var 0)).subst
    (liftSub (oneSub f))).subst (oneSub g)) at use
  rw [body_sub,body_sub,up_lift,up_inst,up_inst] at use
  have shift : (renameDepth 2 z).subst (liftSub (oneSub f)) = z.rename Nat.succ := by
    rw [renameDepth,tySR]
    change (renameDepth 1 z).subst (fun i => (oneSub f i).rename Nat.succ) = _
    rw [← tyRS]
    exact congrArg (Ty.rename Nat.succ) (drop_one z f)
  rw [shift,drop_one] at use
  change F1.HasType e ctx m (body p z ((f.rename Nat.succ).subst (oneSub g)) g) at use
  rwa [drop_one] at use

private theorem left (a b : Ty) : Conv (ap fst a b) a := by
  refine .trans (.app .beta .refl) (.trans .beta ?_)
  change Conv ((a.rename Nat.succ).subst (oneSub b)) a
  rw [drop_one]
  exact .refl

private theorem right (a b : Ty) : Conv (ap snd a b) b :=
  .trans (.app .beta .refl) .beta

private theorem constant (a b : Ty) : Conv (.app (constT a) b) a := by
  refine .trans .beta ?_
  change Conv ((a.rename Nat.succ).subst (oneSub b)) a
  rw [drop_one]
  exact .refl

private theorem raise_const (r : List Kind) (a : Ty) : raise r (constT a) = constT (raise r a) := by
  simp only [raise,shift_eq,constT,Ty.rename,tyRR]
  rfl

private theorem raise_ap (r : List Kind) (z a b : Ty) :
    raise r (ap z a b) = ap (raise r z) (raise r a) (raise r b) := by
  simp only [raise,shift_eq,ap,Ty.rename]

private theorem wrap_arr (r : List Kind) (a b : Ty) :
    VacuousPrefix.wrap r (.arr a b) = quantify r (.arr (raise r a) (raise r b)) := by
  simp only [VacuousPrefix.wrap,raise,shift_eq,Ty.rename]

private abbrev J (r : List Kind) (z t : Ty) := VacuousPrefix.wrap r (.arr t (ap z t t))
private abbrev L (r : List Kind) (z t u : Ty) := VacuousPrefix.wrap r (.arr (J r z t) u)

private theorem raise_wrap (r : List Kind) (t : Ty) :
    raise r (VacuousPrefix.wrap r t) = VacuousPrefix.wrap r (raise r t) := by
  rw [raise,raise,shift_eq,shift_eq,← ConversionNormal.substVarRename,
    ← ConversionNormal.substVarRename,VacuousPrefix.subst]

private theorem erase (p : Data r) (z t u : Ty) :
    Conv (T p z (constT t) (constT u)) (L r z t u) := by
  unfold T L J
  have arr (x y : Ty) : raise r (.arr x y) = .arr (raise r x) (raise r y) := by
    simp only [raise,shift_eq,Ty.rename]
  rw [wrap_arr,raise_wrap,arr,wrap_arr]
  simp only [deep,raise_const,raise_ap]
  exact quantify_conv r (.arr (quantify_conv r (.arr (constant _ _)
    (.app (.app .refl (constant _ _)) (constant _ _)))) (constant _ _))

private theorem specialize {p : Data r} (h : OK e p) (kz : F1.HasKind e z bin)
    (x : F1.HasType e g m (W p z)) (kt : F1.HasKind e t .star) (ku : F1.HasKind e u .star) :
    F1.HasType e g m (.arr (L r z t u) (ap z (L r z t u) p.d)) := by
  have kc {a} (ka : F1.HasKind e a .star) : F1.HasKind e (constT a) un :=
    .abs (F1.Boundary.kind_rename ka (fun hit => hit))
  have j := VacuousPrefix.kind r h.fr (.arr kt (.app (.app kz kt) kt))
  have l := VacuousPrefix.kind r h.fr (.arr j ku)
  have eq := erase p z t u
  exact as_type (read_W x (kc kt) (kc ku)) (.arr l (.app (.app kz l) h.d))
    (.arr eq (.app (.app .refl eq) .refl))

/-- Choose constants independently on the two occurrences. Put j = J(t).
As a value, x at (t, R j j) has input J(j). As an operator, x at
(j, R (J(j)) D) expects exactly this value generalized over r. -/
private theorem supplier {p : Data r} (h : OK e p) : F1.HasType e g guard (decl p) := by
  apply F1.HasType.gen
  have hp : OK (bin :: e) p.up := h.up
  have kz : F1.HasKind (bin :: e) (.var 0) bin := .var rfl
  have k := kw hp kz
  apply F1.HasType.lam k
  have x : F1.HasType (bin :: e) (W p.up (.var 0) :: g.map (Ty.rename Nat.succ)) (.var 0)
      (W p.up (.var 0)) := .var rfl k
  have t : F1.HasKind (bin :: e) bottom .star := .all (.var rfl)
  have j := VacuousPrefix.kind r h.fr (.arr t (.app (.app kz t) t))
  have jj := VacuousPrefix.kind r h.fr (.arr j (.app (.app kz j) j))
  have arg := specialize hp kz x t (.app (.app kz j) j)
  have fn := specialize hp kz x j (.app (.app kz jj) hp.d)
  have xx := F1.HasType.app fn (VacuousPrefix.add r h.fr arg)
  exact .app (.lam (F1.Boundary.typing_is_proper xx) (.var rfl k)) xx

private theorem identity (fr : F1.FirstContext r) (ka : F1.HasKind (r ++ e) a .star) :
    F1.HasType e g Term.identity (quantify r (.arr a a)) := by
  have core {e g t} (k : F1.HasKind (r ++ e) t .star)
      (base : ∀ ctx, F1.HasType (r ++ e) ctx Term.identity t) :
      F1.HasType e g Term.identity (quantify r t) := by
    clear ka
    induction r generalizing t with
    | nil => exact base _
    | cons q r ih =>
      letI := fr.1
      exact ih fr.2 (.all k) (fun _ => .gen (base _))
  exact core (.arr ka ka) (fun _ => .lam ka (.var rfl ka))

/-- Instantiate the outer r once. The inner r is still present, with
independent variables. I can receive the resulting polymorphic type. -/
private theorem test (fr : F1.FirstContext r) (ka : F1.HasKind (r ++ (r ++ e)) a .star)
    (kc : F1.HasKind (r ++ e) c .star) :
    let u := quantify r (.arr (quantify r (.arr a a)) c)
    F1.HasType e g probe (.arr u u) := by
  intro u
  have kb := F1.HasKind.arr (quant_kind fr (.arr ka ka)) kc
  have ku := quant_kind fr kb
  have x : F1.HasType e (u :: g) (.var 0) u := .var rfl ku
  have params := VacuousPrefix.fillers (d := e) r fr
  have fx := VectorFamilies.specialize_prefix_dep fr params kb x
  simp only [Ty.subst,IdentityDomain.quantify_subst] at fx
  have arg := F1.Boundary.kind_subst ka (lift_valid r (SimultaneousInputs.first_valid params))
  have xi := F1.HasType.app fx (identity fr arg)
  exact .lam ku (.app (.lam (F1.Boundary.typing_is_proper xi) (.var rfl ku)) xi)

private theorem test_body {p : Data r} (h : OK e p)
    (kf : F1.HasKind e f un) (kg : F1.HasKind e g un) :
    F1.HasType e ctx probe (body p fst f g) := by
  have kz : F1.HasKind e fst bin := .abs (.abs (.var rfl))
  have t := kt h kz kf kg
  have x := F1.HasKind.app (raise_kind r (raise_kind r kf)) h.a
  have c := F1.HasKind.app (raise_kind r kg) h.c
  have eq : Conv (T p fst f g) (quantify r (.arr (quantify r
      (.arr (.app (deep r f) p.a) (.app (deep r f) p.a))) (.app (raise r g) p.c))) := by
    have closed : deep r fst = fst := by simp only [deep,raise,shift_eq,fst,Ty.rename]; rfl
    unfold T
    rw [closed]
    exact quantify_conv r (.arr (quantify_conv r (.arr .refl (left _ _))) .refl)
  exact as_type (test h.fr x c) (.arr t (.app (.app kz t) h.d))
    (.arr eq.sym ((left _ _).trans eq).sym)

/-- The choice R = first makes all the tested arrows identities. -/
private theorem inner {p : Data r} (h : OK e p) : F1.HasType e ctx probe (W p fst) :=
  .gen (.gen (test_body h.up.up (.var rfl) (.var rfl)))

/-- The choice R = second restores all four payloads. -/
private theorem finish {p : Data r} (h : OK e p) (src : F1.HasType e ctx m (W p snd)) :
    F1.HasType e ctx m (row r p.a p.b p.c p.d) := by
  have ki : F1.HasKind e idT un := .abs (.var rfl)
  have out := read_W src ki ki
  have k := F1.HasKind.arr (quant_kind h.fr (.arr (quant_kind h.fr (.arr h.a h.b)) h.c)) h.d
  refine as_type out k (.arr ?_ (right _ _))
  have z : deep r snd = snd := by simp only [deep,raise,shift_eq,snd,Ty.rename]; rfl
  have i : raise r idT = idT := by simp only [raise,shift_eq,idT,Ty.rename]; rfl
  unfold T
  rw [z,deep,i,i]
  exact quantify_conv r (.arr (quantify_conv r
    (.arr .beta ((right _ _).trans .beta))) .beta)

private theorem realize {p : Data r} (h : OK e p) :
    F1.HasType e [bottom] subject (row r p.a p.b p.c p.d) := by
  have k := kd h
  have f : F1.HasType e [decl p,bottom] (.var 0) (decl p) := .var rfl k
  have z : F1.HasType e [decl p,bottom] (.var 1) bottom := .var rfl (.all (.var rfl))
  have l : F1.HasKind e fst bin := .abs (.abs (.var rfl))
  have u : F1.HasKind e snd bin := .abs (.abs (.var rfl))
  have one := F1.HasType.app (read_decl f l) (inner h)
  have mid := F1.HasType.app (.inst z (.arr (kw h l) (kw h u))) one
  have two := F1.HasType.app (read_decl f u) mid
  exact .app (.lam k (finish h two)) (supplier h)

/-- No agreement or independence of payloads is required. -/
theorem at_row (fr : F1.FirstContext r) (a : F1.HasKind (r ++ (r ++ e)) x .star)
    (b : F1.HasKind (r ++ (r ++ e)) y .star) (c : F1.HasKind (r ++ e) u .star)
    (d : F1.HasKind e v .star) : F1.HasType e [bottom] subject (row r x y u v) :=
  realize (p := ⟨x,y,u,v⟩) ⟨fr,a,b,c,d⟩

theorem of_request (h : Request r e t) : F1.HasType e [bottom] subject t := by
  induction h with
  | arrow fr a b c d => exact at_row fr a b c d
  | all _ ih => exact .gen ih
  | conv _ cv ih => exact .conv ih cv (F1.conv_wellKinded cv).2

/-! The same projection constructors can select between complete rows.
Place the single new variable outside both copies of r. -/

private def Data.type (p : Data r) := row r p.a p.b p.c p.d

private theorem OK.kind {p : Data r} (h : OK e p) : F1.HasKind e p.type .star :=
  .arr (quant_kind h.fr (.arr (quant_kind h.fr (.arr h.a h.b)) h.c)) h.d

private def pick (p q : Data r) (z : Ty) : Data r :=
  ⟨ap (deep r z) p.a q.a,ap (deep r z) p.b q.b,ap (raise r z) p.c q.c,ap z p.d q.d⟩

private theorem pick_kind {p q : Data r} (h : OK e p) (k : OK e q) (z : F1.HasKind e s bin) :
    OK e (pick p q s) := by
  have u := raise_kind r z
  have v := raise_kind r u
  exact ⟨h.fr,.app (.app v h.a) k.a,.app (.app v h.b) k.b,.app (.app u h.c) k.c,
    .app (.app z h.d) k.d⟩

private theorem pick_sub (p q : Data r) (z : Ty) (s : Nat → Ty) :
    (pick p q z).type.subst s = (pick (p.sub s) (q.sub s) (z.subst s)).type := by
  simp only [Data.type,row,Data.sub,pick,ap,deep,raise,Ty.subst,IdentityDomain.quantify_subst,
    ProducersSyntax.shift_lift]

private theorem project {p q : Data r} (k : OK (bin :: d) (pick p.up q.up (.var 0)))
    (hz : F1.HasKind d z bin) :
    F1.HasType d [.all bin (pick p.up q.up (.var 0)).type] (.var 0) (pick p q z).type := by
  have lookup := F1.HasType.var (i := 0) (g := [.all bin (pick p.up q.up (.var 0)).type])
    rfl (F1.HasKind.all k.kind)
  have out := F1.HasType.inst lookup hz
  change F1.HasType _ _ _ ((pick p.up q.up (.var 0)).type.subst (oneSub z)) at out
  rw [pick_sub,up_inst,up_inst] at out
  exact out

private theorem merge {p q : Data r} (h : OK e p) (k : OK e q) :
    ∃ s, Request r e s ∧ F1.HasType e [s] (.var 0) p.type ∧ F1.HasType e [s] (.var 0) q.type := by
  have mix := pick_kind h.up k.up (show F1.HasKind (bin :: e) (.var 0) bin from .var rfl)
  refine ⟨.all bin (pick p.up q.up (.var 0)).type,
    .all (.arrow h.fr mix.a mix.b mix.c mix.d),?_,?_⟩
  · have hz : F1.HasKind e fst bin := .abs (.abs (.var rfl))
    have cv : raise r fst = fst := by simp only [raise,shift_eq,fst,Ty.rename]; rfl
    refine as_type (project mix hz) h.kind ?_
    simp only [Data.type,pick,deep,cv,row]
    exact .arr (quantify_conv r (.arr (quantify_conv r (.arr (left _ _) (left _ _))) (left _ _)))
      (left _ _)
  · have hz : F1.HasKind e snd bin := .abs (.abs (.var rfl))
    have cv : raise r snd = snd := by simp only [raise,shift_eq,snd,Ty.rename]; rfl
    refine as_type (project mix hz) k.kind ?_
    simp only [Data.type,pick,deep,cv,row]
    exact .arr (quantify_conv r (.arr (quantify_conv r (.arr (right _ _) (right _ _))) (right _ _)))
      (right _ _)

theorem join_rows (fr : F1.FirstContext r) (ha : F1.HasKind (r ++ (r ++ e)) a .star)
    (hb : F1.HasKind (r ++ (r ++ e)) b .star) (hc : F1.HasKind (r ++ e) c .star)
    (hd : F1.HasKind e d .star) (hu : F1.HasKind (r ++ (r ++ e)) u .star)
    (hv : F1.HasKind (r ++ (r ++ e)) v .star) (hw : F1.HasKind (r ++ e) w .star)
    (hx : F1.HasKind e x .star) :
    ∃ p, Request r e p ∧ F1.HasType e [p] (.var 0) (row r a b c d) ∧
      F1.HasType e [p] (.var 0) (row r u v w x) :=
  merge (p := ⟨a,b,c,d⟩) (q := ⟨u,v,w,x⟩) ⟨fr,ha,hb,hc,hd⟩ ⟨fr,hu,hv,hw,hx⟩

end FrontierResearch.Lowering.ProbeRealization
