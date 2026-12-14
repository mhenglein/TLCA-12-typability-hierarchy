import TLCA12.WalkCertLocal

/-! An executable checker. Lines reference earlier facts by absolute
index. The checker computes their endpoint, weight and strictness. -/
namespace TLCA12.Offset.Pattern.WalkCert
variable {V : Type}

abbrev Fork (V : Type) := V × V × V

structure Input (V : Type) where
  forks : List (Fork V)
  asks : List (V × V)

def Input.graph (g : Input V) : Graph V where
  fork x a b := (x,a,b) ∈ g.forks
  ask x y := (x,y) ∈ g.asks

instance (n : Nat) (al : Bool) (x y : Row) (k : Int) : Decidable (Move n al x k y) := by
  unfold Move Pass Single
  infer_instance

def localCheck (g : Input V) (n : Nat) (align : Bool) (f : V → Row) : Bool :=
  (g.asks.all fun (x,y) => decide (Link (f x) 1 (f y))) &&
  (g.forks.all fun (x,a,b) => decide (Move n align (f x) 0 (f a) ∧ Move n align (f x) 0 (f b))) &&
  (g.forks.all fun (x,a,b) => g.forks.all fun (y,c,d) =>
    decide (Project (f x) (f y) (f a) (f c) ∧ Project (f x) (f y) (f b) (f d)))

theorem local_sound {g : Input V} {n : Nat} {align : Bool} {f : V → Row}
    (h : localCheck g n align f = true) : Valid g.graph n align f := by
  simp only [localCheck,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
  exact ⟨fun ⦃x y⦄ a => h.1.1 (x,y) a,
    fun ⦃x a b⦄ e => h.1.2 (x,a,b) e,
    fun ⦃x a b y c d⦄ e u => h.2 (x,a,b) e (y,c,d) u⟩

structure Fact (V : Type) where
  x : V
  k : Int
  y : V
  strict : Bool
  deriving DecidableEq, Repr

def Fact.holds (G : Graph V) (e : Fact V) : Prop :=
  if e.strict then G.Down e.x e.k e.y else G.Link e.x e.k e.y

inductive Op (V : Type) where
  | same (x : V)
  | edge (id : Nat)
  | child (id : Nat) (right : Bool)
  | rev (i : Nat)
  | add (i j : Nat)
  | project (i e f : Nat) (right : Bool)
  deriving Repr

def pick (f : Fork V) (right : Bool) := if right then f.2.2 else f.2.1

def step [DecidableEq V] (g : Input V) (t : Array (Fact V)) : Op V → Option (Fact V)
  | .same x => some ⟨x,0,x,false⟩
  | .edge i => do
    let (x,y) ← g.asks[i]?
    return ⟨x,1,y,false⟩
  | .child i d => do
    let a ← g.forks[i]?
    return ⟨a.1,0,pick a d,true⟩
  | .rev i => do
    let a ← t[i]?
    if a.strict then none else return ⟨a.y,-a.k,a.x,false⟩
  | .add i j => do
    let a ← t[i]?
    let b ← t[j]?
    if a.y = b.x then return ⟨a.x,a.k+b.k,b.y,a.strict || b.strict⟩ else none
  | .project i e f d => do
    let a ← t[i]?
    let u ← g.forks[e]?
    let v ← g.forks[f]?
    if a.strict = false ∧ a.x = u.1 ∧ a.y = v.1 then
      return ⟨pick u d,a.k,pick v d,false⟩
    else none

variable {t : Array (Fact V)} {g : Input V} {a b : Fact V}

def Good (g : Input V) (t : Array (Fact V)) := ∀ a ∈ t, Fact.holds g.graph a

theorem Good.get {i : Nat} (h : Good g t) (e : t[i]? = some a) : Fact.holds g.graph a :=
  h a (Array.mem_of_getElem? e)

private theorem combine (u : Fact.holds g.graph a) (v : Fact.holds g.graph b) (e : a.y = b.x) :
    Fact.holds g.graph ⟨a.x,a.k+b.k,b.y,a.strict || b.strict⟩ := by
  obtain ⟨x,i,y,s⟩ := a
  obtain ⟨z,j,w,r⟩ := b
  change y = z at e
  subst z
  cases s <;> cases r
  · exact Graph.Link.add u v
  · exact Graph.Down.pre u v
  · exact Graph.Down.post u v
  · exact Graph.Down.add u v

private theorem child {u : Fork V} (e : u ∈ g.forks) (d : Bool) :
    Fact.holds g.graph ⟨u.1,0,pick u d,true⟩ := by
  cases d
  · exact Graph.Down.left (G := g.graph) (b := u.2.2) e
  · exact Graph.Down.right (G := g.graph) (a := u.2.1) e

private theorem cancel {u v : Fork V} (l : Fact.holds g.graph a)
    (e : u ∈ g.forks) (f : v ∈ g.forks) (d : Bool)
    (p : a.strict = false ∧ a.x = u.1 ∧ a.y = v.1) :
    Fact.holds g.graph ⟨pick u d,a.k,pick v d,false⟩ := by
  simp only [Fact.holds,p.1,p.2.1,p.2.2,Bool.false_eq_true,↓reduceIte] at l
  cases d
  · exact Graph.Link.left (b := u.2.2) (d := v.2.2) l e f
  · exact Graph.Link.right (a := u.2.1) (c := v.2.1) l e f

variable [DecidableEq V]

theorem step_sound (h : Good g t) {op : Op V} (e : step g t op = some a) :
    Fact.holds g.graph a := by
  cases op with
  | same x =>
    obtain rfl := Option.some.inj e
    exact Graph.Link.same _
  | edge i =>
    cases u : g.asks[i]? with
    | none => simp [step,u] at e
    | some xy =>
      simp [step,u] at e
      subst a
      exact Graph.Link.edge (List.mem_of_getElem? u)
  | child i d =>
    cases u : g.forks[i]? with
    | none => simp [step,u] at e
    | some p =>
      simp [step,u] at e
      subst a
      exact child (List.mem_of_getElem? u) d
  | rev i =>
    cases u : t[i]? with
    | none => simp [step,u] at e
    | some p =>
      have l := h.get u
      cases v : p.strict <;> simp [step,u,v] at e
      subst a
      simp [Fact.holds,v] at l
      exact l.rev
  | add i j =>
    cases u : t[i]? with
    | none => simp [step,u] at e
    | some p =>
      cases v : t[j]? with
      | none => simp [step,u,v] at e
      | some q =>
        by_cases b : p.y = q.x <;> simp [step,u,v,b] at e
        subst a
        exact combine (h.get u) (h.get v) b
  | project i j k d =>
    cases u : t[i]? with
    | none => simp [step,u] at e
    | some p =>
      cases v : g.forks[j]? with
      | none => simp [step,u,v] at e
      | some q =>
        cases w : g.forks[k]? with
        | none => simp [step,u,v,w] at e
        | some z =>
          simp only [step,u,v,w,Option.bind_eq_bind,Option.bind,Option.pure_def] at e
          split at e
          · rename_i b
            obtain rfl := Option.some.inj e
            exact cancel (h.get u) (List.mem_of_getElem? v) (List.mem_of_getElem? w) d b
          · contradiction

def replay (g : Input V) : List (Op V) → Array (Fact V) → Option (Array (Fact V))
  | [],t => some t
  | op :: ops,t =>
    match step g t op with
    | none => none
    | some a => replay g ops (t.push a)

theorem replay_sound (h : Good g t) {ops : List (Op V)} {out : Array (Fact V)}
    (e : replay g ops t = some out) : Good g out := by
  induction ops generalizing t with
  | nil => obtain rfl := Option.some.inj e; exact h
  | cons op ops ih =>
    rw [replay] at e
    split at e
    · contradiction
    · rename_i a p
      apply ih _ e
      intro b g
      rcases Array.mem_push.mp g with u|rfl
      · exact h b u
      · exact step_sound h p

end TLCA12.Offset.Pattern.WalkCert
