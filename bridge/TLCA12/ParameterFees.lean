import TLCA12.ParameterWide

/-! A low free variable needs only its own sample. Bound arguments are
ready and every variable of order above one still denotes zero.
This lets us discard the operand of an applied high free head. -/
namespace TLCA12.Offset.Pattern.Parameter.Charge
open TLCA12.Cost FomegaCollapse Spine Scheme SpanTest Raw
variable {K V W : List Kind} {i j k : Kind} {s t : KSub K K} {D : List (Ty K)}

def home (K : List Kind) : List (Ty K) :=
  (slots K).map (fun x => sample (Con.var x.2))

theorem home_length (K : List Kind) : (home K).length = K.length := by
  rw [home,List.length_map,slots_length]

def Allowed (s t : KSub K K) (D : List (Ty K)) (u v : KSub V K) :=
  ∀ ⦃i⦄ (x : KVar V i), Link s t D (u x) (v x) ∧
    ((eval (u x) (zeros K) = zero i ∧ (i.order ≤ 1 → sample (v x) ∈ home K)) ∨
      (Ready s t D i (u x) ∧ i.order ≤ 1))

variable {u v : KSub V K}

theorem identity (s t : KSub K K) (D : List (Ty K)) :
    Allowed s t D KSub.identity KSub.identity := by
  intro i x
  exact ⟨(id_inputs s t D x).1, .inl ⟨rfl,fun _ =>
    List.mem_map.mpr ⟨⟨i,x⟩,slots_all _,rfl⟩⟩⟩

theorem Allowed.inputs (h : Allowed s t D u v) : Inputs s t D u v := by
  intro i x
  obtain ⟨p,z|r⟩ := h x
  · exact ⟨p,.inl z.1⟩
  · exact ⟨p,.inr r.1⟩

theorem Allowed.high (h : Allowed s t D u v) (x : KVar V i) (a : ¬ i.order ≤ 1) :
    eval (u x) (zeros K) = zero i :=
  ((h x).2.resolve_right (fun z => a z.2)).1

theorem Allowed.extend (h : Allowed s t D u v) {a b : Con K i} (l : i.order ≤ 1)
    (g : Link s t D a b) (r : Ready s t D i a) :
    Allowed s t D (addArg u a) (addArg v b) := by
  intro j x
  cases x with
  | top => exact ⟨g,.inr ⟨r,l⟩⟩
  | old x => exact h x

def extra : {V : List Kind} → {i : Kind} → Con V i → Nat
  | _, i, .var _ => if i.order ≤ 1 then 0 else 2
  | _, _, _ => 0

theorem extra_le (a : Con V i) : extra a ≤ 2 := by
  cases a <;> simp only [extra] <;> try omega
  split <;> omega

theorem extra_low (a : Con V i) (l : i.order ≤ 1) : extra a = 0 := by
  cases a <;> simp only [extra,ite_eq_left l]

/-- Two units for each home entry, four for any other reference. -/
def Fees (s t : KSub K K) (a : Con V i) (v : KSub V K) (q : Args K j i) :=
  ∃ C E : List (Ty K), C ⊆ home K ∧ 2*C.length + 4*E.length ≤ size a + 1 + extra a ∧
    ∀ ⦃D : List (Ty K)⦄, C ⊆ D → E ⊆ D → ∀ ⦃u : KSub V K⦄, Allowed s t D u v →
      ∀ ⦃p : Args K j i⦄, Args.Match s t D j p q → Ready s t D j (p.run (a.sub u))

end TLCA12.Offset.Pattern.Parameter.Charge
