import FrontierResearch.Lowering.ProbeLivePowers

/-! Exact minimum in F₁ when the local receiver requires two
variable-input requests. Its type is fixed, the type of y is free. -/
namespace FrontierResearch.Lowering.ProbeLiveWidths

open Problem5 Problem5.Omega ArrowPrefixes ProbeLiveTwice ProbeLiveTemplate
open OpenObservations ProbeLiveSupport ProbeLivePowers CallDichotomy

/-- Same raw term and same receiver for every list. The payload p
may refer to the entire outer prefix. -/
def Accept (r : List Kind) (a b : Ty) :=
  ∃ p, Has r p ∧ F1.HasType [] [] twice (quantify r (.arr p (result a b)))

/-- A plain closed arrow has a constant domain even when the witness
for its shape contains raw redexes. No fresh input is possible. -/
theorem empty (x : Request) (kp : HasKind [] p .star) (hp : Has [] p)
    (h : HasType [] [p] (.var 0) x.type) : False := by
  obtain ⟨a,b,eq⟩ := hp
  obtain ⟨ds,xs,u,v,_,_,_,_,left,_,out⟩ := ArrowRequests.extract kp eq h x.proper
  have quiet : Ignores (fun _ => True) a := by
    intro s t _
    have l := Rigid.raw_sub eq s
    have r := Rigid.raw_sub eq t
    rw [Shared.closed_omega_sub kp] at l r
    exact (RigidAtoms.conv_arr_parts (l.sym.trans r)).1
  have same := (parts (s := x.kinds) (c := .var x.index) (d := x.output) out).2.1
  exact live x.index (quiet.conv ((fixed quiet _).trans (left.trans same)))

def Common (x y : Request) :=
  ∃ b, F1.HasKind [.star] b .star ∧ Answers b x ∧ Answers b y

theorem common_iff (x y : Request) (hk : F1.FirstKind k) :
    AtWidth k x.type y.type ↔ Common x y := by
  rw [width_iff x.proper y.proper]
  have iff := ProbeLiveTemplate.exact_iff (fun r => r = x ∨ r = y) hk
  constructor
  · rintro ⟨p,kp,hp,l,r⟩
    obtain ⟨b,kb,ans⟩ := iff.mp ⟨p,kp,hp,by
      rintro a (rfl | rfl)
      · exact l
      · exact r⟩
    exact ⟨b,kb,ans _ (.inl rfl),ans _ (.inr rfl)⟩
  · rintro ⟨b,kb,l,r⟩
    obtain ⟨p,kp,hp,ans⟩ := iff.mpr ⟨b,kb,by
      rintro a (rfl | rfl)
      · exact l
      · exact r⟩
    exact ⟨p,kp,hp,ans _ (.inl rfl),ans _ (.inr rfl)⟩

private theorem single (x y : Request) (hk : F1.FirstKind k) :
    Accept [k] x.type y.type ↔ Common x y := by
  constructor
  · rintro ⟨p,hp,h⟩
    exact (common_iff x y hk).mp ⟨p,hp,F1.Embedding.hasType_embed h⟩
  · rintro ⟨b,kb,l,r⟩
    obtain ⟨p,kp,hp,read⟩ := ProbeLiveTemplate.supply hk kb
    have old := realize kp (read _ l) (read _ r)
    have added := VacuousPrefix.add [k] ⟨hk,trivial⟩ old
    rw [VacuousPrefix.wrap,BinderMaps.shift_eq,← ConversionNormal.substVarRename,
      Shared.closed_sub (F1.Boundary.typing_is_proper old)] at added
    exact ⟨p,hp,added⟩

private theorem close (qs : List Kind) (h : Ends a) : Ends (quantify qs a) := by
  induction qs generalizing a with
  | nil => exact h
  | cons k qs ih => exact ih (.all h .refl)

/-- The exact width test for any two requests, including requests
at different positions and under different caller prefixes. -/
theorem criterion (x y : Request) (fr : F1.FirstContext r) :
    Accept r x.type y.type ↔ r ≠ [] ∧ (2 ≤ r.length ∨ Common x y) := by
  cases r with
  | nil =>
    constructor
    · rintro ⟨p,hp,h⟩
      have old := F1.Embedding.hasType_embed h
      exact (empty x (LocalTrace.left (LocalKinding.proper old)) hp (requests old).1).elim
    · intro h; exact (h.1 rfl).elim
  | cons k r =>
    cases r with
    | nil => simp [single x y fr.1]
    | cons j u =>
      have enough : 2 ≤ (k :: j :: u).length := by simp
      exact ⟨fun _ => ⟨by simp,.inl enough⟩,fun _ =>
        wide fr enough x.proper y.proper (close _ (.arrow trivial .refl))
          (close _ (.arrow trivial .refl))⟩

open F1.Q010 (liftAt iterTy)

private def row (kg : F1.HasKind [] g Rigid.unary) (n : Nat) : Request :=
  ⟨[.star],0,iterTy (g.rename Nat.succ) (.var 0) n,⟨inferInstance,trivial⟩,rfl,by
    have h := kind_lift (d := []) kg n
    cases h with
    | all body => cases body with | arr _ out => exact out⟩

theorem powers (kg : F1.HasKind [] g Rigid.unary) (kj : F1.HasKind [] j Rigid.unary)
    (m n : Nat) (fr : F1.FirstContext r) :
    Accept r (liftAt g m) (liftAt j n) ↔ r ≠ [] ∧
      (2 ≤ r.length ∨ Conv (iterTy g (.var 0) m) (iterTy j (.var 0) n)) := by
  have out := criterion (row kg m) (row kj n) fr
  rw [← common_iff _ _ (k := .star) inferInstance] at out
  change Accept r (liftAt g m) (liftAt j n) ↔ r ≠ [] ∧
    (2 ≤ r.length ∨ AtWidth .star (liftAt g m) (liftAt j n)) at out
  rwa [width_iff (kind_lift kg m) (kind_lift kj n),one_iff inferInstance kg kj] at out

/-- For these constructors the minimum is one at equal counts and
two otherwise. The first-order kinds at those positions are arbitrary. -/
theorem minimum (kg : F1.HasKind [] g Rigid.unary)
    (step : ∀ x, ∃ a, Conv (.app g x) (.arr a x))
    (m n : Nat) (fr : F1.FirstContext r) :
    Accept r (liftAt g m) (liftAt g n) ↔ (if m = n then 1 else 2) ≤ r.length := by
  have eq := counts (k := .star) inferInstance kg step m n
  rw [width_iff (kind_lift kg m) (kind_lift kg n),one_iff inferInstance kg kg] at eq
  rw [powers kg kg m n fr,eq,← List.length_pos_iff]
  split <;> omega

end FrontierResearch.Lowering.ProbeLiveWidths
