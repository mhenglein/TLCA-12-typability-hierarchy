import TLCA12.ParameterTable

/-! Arbitrary choices still give congruent tables. At the four
designated addresses, reading after writing recovers exactly one cell. -/
namespace TLCA12.Offset.Pattern.Parameter.Arity
open FomegaCollapse Scheme SpanTest Mismatch
variable {V W Z K : List Kind} {i j k : Kind} {r n : Nat}

theorem choose_sub (a b : Con V Flag) (f : Four (Ty V)) (s : KSub V W) :
    (choose a b f).sub s = choose (a.sub s) (b.sub s) (fun l m => (f l m).sub s) := rfl

namespace Tag
variable (T : Tag r i j)

theorem test_store (f : Four (Con V (Tri i))) (l m : Bool) (a b c : Con V i) :
    Ext (app3 (T.store f) ((T.pack l).run a) ((T.pack m).run b)
      ((T.pack false).run c)) (app3 (f l m) a b c) := by
  unfold store
  apply Ext.trans (beta3 _ _ _ _)
  rw [choose_sub]
  simp only [Op.sub,app3,app2,x₁,x₂,x₃,Con.sub,give3,give2,wk3_give]
  apply Ext.trans _ (choose_value (fun u v => app3 (f u v) a b c) l m)
  apply choose_ext (T.key _ _) (T.key _ _)
  exact fun _ _ => app3_ext (.refl _) (T.data _ _) (T.data _ _) (T.data _ _)

theorem store_ren (f : Four (Con V (Tri i))) (s : KRen V W) :
    (T.store f).ren s = T.store (fun l m => (f l m).ren s) := by
  simp only [Con.ren_eq_sub,T.store_sub]

theorem extract (a : i.order < r) (l m : Bool) (f : Four (Con V (Tri i))) :
    Ext ((T.grab a l m).run (T.store f)) (f l m) := by
  apply ext3
  rw [wk3_op]
  have w : wk3 i (T.store f) = T.store (fun u v => wk3 i (f u v)) := by
    simp only [wk3,wk2,T.store_ren]
  rw [w]
  apply Ext.trans (beta3 _ _ _ _)
  simp only [x₁,x₂,x₃,Op.sub,Con.sub,wk3_give,give3,give2]
  exact T.test_store _ _ _ _ _ _

end Tag

/-- The phase construction uses only this interface. -/
structure Table (r : Nat) (i j : Kind) where
  get : Bool → Bool → Op r j i
  write : {V : List Kind} → Four (Con V i) → Con V j
  ok : ∀ {V} {f : Four (Con V i)}, (∀ l m, (f l m).Fits r) → (write f).Fits r
  sub : ∀ {V W} (f : Four (Con V i)) (s : KSub V W),
    (write f).sub s = write (fun l m => (f l m).sub s)
  ext : ∀ {V} {f g : Four (Con V i)}, (∀ l m, Ext (f l m) (g l m)) → Ext (write f) (write g)
  law : ∀ {V} (f : Four (Con V i)) (l m : Bool), Ext ((get l m).run (write f)) (f l m)

theorem table (h : 2 ≤ n) : Nonempty (Table (n+1) (U n) (U (n+1))) := by
  match n with
  | 0 | 1 => omega
  | m+2 =>
    obtain ⟨T⟩ := tags (show m+2 ≤ m+2+1 by omega)
    have a : (U (m+1)).order < m+2+1 := by rw [U_order]; omega
    have b : (U (m+2)).order < m+2+1 := by rw [U_order]; omega
    exact ⟨⟨T.grab a,T.store,T.store_ok b,T.store_sub,T.store_ext,
      fun f l k => T.extract a l k f⟩⟩

end TLCA12.Offset.Pattern.Parameter.Arity
