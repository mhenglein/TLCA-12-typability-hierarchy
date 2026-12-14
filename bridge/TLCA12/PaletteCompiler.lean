import TLCA12.PaletteForward
import TLCA12.PaletteDecode

/-! Comparison networks in rectangular form. Every row is a simultaneous
group of definitions. The same ordinary term transports a solution to
any finite separated target alphabet with the same wiring. -/
namespace TLCA12.Offset.Palette
open FomegaCollapse Scheme Network

variable {C X Y : Type} {D : Alphabet X} {D' : Alphabet Y} {b k n r i : Nat}
  {w : Wiring C b k n} {ts : Fin b → Fin n → Tm}
  {word : C → List X} {target : C → List Y} {todo : List (Site C b)}

theorem finiteProd {A : Type} (first : FiniteGraph A) (second : FiniteGraph C) :
    FiniteGraph (A × C) := by
  obtain ⟨xs,hx,all⟩ := first
  obtain ⟨ys,hy,every⟩ := second
  refine ⟨xs.flatMap (fun x => ys.map (Prod.mk x)),?_,?_⟩
  · clear all
    induction xs with
    | nil => simp
    | cons x xs ih =>
      rw [List.flatMap_cons,List.nodup_append]
      refine ⟨?_,ih (List.nodup_cons.mp hx).2,?_⟩
      · simpa [List.Nodup,List.pairwise_map] using hy
      intro u hu v hv eq
      subst v
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hu
      obtain ⟨z,hz,m⟩ := List.mem_flatMap.mp hv
      obtain ⟨a,_,he⟩ := List.mem_map.mp m
      have eq : z = x := congrArg Prod.fst he
      subst z
      exact (List.nodup_cons.mp hx).1 hz
  · rintro ⟨x,y⟩
    exact List.mem_flatMap.mpr ⟨x,all x,List.mem_map.mpr ⟨y,every y,rfl⟩⟩

theorem finiteSite (b : Nat) (fin : FiniteGraph C) : FiniteGraph (Site C b) :=
  finiteProd ⟨List.finRange b,List.nodup_finRange b,List.mem_finRange⟩ fin

variable [DecidableEq C]

theorem compiler [DecidableEq X] (plan : Plan (deps w) [] todo) (all : ∀ z, z ∈ todo)
    (fin : FiniteGraph C) (sep : ∀ c d, Compatible D (word c) (word d) → c = d)
    (hr : 1 ≤ r) :
    Admits D r word w ts ↔ Ordinary r 1 (program w ts todo) :=
  ⟨encode plan,decode plan all fin sep hr⟩

theorem transport [DecidableEq Y] (fin : FiniteGraph C) (ac : Acyclic (deps w))
    (sep : ∀ c d, Compatible D' (target c) (target d) → c = d)
    (hr : 1 ≤ r) (h : Admits D i word w ts) : Admits D' r target w ts := by
  obtain ⟨todo,plan,all⟩ := schedule (finiteSite b fin) ac
  exact decode plan all fin sep hr (encode plan h)

end TLCA12.Offset.Palette
