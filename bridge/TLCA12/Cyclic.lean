import TLCA12.CyclicLeast
import TLCA12.CyclicGain

/-! Same-order sharing for finite diagrams. A small regression test
exercises equality, growth, a letter mismatch, and an unused port. -/
namespace TLCA12.Offset.Cyclic
open Scheme

private def dependent : Alphabet Bool := ⟨fun _ _ => True,fun _ => trivial,fun _ => trivial⟩

private instance : DecidableRel dependent.dep := fun _ _ => isTrue trivial

private def loop (s : List Unit) (a b : List Bool) : Diagram Unit Unit Bool :=
  ⟨fun _ => s,fun _ => (),fun _ => a,fun _ => b⟩

theorem test_loops :
    check dependent (loop [()] [false] [false]) [()] = true ∧
    check dependent (loop [()] [] [false]) [()] = false ∧
    check dependent (loop [()] [false] [true]) [()] = false ∧
    check dependent (loop [] [] [false]) [()] = true := by decide

end TLCA12.Offset.Cyclic
