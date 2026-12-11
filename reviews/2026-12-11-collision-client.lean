import FrontierResearch.Lowering.MonomorphicCollision

open FrontierResearch
open FrontierResearch.Problem5
open FrontierResearch.Problem5.Omega
open FrontierResearch.Lowering

#check MonomorphicCollision.source
#check MonomorphicCollision.equal_caller
#check MonomorphicCollision.rejected_caller
#print axioms MonomorphicCollision.source
#print axioms MonomorphicCollision.equal_caller
#print axioms MonomorphicCollision.rejected_caller

example : True := by
  have _ := MonomorphicCollision.source
  have _ := MonomorphicCollision.equal_caller
  have _ := MonomorphicCollision.rejected_caller
  trivial
