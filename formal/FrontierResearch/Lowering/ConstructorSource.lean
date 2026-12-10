import FrontierResearch.Lowering.ApplicationResultRead
import FrontierResearch.Lowering.ConstructorForm
import FrontierResearch.Lowering.ArrowRequests
import FrontierResearch.Lowering.RigidAtoms
import FrontierResearch.Lowering.SharedLookupExamples

/-! Read a single list of constructor arguments from the typing of both
sides of a raw application. The input and output of the quantified function
have visible arrow heads. Their four component types can be arbitrary Fω syntax. -/
namespace FrontierResearch.Lowering.ConstructorSource

open Problem5 Problem5.Omega OpenObservations DomainHeads FiniteClients

/-- Reaching an arrow from a universally quantified arrow consumes its whole
prefix once. Both components are substituted with the very same arguments. -/
theorem read_operator (slot : g[i]? = some (quantify ks (.arr dom cod)))
    (op : HasType d g (.var i) (.arr a b)) :
    ∃ vs, Arguments d ks vs ∧ Conv (dom.subst (prefixSub vs)) a ∧
      Conv (cod.subst (prefixSub vs)) b := by
  cases LookupNormalForm.of_hasType op rfl slot with
  | gen _ eq _ => exact (NormalInversion.arrow_not_all eq.sym).elim
  | elim e =>
    obtain ⟨keep,done,vs,split,args,eq⟩ := ArrowRequests.eliminate_arrow
      (ks := ks) (x := dom) (y := cod) .refl e
    rcases keep.eq_nil_or_concat with rfl | ⟨prior,k,last⟩
    · have same : ks = done := by simpa using split
      subst done
      obtain ⟨left,right⟩ := RigidAtoms.conv_arr_parts eq
      exact ⟨vs,args,left,right⟩
    · rw [last,List.concat_eq_append,IdentityDomainClass.quantify_append] at eq
      exact (NormalInversion.arrow_not_all eq.sym).elim

/-- The source type names four possibly unrelated endpoints. The source
derivation forces the same list to fit the input pair and the result pair. -/
theorem recover (src : HasType d [] (F1.Q010.numeral 1)
    (.arr (quantify ks (.arr (.arr l r) (.arr s t))) (.arr (.arr p q) (.arr u v)))) :
    ∃ vs, Arguments d ks vs ∧ Conv (l.subst (prefixSub vs)) p ∧
      Conv (r.subst (prefixSub vs)) q ∧ Conv (s.subst (prefixSub vs)) u ∧
      Conv (t.subst (prefixSub vs)) v := by
  have k := LocalKinding.proper src
  have kf := LocalTrace.left k
  have krest := LocalTrace.right k
  have kx := LocalTrace.left krest
  have kr := LocalTrace.right krest
  have outer := IdentityLookup.body_at_arrow src (by simp) kf krest
  have inner := IdentityLookup.body_at_arrow outer (by simpa using kf) kx kr
  obtain ⟨a,b,op,arg,read⟩ := ApplicationResultRead.at_arrow.mp inner
  obtain ⟨vs,args,dom,cod⟩ := read_operator (ks := ks) (dom := .arr l r) (cod := .arr s t)
    (by rfl) op
  have opened := args.apply (b := .arr (.arr l r) (.arr s t))
    (HasType.var (i := 0) (g := [quantify ks (.arr (.arr l r) (.arr s t))]) rfl kf)
  have koh := LocalKinding.proper opened
  have argOne := (SharedLookup.slot_iff kx (i := 0) (by rfl)).mp arg
  have argAt := HasType.conv argOne dom.sym (LocalTrace.left koh)
  have ⟨eqL,eqR⟩ := RigidAtoms.conv_arr_parts (SharedLookupExamples.arrow_lookup argAt).sym
  have fromCod := HasType.conv (HasType.var (i := 0) (g := [(Ty.arr s t).subst (prefixSub vs)])
    rfl (LocalTrace.right koh)) cod (LocalTrace.right (LocalKinding.proper op))
  have result := SharedLookup.applyUse (LookupNormalForm.of_hasType read rfl rfl) fromCod
  have ⟨eqS,eqT⟩ := RigidAtoms.conv_arr_parts (SharedLookupExamples.arrow_lookup result)
  exact ⟨vs,args,eqL,eqR,eqS,eqT⟩

/-- No factorization needs to be supplied with the closed source proof. The
outer kinds can have arbitrary order, including the kinds in the four endpoints. -/
theorem factor (src : HasType [] [] (F1.Q010.numeral 1)
    (quantify outer (.arr (quantify ks (.arr (.arr l r) (.arr s t))) (.arr (.arr p q) (.arr u v))))) :
    ∃ vs, Arguments outer ks vs ∧ Conv
      (quantify outer (.arr (quantify ks (.arr (.arr l r) (.arr s t))) (.arr (.arr p q) (.arr u v))))
      (quantify outer (ConstructorForm.body ks (.arr l r) (.arr s t) vs)) := by
  obtain ⟨vs,args,eqL,eqR,eqS,eqT⟩ := recover (open_prefix src)
  exact ⟨vs,args,quantify_conv outer (.arr .refl (.arr (.arr eqL.sym eqR.sym) (.arr eqS.sym eqT.sym)))⟩

end FrontierResearch.Lowering.ConstructorSource
