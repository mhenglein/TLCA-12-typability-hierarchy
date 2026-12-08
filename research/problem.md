# TLCA Problem 12

Does every pure lambda term with some Curry-style Fω typing also have some F₁ typing? Paweł Urzyczyn submitted the problem in 1993. The TLCA list identifies System F with F₀ and asks about collapse at F₁. [Original statement](https://tlca.di.unito.it/opltlca/opltlcasu19.html)

## Terms and quantifiers

A subject term is a finite, unannotated variable, application, or lambda abstraction. Use the **identical raw term** on both sides. Typability means existence of a well-formed kind context, term context, and result type with a typing derivation. For open terms these declarations may be chosen again in F₁. A proof concerning closed terms alone needs a separate argument to cover open terms.

For every such term `M`, the target is `TypableFω M → TypableF₁ M`. The F₁ derivation may give the term a different type. The converse inclusion follows by interpreting each restricted rule in Fω. Term β-reduction may change which terms admit typings, so typing a reduct alone cannot certify a witness.

## Constructor order

A proper type has kind `★`. For constructor kinds use `ord(★) = 0` and `ord(κ → λ) = max(ord(κ) + 1, ord(λ))`. Thus `★ → ★ → ★` has order one, while `(★ → ★) → ★` has order two. A *kind* describes the arguments and result of a type constructor. The arrow inside a term’s **type** does not determine the order of the **constructor**. The restricted calculus must account for constructor formation, quantification, instantiation and conversion, including intermediate types. The literature track records how these conventions correspond to the published systems.

## What would settle it

A positive answer requires an F₁ derivation for every Fω-typable term. A counterexample requires an Fω typing and a proof that the same term has no F₁ typing under any choices. A particular Fω proof using order two establishes only how that proof works.

The first milestone asks a narrower question about an infinite family. For all natural `m,n`, does the published derivation of the unreduced term `(bar m bar n) K` fit F₁? Here `bar n = λs.λx.sⁿ x` and `K = λx.λy.x`. [Pinned #5 derivation](https://github.com/mhenglein/TLCA-5-positive-recursive-types/blob/512e7fe7ff105e71fcb361ee328d7f988ece6deb/formal/Problem5/Work/Q010.lean) · [Family issue](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/2)
