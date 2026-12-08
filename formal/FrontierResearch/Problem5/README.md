# Reused syntax and the F1 lane

The files Syntax.lean and Omega.lean preserve the raw de Bruijn subject and
constructor-type syntax from TLCA #5 repository commit
512e7fe7ff105e71fcb361ee328d7f988ece6deb. They are included so the restricted
judgment can be checked in a fresh clone. [Pinned MIT-licensed source](https://github.com/mhenglein/TLCA-5-positive-recursive-types/tree/512e7fe7ff105e71fcb361ee328d7f988ece6deb/formal/Problem5)

F1.lean defines the first-order kind grammar. A first-order kind is star or a
curried arrow whose domain is star and whose codomain is first-order. The
kinding rules require those kinds at variables, quantifiers, abstractions,
applications, and beta conversion. Typable also requires every constructor
context kind to be first-order.

Q010.lean is a direct replay of the numeral-family derivation from the source
file formal/Problem5/Work/Q010.lean. It keeps the same iterTy, liftAt, stage,
numeral, conversion, and application structure. The proof is quantified over
m,n : Nat, so m=0 and n=0 are included. The twoTwoK theorem specializes m=n=2.

Conversion is indexed by one constructor context and one kind:
`Conv d k a b` keeps `d` and `k` fixed across symmetry and transitivity.
Congruence checks each operand at its own required kind and extends the context
under a binder. Reflexivity requires `HasKind d a k`. A beta step requires a
well-kinded body, argument, and reduct at that same context and result kind.
`conv_wellKinded` proves both endpoints remain kindable. Q010 supplies these
witnesses explicitly; its only beta steps are the unary constructor calls
`λa. fᵉ a` and `λa. domain → a`. Thus the family replay does not rely on an
unrestricted conversion escape or on an unkindable intermediate. The negative
control `no_unchecked_high_order_beta` rejects the old bad redex with
`higherOrderArgument`, so symmetry and transitivity cannot hide it.

Embedding.lean maps each F1 kinding, conversion, and subject typing derivation
to the unrestricted Fω judgment. `typable_embed` lifts the complete Curry-style
typability predicate. It establishes inclusion of derivations, not the open
Fω-to-F1 collapse conjecture.
