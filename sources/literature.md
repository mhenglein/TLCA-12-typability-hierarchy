# TLCA 12 literature guide

**12 December 2026.** [Xuyang Peng, Theorem 1.1](peng26.md) gives a positive answer. We [checked the theorem](../bridge/README.md) against the original repository predicates. Its key step combines two uses of a variable by choosing a fresh binary operator. Either projection recovers one use. The [1993 occurrence condition](ghr93.md) remains unverified.

The initial search was on 8 December 2026. The status of the problem is recorded separately
from the historical claims of individual papers. The bracketed source keys in
this guide are the exact keys in [`references.bib`](references.bib); access
levels and stable links are indexed in [`README.md`](README.md).

## Exact question and notation

The TLCA page asks whether the typability hierarchy of Girard's Curry-style
system Fomega collapses at F1. Its convention is F0 = F, and Fn admits
constructors of order n. A type has order zero, a constructor of order one is a
function acting on types, and an order n+1 constructor has arguments of order
n. The conjecture is

    M typable in Fomega  implies  M typable in F1

for every pure lambda term M. See the TLCA12 problem entry's statement
paragraph under “Does the typability hierarchy of F-omega collapse on F1?”
(HTML page, accessed 2026-12-08):
https://tlca.di.unito.it/opltlca/opltlcasu19.html

The same page says that Malecki's 1997 proof was incorrect. This is a
historical status statement from the TLCA editorial page. It does not identify
the failed lemma. Peng’s [Appendix A](https://hexagonmath.org/pdf/2612.01358v1#page=23) identifies the disputed claims. Comparing them directly with the full 1997 chapter remains an open historical task.

## Convention crosswalk

The same symbols do not always denote the same level. The convention used by
TLCA12 is `F0 = F`; `Fn` permits constructors of order `n`, so the first
nontrivial constructor level is `F1`. Girard's Appendix A.1 uses the same
finite-arity idea: `F1` adds variables for `p`-ary connectives and abstracts
over them by a `p`-ary type-level lambda.

Rémy's later lecture notes [REMY25] use a different index origin. On printed
page 133, §7.4.1, the base kind `*` has rank 1, `F¹` is System F, and the
first extension above System F is `F²`. Thus Rémy's `F²` is the level called
`F1` in TLCA12. The notes explicitly warn that some authors shift the ranks by
one. [PISTONE15, chapter 2, §2.4.1, pages 51–54] is useful background on the
three object levels of Fomega and cites [URZ97] and [MAL97], but does not claim
to solve TLCA12.

## Girard's definition of F1

Appendix A.1 of GIR86 (printed pages 185–186) is the source definition used for
the first formal model:

1. For each arity p, add variables Omega_p, Omega'_p, and so on for p-ary
   connectives.
2. If Omega_p is a connective variable and tau_1 through tau_p are types, form
   Omega_p(tau_1,...,tau_p).
3. If sigma is a type, form Lambda Omega_p.sigma.
4. Quantifier introduction requires that Omega_p does not occur freely in the
   type of a variable occurring freely in the term.
5. Quantifier elimination substitutes an abstraction connective
   T = lambda alpha_1 ... lambda alpha_p.tau, with pairwise distinct type
   variables, and then performs the formal application reductions.
6. The additional conversion is
   `(ΛΩ_p.t){T} → t[T/Ω_p]` (Girard writes this as conversion `=/`).

Girard's presentation decorates proof terms with connective abstraction and
instantiation. In the raw-term erasure used by TLCA12, these decorations are
erased by `|ΛΩ_p.t| = |t|` and `|t{T}| = |t|`. Therefore both sides of the
additional conversion erase to the same pure lambda term: the substitution
changes the type/connective decoration, not the underlying term. This is the
reason the Q010 family can target the same raw term while its F1 derivation is
reconstructed. The erasure/substitution commuting lemma still has to be proved
in Lean; it must not be assumed for a different Church-style calculus.

This matters for Lean. A first-order fragment must preserve p-ary connective
variables and their legal abstraction/application substitutions. It must not
silently replace this Curry assignment system by a Church-style calculus or by
the typed F1 vertex of a different cube.

Girard also states termination of conversion for these systems and identifies
the functions representable in Fn with the provably total functions of
arithmetic of order n+2, PAn+2. That result is background about strength, not
a collapse theorem about arbitrary raw lambda terms. In particular, a
representability hierarchy does not provide a lower bound on the kind needed
by a particular derivation.

## Type-assignment versus typed-system conventions

BAKEL97, pages 267–303, defines a type-assignment cube using judgements
Gamma |- M : phi for untyped lambda terms. It explicitly distinguishes this
Curry view from Church-style decorated terms. In its dependency-free cube:

- F1 = Base-Rules;
- F2 = F1 union Polymorphism;
- F-prime = F1 union Higher-Order;
- Fomega = F1 union Higher-Order union Polymorphism.

The paper says that F1 corresponds to the Curry type-assignment system, F2 to
the second-order lambda calculus, and Fomega to the higher-order
type-assignment system. This is useful for checking the formal embedding, but
its cube notation must be mapped carefully to Girard's finite-connective
notation before reusing theorem names.

The same paper proves subject reduction and strong normalization for the
type-assignment cube. It also shows that typed/type-assignment erasure behaves
well in the dependency-free systems but fails to preserve all judgements in the
presence of polymorphism and dependencies. Therefore a proof about raw pure
terms cannot infer a result about Church-style derivations by erasure alone.

## Urzyczyn's results

The abstract of URZ97 states three results:

- a strongly normalizable pure term untypable in Fomega;
- nonuniform representation of every partial recursive function in Fomega,
  even when quantification is restricted to constructor variables of level one;
- undecidability of type reconstruction and failure of recursive separation
  from normalization.

These claims do not settle TLCA 12. “Quantification restricted to constructor
variables of level one” concerns the level of quantified variables in the
construction used there. It is not by itself a proof that every term has an
F1 typing, nor does it identify whether a derivation contains higher-order
constructor applications elsewhere.

The earlier TLCA paper URZ93 has the closely related undecidability result and
is useful for separating the reconstruction question from the universal
collapse question.

## Early correspondence and the positive control

Urzyczyn's 29 September 1991 message to the types mailing list gives a
historical positive control. It says that 22K is typable at the lowest
nontrivial Fomega level, with constructors of rank 1, and that no example
separating the levels was known to him at that time:
https://www.seas.upenn.edu/~sweirich/types/archive/1991/msg00054.html

The message dates the 22K observation. The [checked family proof](../research/claims/C001.md) supplies a derivation for this instance and both arbitrary indices.

Ronchi Della Rocca's 10 February 1993 message records a partial result from
Giannini, Honsell, and Ronchi Della Rocca. Under technical constraints on
occurrences of type variables of order greater than 3, a derivation in Fn can
be effectively transformed to a derivation in F3. The message explicitly says
that the constraints are technical and the proof cannot be generalized to all
derivations:
https://www.cis.upenn.edu/~bcpierce/types/archives/1993/msg00026.html

Jakov Kucan's original question [KUC93] calls ordinary System F “F₂”.
In that exchange F₃ is the first extension above System F, the level TLCA
calls F₁. This identifies the intended level. The exact paper rules and
the omitted occurrence conditions still matter for reusing the theorem.
[Kucan's question](https://www.engineering.upenn.edu/~sweirich/types/archive/1993/msg00021.html) · [Restricted lowering issue](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/8)

The #5 repository contains a checked positive control for this project:
Q010's numeral-family derivation:
https://github.com/mhenglein/TLCA-5-positive-recursive-types/blob/512e7fe7ff105e71fcb361ee328d7f988ece6deb/formal/Problem5/Work/Q010.lean

That derivation types the unreduced term (m-bar n-bar) K for all natural m,n.
Its displayed Fomega proof quantifies over constructor variables of kinds star
and star -> star. This is a useful candidate for an F1 formalization. It
extends the historically cited 22K positive control, but it does not establish
the universal collapse.

## Malecki's attempted collapse

MAL97 is the paper named by the TLCA editor. Its abstract says that it
associates equations between kinded constructors to a term, calls the resulting
syntactic restriction the elementary calculus, and uses principal typed terms
to prove collapse of the higher-order typability hierarchy at the second
level. Secondary metadata sometimes renders this as Fomega-one, which must not
be conflated with the TLCA page's F1 notation.

[Peng, Appendix A, pp. 23–24](https://hexagonmath.org/pdf/2612.01358v1#page=23) identifies Proposition 43 and Corollary 44 in the chapter. Equation (24) has a solution with higher kinds. Keeping its syntax and reducing the allowed kinds loses all solutions. Peng’s collapse proof can change the types and the positions of rules. This diagnosis comes from Peng. The remaining [historical audit](../research/questions/Q006.md) is a comparison against the original 1997 text.

## Related inference and hierarchy work

GHR93 gives a syntax-directed presentation of Fomega type inference, introduces
schemes and principal type schemes, reduces inference to a restriction of
higher-order semi-unification, and proves conditional inference undecidable.
It is the natural source for algorithmic obligations in a future collapse proof.
It does not prove the collapse conjecture. The exact technical conditions in its
restricted lowering result remain an explicit follow-up in issue #8; no open
full text was located in the source routes recorded in the [search log](search-log.md).

Giannini and Ronchi Della Rocca's 1988 characterization-of-typings paper is an
earlier source for polymorphic type assignment. Its metadata was checked, but
the article was not read in full.

BAKEL97 provides a full author-hosted comparison of typed and type-assignment
cubes. It is especially relevant to the formal project because it gives a
rule-level definition of the Curry systems and states subject-reduction and
strong-normalization results. It is not a solution to TLCA 12.

## Dated forward-citation audit

On 8 December 2026, an OpenAlex query with `filter=cites:<work-id>` returned
one indexed citing work for [MAL97] (OpenAlex work `W43098297`): [PISTONE15].
The corresponding queries returned 24 works for [GHR93] (`W82985438`) and 31
for [URZ97] (`W2010240397`). The count for [MAL97] is especially useful: the
only indexed forward citation found in that query is an open thesis whose
relevant page treats [URZ97] and [MAL97] as background for Fomega and does not
present a correction or collapse proof. We title-triaged the GHR93 and URZ97
results; this was not a full-text audit of all 55 citing works. OpenAlex counts
are live metadata and may change.

The exact queries and search limits are recorded in
[`search-log.md`](search-log.md). No open full text of [GHR93] was found in the
publisher, Turin, or author-publication routes inspected; its DOI record and
abstract remain the authoritative evidence used here.

## Current status

The [TLCA page](https://tlca.di.unito.it/opltlca/opltlcasu19.html) dates to the 2014 snapshot. It flags the incorrect 1997 argument. Our first search on 8 December 2026 found no later solution. The new [PENG26 proof](peng26.md) answers the Curry-style question by a different method. We checked its [exact conclusion](../bridge/TLCA12.lean) independently.

## Scope of the historical search

1. Obtain and inspect complete URZ97 and MAL97 texts or author-authorized
   copies, then locate exact theorem and counterexample pages.
2. [C259](../research/claims/C259.md) now relates the saturated and curried presentations for pure Curry terms. The operational behavior of decorated proofs is outside that comparison.
3. Use the [checked numeral family](../research/claims/C001.md) as a control for proposed order-two obstructions. It fits F₁ at every constructor substitution and conversion, including the zero cases.
4. Inspect the OpenAlex forward-citation sets for URZ97, MAL97, and GHR93
   beyond their titles, and check Crossref, Semantic Scholar, DBLP, and Google
   Scholar for records missed by OpenAlex.

The [1993 source audit](ghr93.md) gives the exact quantifiers available from the author, the status of the occurrence restriction, and the comparison with issue 4.

## Finite observations and constructor equality

Srivathsan and Walukiewicz give a finite-model separation theorem for simply typed λ-terms modulo βη. A finite model can tell two inequivalent terms apart. TLCA #12 needs a typing derivation in the target calculus, and the curried constructor rules here use β-conversion. The η distinction is visible at open unary inputs. C036 also proves that an injective proper code for closed inputs need not have a definable type-level evaluator. These are separate requirements for any proposed use of a finite model in lowering. [Srivathsan and Walukiewicz, §§2 and 4](https://www.labri.fr/perso/igw/Papers/igw-statman.pdf) · [C036](../research/claims/C036.md)

## Weak-head evaluation used in the self-application test

[KRI07] gives the call-by-name stack machine. Applications suspend their arguments, lambda abstractions consume a pending argument, and variables follow their stored closures. The new Lean proof interprets F₁ types against stacks for the repository’s own raw syntax and proves its loop invariant directly. The paper supplies operational background. [Krivine’s author copy](https://www.irif.fr/~krivine/articles/lazymach.pdf) · [Lean model](../formal/FrontierResearch/Lowering/HeadNormalization.lean)

## Normal forms and the single-redex test

Giannini and Ronchi Della Rocca’s work on stratifying ordinary System F gives prior context for the zero-redex case. In the formulation of TLCA #14, its level one assigns types to precisely the normal forms. This is a restriction on occurrences of proper type variables in System F. Issue 46 counts syntactic redexes in the unannotated term and compares Fω with F₁, the hierarchy of constructor kinds. Its normal-form proof assigns every free and bound variable the System F type ∀X.X. [1991 chapter](https://doi.org/10.1007/3-540-54415-1_39) · [TLCA #14](https://tlca.di.unito.it/opltlca/opltlcasu21.html) · [Checked normal and one-redex terms](../formal/FrontierResearch/Lowering/SingleRedex.lean)

Reference 7 of the 1991 chapter records a separate 1987 Turin report by Giannini, Honsell and Ronchi Della Rocca on strong normalization and failure of System F typing. Małecki’s 1990 chapter also cites the report and studies decidable System F typing for a particular class of terms. The publisher abstract does not identify this class with the normal bodies in #46. The three-step computation there is weak-head evaluation, which can discard an untouched subterm. Its proof of a typing implication separately tracks reductions that recover that subterm. [1987 report citation, reference 7](https://link.springer.com/chapter/10.1007/3-540-54415-1_39#ref-CR7) · [Małecki’s 1990 chapter](https://link.springer.com/chapter/10.1007/BFb0032021) · [Issue 46](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/46)

Wells reduces type checking to typability in Curry-style System F and studies terms where every lambda uses its argument. Section 4 uses a context that constrains the type assigned to a variable. Lemma 4.7 gives a non-erasing variant that simulates K by a typed variable. The full proof of that lemma is omitted from the conference version. For Q048 the missing step is to enforce a suitable declaration even when retyping in F₁. [Wells, LICS 1994, §4](https://people.eecs.berkeley.edu/~necula/Papers/WellsSystemFUndecidable.pdf#page=7) · [Non-erasing hypothesis](../research/questions/Q048.md)

Finite completeness for the simply typed lambda calculus gives models separating inequivalent terms. For Q047 the extra requirement is to express the finite classifier by constructors and transport a Curry typing with its exact subject. [Statman and Dowek](https://arxiv.org/abs/2309.03602) · [Finite-family hypothesis](../research/questions/Q047.md)

The 1994 conference paper *Comparing Cubes*, Liquori’s 1996 thesis, and the 1997 journal paper all identify GHR93 Theorem 2.2.1 as dependency erasure. The occurrence condition for the separate lowering result is still missing. [Conference, thesis and journal locators](ghr93.md#theorem-221-can-be-identified)

### Finite selectors and the limits of the cube comparison

Kamareddine and Wells use a declaration that limits a variable to a finite list of selectors. It types an example outside Fω in their extended cube. For #47 the finite table must instead be constructed from the ordinary Fω rules. The flag that reads the table and the operation that builds a tree node are both closed type constructors. The proof permits an arbitrary source derivation. [KW24, Definitions 8–9 and §4.2](https://arxiv.org/abs/2405.00440) · [Flag construction](../formal/FrontierResearch/Lowering/FlagReader.lean) · [Historical scope](ghr93.md#the-cube-comparison-and-a-second-archive)

## Rebuilding a non-erasing redex

Dudenhefner [DUD24] gives a useful comparison for Q056. Definition 5 on p. 2 permits a beta step when the variable bound by the redex occurs in its body. Lemma 10 on p. 3 recovers the original term at the same type and in the same context from a typing of its reduct. The setting is the Coppo–Dezani intersection type system. Its application rule on p. 2 can demand several separate typings of the same argument. For TLCA #12 one would need a single F₁ declaration that can serve all those uses. The paper links a Coq proof of its own rule. [Workshop paper, pp. 2–3](https://itrs2024.di.unito.it/ITRS24_paper_2.pdf#page=2) · [Coq source at the cited version](https://github.com/uds-psl/coq-library-undecidability/blob/138245ce9172b45d91ec49eda1cc67ef155bc14e/theories/IntersectionTypes/Reductions/SNclosed_to_CD_TYP.v) · [Exact F₁ question](../research/questions/Q056.md)

For the published assignment systems, van Bakel and coauthors give termination for typable terms in Theorem 2.21. In the Lean development the free-variable argument can be read independently of that result. Its input is an explicit finite reduction to a normal form. [Author copy, §2.4](https://www.doc.ic.ac.uk/~svb/Research/Papers/APAL97.pdf#page=19) · [Free-variable theorem](../formal/FrontierResearch/Lowering/RelevantSupport.lean)

Kanazawa [KAN10], p. 4 of the author manuscript, states the simple-type expansion theorem needed for Q058. Each β-step must use its bound variable both at least once and at most once. A sequence of these steps can be reversed without changing the type or the assumptions. Kanazawa attributes the standard fact to Hindley. His environments list exactly the free variables. In this repository a context may also contain unused declarations. The Lean task is to reconstruct the proof under that fixed context and combine it with the Fω normal-form theorem. Allowing duplication is the point at which the compound example needs polymorphism. [Author manuscript, p. 4](https://makotokanazawa.ws.hosei.ac.jp/publications/soacgahrg_jolli.pdf#page=4) · [Published article](https://doi.org/10.1007/s10849-009-9109-6) · [Formal question](../research/questions/Q058.md)

## Incomparable types of the identity

Rémy [REMYSF25], printed p. 69 (§4.4, PDF p. 27), distinguishes the types of the raw identity in Curry-style System F from those available under η-expansion. Alongside U = ∀α.α→α, his inhabited-domain example is ∀β.U→(β→β). Instantiating β at U gives U→(U→U), the concrete asymmetric type used here. Rémy explains comparability in the extended system Fη. TLCA #12 requires the identical raw term. C066 quantifies over every declaration for the identity in the repository's Curry-style Fω calculus. C067 reconstructs its other lookups after one atomic endofunction use. [Author's course notes, printed p. 69](https://pauillac.inria.fr/~remy/mpri/cours-sf.pdf#page=27) · [Shared-declaration theorem](../research/claims/C066.md) · [Reconstruction](../research/claims/C067.md)

The repository now proves single-use expansion at every F₁ result type. The proof recovers a polymorphic argument declaration under each kind generalization. Kanazawa’s statement covers simple types. None of these Lean statements uses GHR93 as a premise. [Single-use theorem](../research/claims/C070.md) · [Historical theorem and source limits](ghr93.md)

## Two-sample observations and Leibniz equality

Robinson’s unification algorithm inspects the first syntactic disagreement and rejects a variable occurring properly inside its proposed value. See §5, step 3 on printed p. 32 and the unification theorem on p. 34. This explains the finite-tree argument used in C107. The Lean proof also normalizes proper Fω substitutions and extracts the factor below binders at its original kind. [Robinson 1965, §5](https://web.stanford.edu/class/linguist289/robinson65.pdf#page=10) · [Binder-aware proof](../research/claims/C107.md)

The Cambridge Advanced Functional Programming notes give the Fω type of Leibniz equality and its identity inhabitant in §1.5, printed p. 24. C110 proves equality reflection for normalizing subjects in the repository’s implicit type assignment system. The notes use explicit type abstractions. [Cambridge course notes](https://www.cl.cam.ac.uk/teaching/1718/L28/04-lambda-notes.pdf#page=6) · [Exact Lean statement](../research/claims/C110.md)

For the closed Leibniz operand in C110, [BAKEL97] Theorem 2.21 states termination for terms in the type-assignment cube. Its proof cites GHR93 Theorem 2.2.1 for erasing dependencies. This identifies a separate theorem of the missing paper. The repository now proves strong normalization for open and closed raw Fω terms directly. It uses reducibility candidates and interprets constructor conversion at all kinds. This discharges the supplied-path premise of C110. [Theorem 2.21, PDF p. 19](https://www.doc.ic.ac.uk/~svb/Research/Papers/APAL97.pdf#page=19) · [Direct Lean proof](../research/claims/C139.md) · [Closed inhabitation result](../research/claims/C140.md)

## Substitution and scopes in the binary construction

[FPT99] Fiore, Plotkin and Turi describe binding signatures and their substitution structure. PDF pp. 4–6 give syntax in context and substitution compatible with the binding operations. This supplies background for the distinction between an intervening binder and a binder internal to a cut subtree. [C118](../research/claims/C118.md) proves the specific extraction criterion directly on the project’s Fω syntax. The finite first-order presentation sought in [Q101](../research/questions/Q101.md) is a separate statement. [Author copy, PDF p. 4](https://www.dcs.ed.ac.uk/home/dt/FiorePlotkinTuri.pdf#page=4) · [Conference record](https://lics.siglog.org/1999/FiorePlotkinTuri-AbstractSyntaxandVa.html)

## Forced type constraints and two bare identity uses

[PISTONE15], Definition 6.2.1, defines how a raw term forces constraints on the variable at a given address in a type scheme. Two constraints conflict if they require that address in the same scheme to have an owner in two disjoint sets. Theorem 6.2.1 states that a term forcing such a pair is not normalizable. Lemma 6.2.1 on printed p. 159 traces the earlier address argument to Małecki's 1990 work. [Definition, printed pp. 160–161](https://perso.ens-lyon.fr/paolo.pistone/thesis.pdf#page=160) · [Theorem, printed p. 162](https://perso.ens-lyon.fr/paolo.pistone/thesis.pdf#page=162)

This suggested a test for Q132, now settled in [C261](../research/claims/C261.md). The repo proves that Fω-typable terms are strongly normalizing. If an unavoidable conflict between two bare identity requests forced a pair of constraints in Pistone's sense, the term could not be Fω-typable. The missing implication must connect *all* possible first-order typings to actual constraint paths on the syntax. Two incompatible requests in a single derivation already occur in a term the repo types in F₁. [Normalization](../research/claims/C139.md) · [Fixed-domain example](../research/claims/C152.md) · [Open comparison](../research/questions/Q134.md)

## Moving a leading lambda across an application

Regnier's first σ-equation moves a binder out of (λx.λy.t) u when y is fresh for u. Accattoli and Kesner state the equation and its freshness condition in §4.1, Figure 3, p. 17. In this project, shifting the operand implements freshness even when u has free variables. The opening theorem then drops the new outer binder to compare raw typability at a smaller size. The literature supplies the operational permutation. The checked typing argument separately accounts for implicit type rules, changes of result, and the shared declaration for x. [Regnier, 1994](https://doi.org/10.1016/0304-3975(94)90012-4) · [Accattoli and Kesner, Figure 3](https://lmcs.episciences.org/847/pdf#page=17) · [C160](../research/claims/C160.md)

## Free heads, normalization and forced declarations

Girard, Lafont and Taylor [GLT89] give the candidate axioms in chapter 6, printed p. 42. Chapter 14, printed p. 114, interprets a universal type by testing each candidate. In our raw-term model, the smallest candidate consists exactly of strongly normalizing terms with a free-head reduct. Substituting such a term into any Fω-typable context preserves strong normalization. A syntactic proof at ∀X.X still needs to recover all uses of a shared declaration. Urzyczyn [URZ97] gives a strongly normalizing term with no Fω typing. [Book, chapter 14](https://people.mpi-sws.org/~dreyer/tor/papers/girard.pdf#page=122) · [Urzyczyn's abstract](https://doi.org/10.1017/S0960129597002302) · [Checked scope](../research/claims/C164.md)

Wells [WEL94], Lemma 4.6, printed pp. 182–183, uses one fixed System F term to force invariant assignments to two variables, including ∀α.α for one and α→α for the other. Dudenhefner [DUD21], Lemma 17, gives a related invariant. Lemma 22 realizes a bottom assumption for typability. Remark 23 explains why that second construction allows other derivations. These are different quantifiers when comparing alternative typings in Q139 and Q144. The direct F₁ transfer of Lemma 17 fails as explained below. [Wells, p. 182](https://people.eecs.berkeley.edu/~necula/Papers/WellsSystemFUndecidable.pdf#page=7) · [Dudenhefner, Lemmas 17 and 22](https://www.ps.uni-saarland.de/Publications/documents/Dudenhefner_2021_SystemF.pdf#page=3)

In F₁ the same term context can use one declaration at different unary constructors. [C252](../research/claims/C252.md) proves this for a normal payload using each variable once. [C253](../research/claims/C253.md) checks all universal binders in a second typing, addressing the restriction on unused quantifiers in [Dudenhefner, Definition 12 and Lemmas 13, 17](https://www.ps.uni-saarland.de/Publications/documents/Dudenhefner_2021_SystemF.pdf#page=3). Adding independently discarded calls on [closed constant functions](../research/claims/C254.md) still permits a typing. These counterexamples concern using the System F context in the stronger calculus. They leave the published System F statements intact.

## Parallel reduction and the free-head test

Takahashi studied parallel reduction in the untyped lambda calculus. The Confluence chapter of *Programming Language Foundations in Agda* gives four rules. Its example develops an identity call inside a duplicating argument. We used those rules to check what counts as one round in C170. The F₁ typing of the original term and the exact head-name test are proved in this repository. [Takahashi, 1995](https://doi.org/10.1006/inco.1995.1057) · [Agda rules and example](https://plfa.github.io/Confluence/) · [C170](../research/claims/C170.md)
