# Certifying finite order and the failure of compactness

14 December 2026 · Codex walk certificates · [#306](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/306)
· base [6517d59](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/6517d59a41fcc56c4935db0b30eda6e0943d6ad2)

**Result.** A weighted forest and two difference-constraint tests decide
the least order on finite inputs. A separate checker verifies local labels
and shared walk derivations. On infinite graphs the walk conditions can
hold vacuously while the least order is arbitrarily large or no order
works. For the chains below the exact obstruction to existence at *some*
finite order is growth beyond every fixed-height exponential tower of a
linear function. The exponential chain has least order **two** and the
double-exponential chain has least order **three**. Every finite
fragment works in System F. Each individual variable judgement can
use just three visible arrows.

On rooted levelled networks of these comparisons, check agreement of
path totals at merges and boundedness through each level. When these
hold, the maximum cumulative cost through each level gives one chain
with exactly the same admissible orders. Even on a binary branching
tree, each path can work individually at zero while the network has no
solution at any finite order.

This is a working record. See the [review](../reviews/2026-12-14-walk-certificates.md),
[code and commands](../experiments/walk-certificates/README.md) and
[standalone import](../bridge/TLCA12/WalkCert.lean). The ordinary
proofs here cover the finite producer, its cost and the argument about
computable codes. Lean checks the verifier, the consequences of
acceptance, the infinite growth and prefix criteria, the first- and
second-order bounds, the uniform reduction, the branching theorems
and a separate
total decision procedure combining the verifier with
[PR #305](https://github.com/mhenglein/TLCA-12-typability-hierarchy/pull/305).
That comparison uses the PR's pinned sources in isolation.

## What is being decided

Use [Graph](../bridge/TLCA12/PatternGraph.lean) and
[Solution](../bridge/TLCA12/PatternSolution.lean). All vertices share a
finite kind context. Choose proper types $A_x$ and endosubstitutions
$\sigma,\tau$ fitting order $r$. They commute up to constructor $\beta$
on **all** proper types of the context. A fork $(x,a,b)$ requires
$A_x\equiv A_a\to A_b$. A request $(x,y)$ requires
$A_x\sigma\equiv A_y\tau$. Keep one assignment across all constraints.

A request gives a link of weight one. Close under identities of weight
zero, reversal with negation, composition with addition, and projection
to corresponding children of linked forks at the same weight.
A strict walk uses links and at least one fork-to-child step, costing
zero per such step. A return is a strict walk with equal endpoints.
Write Z for absence of a zero return and S for agreement of positivity
of two returns joined in order by a strict walk. By [C330](../research/claims/C330.md),
on finite graphs the answer at $r$ is $Z\land(r>0\lor S)$.
Necessity holds without finiteness.

## What the certificate says

* **Zero** gives labels proving Z and S.
* **One** gives labels proving Z and two oppositely signed returns with
  a strict walk from the first base to the second.
* **None** gives a strict return of weight zero.

A negative proof is a directed acyclic graph of rule applications. Number
lines from zero. Each references only earlier facts, so replay terminates.
Reversal and projection require a link. Project the same side and check
both parent endpoints. A concatenation must match at its middle vertex.
Its weight is the sum and its strictness the disjunction. The checker
computes all these data. [Replay](../bridge/TLCA12/WalkCertReplay.lean)
proves the invariant by induction.

For positive evidence let $n$ be the number of vertices. Each vertex $x$
has a class $C(x)$ and integer offset $p_x$. A class may be loose. Check
that each request stays in one class and, when precise, $p_y-p_x=1$.
For all forks in the same class, require the same child class on each
side. If that child class is precise, the parent class must be precise
and $p_a-p_x$ must agree on that side across all those forks. Comparison
against just the first fork suffices. Thus every link stays in one class
and has weight $p_y-p_x$ whenever precise, by induction on its derivation.
The checker need not prove the partition minimal.

Each class has a natural rank, a sign $s=\pm1$ on cyclic components,
and an integer potential $h$. Each fork step $x\to a$ must decrease
rank or preserve it. In the latter case require precise classes,
the same nonzero sign, and

$$
 n s (p_x-p_a) + h_{C(x)} - h_{C(a)} > 0 .
$$

For a strict walk from $x$ to $y$ of weight $i$ at constant rank, summing
gives the same strict inequality with $p_x+i-p_y$ and the two endpoint
potentials. Every intervening link contributes zero. Thus a return has
the recorded sign. For S, pass an additional set of signs from parent
to child by inclusion. At both ends of every equal-rank step it must
be the singleton of the recorded sign. Two branches may lead to opposite
signs if neither return reaches the other. This proves soundness. See
[local inequalities](../bridge/TLCA12/WalkCertLocal.lean) and
[all orders](../bridge/TLCA12/WalkCertCheck.lean). Lean uses a direction
bit even on inactive classes. Its test for opposed returns compares
positivity under Z.

## Producing the evidence

The following proves termination and completeness of the algorithm in
[solve.py](../experiments/walk-certificates/solve.py). Input vertices
are enumerated explicitly. There may be repeated entries, many forks at
one vertex, disconnected vertices, loops, or no vertices.

**Reversible links.** Begin with singleton classes. Retain one fork per
class when available. Queue all requests and the two projections from
each extra initial fork against the retained one using identity on the
parent. A queue item is an actual link with a proof. For each item,
find the two representatives with proofs from the endpoints. Reverse
the first proof and concatenate to obtain a representative link.

* If the representatives differ, join the smaller tree to the larger.
  If both had forks, use the resulting tree path between their parents
  to enqueue both projections. Retain one of these forks.
* Otherwise keep any nonzero discrepancy as a witnessed self-link.
  Defer propagation until the partition is final.

There are at most $n-1$ successful joins for $n>0$. Each creates at most
two queue items. When the queue empties, define $p_x$ by the actual path
from its representative to $x$. Transport discrepancies to final roots
by conjugation. Mark each reached class loose once. Project its period
against the retained fork itself on both sides and transport to child roots.
This second queue also terminates. Every loose class now has an actual
nonzero self-link. No claim that every integer occurs is needed.

Here is why discarding other forks is safe. Every processed edge has
endpoints in the same final class. In a precise class it agrees with
the final offset difference, since a discrepancy would have marked that
class and a union just translates offsets in each old class. For any
final parent class the comparisons between its original forks form a
connected tree, by joining the two retained forks at each union. Along
this tree the projected children on each side were equated, so the
corresponding child class is unique. If precise, the parent is precise
by period propagation. Hence along each comparison the two offset
differences at the children and parents agree. They agree transitively
throughout the class. This proves the local projection checks,
including on discarded forks.

**Strict walks.** Per retained fork, keep two arcs between representatives.
Lift an arc by going to the parent along tree links, descending once,
then going from the child to its representative. Its actual weight is
$w=p_x-p_a$. All original forks induce the same child classes, and their
weights agree whenever the child is precise. Give strongly connected
components decreasing ranks in topological order. Components without
internal edges require no sign. In a cyclic component run the following
test for each $s\in\{1,-1\}$ on its internal arcs.

Start all distances at zero. At each round take the smaller of the old
value and all incoming old values plus $nsw-1$. This computes minimum
cost among paths from any starting vertex with at most that many edges.
If stable, the distances are the required potentials. If still changing
at round $k$ for $k$ vertices in this component, backtrack an improving
path. It uses exactly $k$ edges. Erasing any repeated-vertex segment would
give a shorter path and must increase cost. Thus the first repetition
gives a simple cycle with negative transformed cost. Its original weight
$W$ satisfies $nsW<\text{length}\le n$, hence $sW\le0$ by integrality.
Both signs cannot pass on a component containing a cycle, by summing
the strict inequalities around it. If the component contains a loose
class, propagation makes every vertex in it loose.

Zero weight immediately certifies impossibility. Otherwise, in a loose
component take a found cycle and the nonzero period at its root. Orient
the period against the cycle. Repeat each by the absolute weight of the
other, obtaining a strict zero return. In a precise component where both
tests fail, let the two cycles weigh $P>0$ and $Q<0$. Join their bases
in both directions by simple paths of combined weight $B$. The round trip
including $\max(1,B+1)$ copies of the negative cycle weighs $D<0$.
For coincident bases the negative cycle alone works. Concatenate $-D$
copies of the positive cycle and $P$ of the negative trip. This gives
the required zero, using binary doubling in the proof.

In every remaining cyclic component exactly one sign passes. The failed
test supplies a cycle of the passing sign. Propagate these signs from
the chosen bases along all arcs. If a cycle base receives the other sign,
two chosen cycles and a path between them certify least order one.
Otherwise every cyclic component receives just its own sign everywhere,
since any other sign would reach its chosen base. This supplies all
order-zero labels. Every outcome has checkable evidence, proving
completeness by construction.

### Cost and a reason to share proofs

Let $m$ count listed requests and forks, $N=n+1$ and $L=\log_2(n+2)$.
Assume constant-time indexed access, integer operations and dictionary
operations for this count. Union by size bounds tree depths by $\log_2 n$
for $n>0$. The two queues, including proof production, cost
$O((n+m)L)$. The quotient has at most $2n$ arcs, so the two synchronous
tests together take $O(N^2)$ operations. Two graph traversals find the
components and two more propagate signs. Recovering connecting paths
costs linear time. The retained proof is sorted by line number on export.
Its sorting cost fits in $O(N^2)$. Total producer cost is
$O((n+m)L+N^2)$, with the usual expected cost qualification for Python
hash tables. Arrays indexed by vertices give the corresponding abstract
RAM bound, including a Boolean array to mark live instructions and a
linear scan to renumber them. The separate Python checker costs
$O(m+NL)$ on produced evidence. The Lean checker compares fork pairs
and uses list indexing. These operation counts concern the forest
implementation.

For bit costs, view each successful union as adding the *original queued
edge* to an auxiliary undirected forest. Its simple path weights give
exactly the representative offsets, by induction on unions. If $W$ is
the sum of the absolute forest-edge weights, the next such edge is a
request, a zero, or a projection of an earlier forest path. Thus
$W'\le W+\max(1,W)$ and $W\le 2^{n}$ suffices. Intermediate representative
links, discrepancies and transported periods are bounded by a constant
times $1+W$. Potentials involve at most $n$ transformed edges. The
multiplicities and intermediate weights in the zero constructions are
polynomial in $N(1+W)$, hence all these integers have $O(N)$ bits.
Schoolbook arithmetic, including addressing, gives the conservative
bit bound $O(((n+m)L+N^2)(N+\log(m+2))^2)$ in a random-access model.
A separate pattern compiler interns the nodes of explicit finite trees.
The count treats isolated vertices as part of the explicit input.

Positive labels use $O(N^2)$ bits. Of all generated instructions, only
$O(NL)$ need survive. Each union edge, chosen period or final lifted
arc uses a constant number of tree lookups of length $O(L)$, direct
projections and references to previous proofs. At most $O(N)$ such
events matter, and repetitions need only $O(N)$ more instructions.
Dead queue entries cannot be dependencies except through a retained
edge or period. Serialized proof indices and input references thus cost
$O(NL\log(n+m+2))$ bits. These are bounds on *generated* evidence.
An arbitrary $t$-line proof may double at every step, with $O(t)$-bit
weights. Resource exhaustion is inconclusive.

The doubling example in [#304](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/304)
shows why width and sharing matter. Request $x_0\to y_0$, use forks
$x_i=(x_{i+1},m_i)$ and $y_i=(m_i,y_{i+1})$ for $0\le i<k$, then
$y_k=(x_k,x_k)$. Projection and addition force link weights $2^i$ from
$x_i$ to $y_i$. The level classes have offsets $0,2^i,2^{i-1}$ for
$x_i,y_i,m_{i-1}$, omitting the third at zero. Decreasing ranks, zero
potentials, positive sign at the last level and only that level marked
positive give a zero-order certificate. The final return requires
precision there and therefore at every ancestor. For each $i>0$ the
forced difference $2^i$ requires at least one of $x_i,y_i$ to have
offset magnitude at least $2^{i-1}$. These pairs are disjoint. So the
explicit offset format really needs $\Omega(k^2)$ total bits.

Add the self-request at $y_k$, $k>0$. The last return
of weight $2^k$ followed by that many inverse self-requests has weight
zero. Any proof
of a strict return then needs a link of magnitude at least $2^{k-1}$.
Indeed all links stay at one level, with the stated precise offsets below
the last. With smaller intermediate weights, induction keeps the three
final vertices separate. Projecting distinct penultimate parents would
need the forbidden weight, and self-projection at the last level gives
only a self-link. All child steps would then strictly descend in a ranking
which splits $y_k$ above $x_k$, impossible on a return. Since link
magnitude is bounded by the number of request leaves in an expanded
derivation, trees can require exponentially many leaves. This lower
bound concerns the specified rules, without a primitive repetition rule.

### Typing and a total executable check

[Compilation](../bridge/TLCA12/WalkCertForms.lean) preserves both graph
relations on shared subexpressions, including repetitions. [C331](../research/claims/C331.md)
then gives the existential classification of a list, one variable use,
or the collected variable use of a nonempty list. For a single bare
endpoint the equivalence allows a new filling. It does not license
converting separate bare variable tests into simultaneous equations.
The empty list works already at zero.

The optional [comparison](../experiments/walk-certificates/Compare.lean)
imports the decision proof in #305 at
[5c08f56](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/5c08f56125558d4cff5a9e28a8d253d1cbfe1822).
The function decideAt returns the certified answer on success and runs
the total finite algorithm otherwise. Its correctness holds for every
optional certificate. On explicit lists, equality on names suffices.
This gives a Lean-checked fallback independent of the Python producer.
The standalone import needs only the local verifier.

## Where finite tests fail

Let $T(U)=U\to U$ and let $D:\mathbb N\to\mathbb N$ be arbitrary,
allowing zeros. Set $H(n)=\sum_{j<n} D(j)$ and
$E_0(x)=x,\ E_{q+1}(x)=2^{E_q(x)}$. The infinite family is

$$
 X_n\sigma \equiv T^{D(n)}(X_{n+1}\tau)\qquad(n\ge0).
$$

Define $B_q$ by the existence of naturals $a,b$ with
$H(n)\le E_q(a+bn)$ for all $n$. Every type here is finite. Neither
the family of types nor their heights must be uniformly bounded.

The [graph](../bridge/TLCA12/WalkCertRay.lean) has vertices $(n,k)$,
forks from $(n,k+1)$ to two copies of $(n,k)$, and requests from
$(n,0)$ to $(n+1,D(n))$. Unused auxiliary vertices can always be filled
by iteration of $T$. This countable graph has bounded incidence. The
integer $H(n)-k$ is constant along links and increases at every strict
step. Thus there are no returns at all. The following two stronger
tests also always pass.

* For requests with indices below $N$, take both actions to be identities
  and $X_n=T^{H(N)-H(n)} I$, using truncated subtraction and
  $I=\forall X:\star.X$. This satisfies **all** forks, including those
  beyond $N$. It covers every finite subset of requests.
* At independent power coordinates $(i,j)$ keep all fork equations and
  require the value at $(i+1,j)$ on the left to equal the value at
  $(i,j+1)$ on the right. Assign vertex $(n,k)$ the closed type
  $T^{k+H(n+i)-H(n)} I$. This works for all vertices and coordinates
  simultaneously. The [grid](../bridge/TLCA12/WalkCertWindow.lean)
  omits the demand that two fixed substitutions produce these values.

### The exact growth obstruction

At order $r$, [necessity](../bridge/TLCA12/WalkCertGrowth.lean) gives $B_r$.
Use Peng's spine value $v$, invariant under conversion, with
$v(A\to B)=1+v(B)$. Commuting the powers through each comparison yields

$$
 v(X_0\sigma^n)=H(n)+v(X_n\tau^n).
$$

The same induction works with any number of extra $\sigma$ steps.
Unnormalized height of $X_0\sigma^n$ grows at most linearly, by the
finite maximum height of the images in the context. Peng's
*value_le_tower* gives $B_r$. The sequence $D(n)=E_n(n^2)$ eventually
exceeds every such bound even at argument $n+1$. It therefore fails at
every finite order.

Conversely $B_0$ suffices at zero. In a one-variable context set
$\sigma(\alpha)=T^b\alpha$, $\tau=\mathrm{id}$ and
$X_n=T^{a+bn-H(n)}\alpha$. In general [keep the surplus](../bridge/TLCA12/WalkCertReserve.lean).
If $A_n\sigma\equiv T^{g_n} A_{n+1}$ and $g_n\ge D(n)$, put
$c_0=0,\ c_{n+1}=c_n+g_n-D(n)$ and $X_n=T^{c_n} A_n$.

For $q\ge1$, $B_q$ suffices at order $q+1$. Put
$\kappa_0=\star,\ \kappa_{j+1}=\kappa_j\to\kappa_j$.
Let $Z_1$ be duplication $T$ and $Z_{j+1}$ the squaring functional on
$\kappa_j$ for $j\ge1$. Write $Q_m f$ for the result of squaring
$f$ exactly $m$ times. Set $p_n=Q_{a+bn} Z_q$. Applying $p_n$ to
$Z_{q-1},\ldots,Z_1$ in order gives the $E_q(a+bn)$-fold iterate of
$T$ on a proper argument. This follows by [repeated squaring](../bridge/TLCA12/WalkCertSquare.lean),
using $E_j(2^m)=E_{j+1}(m)$ at each drop of kind.

Use just one parameter $F:\kappa_q\to\star$, $A_n=F p_n$ and

$$
 F\sigma=\lambda p:\kappa_q.\,(Q_b p)\ Z_{q-1}\cdots Z_1\ (F(Q_b p)).
$$

The intermediate list is empty for $q=1$. The closed state advances
to $p_{n+1}$ and supplies $g_n=E_q(a+b(n+1))\ge D(n)$. The other
action is identity, hence commutation holds even on proper types of
unrestricted internal order. This proves the [equivalence](../bridge/TLCA12/WalkCertTower.lean)

$$
 \exists r\ \mathrm{Solution}(r)\quad\Longleftrightarrow\quad
 \exists q\ B_q .
$$

For $D(n)=E_{q+1}(n)$ the cumulative sum up to $n$ exclusive is at
most $E_{q+1}(n)$ since the latter at least doubles per step. This
sequence violates $B_q$ by Peng's tower separation. Thus its least order
is [either $q+1$ or $q+2$](../bridge/TLCA12/WalkCertLevels.lean).
In particular solvable chains have unbounded least order.

### The first-order boundary

Orders zero and one have exactly the same test $B_0$ on these chains.
The key improvement over the general bound is that there is **no final
substitution** after $\sigma^n$. In Peng's spine semantics proper types
denote naturals. Arrows take successor on the right and quantifiers bind
zero. Let $\rho_n$ interpret each context parameter by its $n$th iterate
under the zero assignment.

Lift a relation at proper kind to function kinds by preservation of
related arguments. The [ternary probe](../bridge/TLCA12/WalkCertResponse.lean)
at proper kind is $x=y\lor x=z$. It is preserved by zero and successor,
so all constructors preserve it by induction. Zero, zero and any
assignment are related. For a parameter of order at most one, all
arguments are proper. Feed any tuples $a,b,a$. If the first two
responses differ, the first equals the third, under **any** assignment.
When the function is nonconstant, such a $b$ exists for every $a$.
Consequently a nonconstant response at time $i$ is identical at every
later time, offsets included.

Choose $i$ after a first nonconstant response for every parameter ever
showing one, possible by finiteness. All remaining responses are constant
functions at both $i$ and $i+1$. Bound their new values by $d$. Lift
$x\le y+d$ in the same way. Identical stabilized responses preserve it
by self-relatedness under zero, and constant responses preserve it by
the choice of $d$. Thus for **every** proper $A$,
$v(A\sigma^{i+1})\le v(A\sigma^i)+d$. Apply this to $A=X_0\sigma^n$
to get a linear bound on the tail, and use monotonicity of $H$.
This proves [one_iff and least_two](../bridge/TLCA12/WalkCertOne.lean).
The chain $D(n)=2^n$ has least order exactly two.

### One finite witness and a prefix test

On any graph with a natural grading $g$ constant across each fork and
increasing by one per request, absorb $\tau$ into the filling. Replace
$A_x$ by $A_x\tau^{g(x)}$. Commutation and $g(y)=g(x)+1$ turn a
request into $A'_x\sigma\equiv A'_y$. Orders are preserved. The converse
takes $\tau$ to be identity. For the ray take $g(n,k)=n$.

Hence at **each** fixed $r$ there is an exact [prefix criterion](../bridge/TLCA12/WalkCertPrefix.lean).
There must exist a single finite kind context, a proper $A$ and an
endomorphism $\sigma$, all fitting $r$, such that for every $n$

$$
 \mathrm{nf}(A\sigma^n)= T^{H(n)} B_n
$$

for some type $B_n$. Necessity follows by iteration starting at $X'_0$,
since normalization commutes with constructing an arrow. Conversely
the residuals fit $r$ by preservation under substitution and normalization
and by stripping arrows. Apply $\sigma$ to the $n$th equality up to
conversion and use the $(n+1)$st. Cancel the common $H(n)$ layers by
injectivity of arrows in normal forms. The residuals therefore solve
all the equations at once. Each individual test can simply strip
identical left and right subtrees, rejecting a mismatch or a missing
arrow. A large right spine alone would not meet this test.

### Effective inputs

For syntactic codes for unary **primitive-recursive** $D$, solvability
is $\Sigma^0_2$-complete under computable many-one reductions, for each
fixed $r$ and also when asking for *some* finite order. The same holds
for both families of simultaneous judgements below. This statement
about codes is an ordinary deduction. Lean proves the prefix equivalence
and the [uniform reduction](../bridge/TLCA12/WalkCertReduction.lean)
for an arbitrary Boolean matrix.

For membership, quantify over codes of the three finite objects above,
including $r$ in the code if necessary. Kind and order checks are
decidable. Evaluation of a well-formed primitive-recursive code is total
computable, as are finite substitution, constructor normalization and the
prefix test for a given $n$. Malformed codes can simply fail. This gives
one existential number followed by a universal number with a computable
matrix. No code for an infinite filling is required.

For hardness take $\exists k\,\forall j\,R(i,k,j)$ where $R$ is
primitive recursive and $i$ the input. This suffices for arbitrary
$\Sigma^0_2$ sets. For a total computable matrix, pair the test input
with a time bound and test for absence of a rejecting computation within
that bound. The bounded simulation is primitive recursive by iteration
of a single coded machine step. See the [arithmetical hierarchy](https://www.cs.cmu.edu/~15455/pdf/arithmetical-review.pdf#page=3)
for the quantifier convention.

Start at candidate zero. At stage $n$, keep the current candidate if
it passes every test through $n$ and emit $D(n)=1$. Otherwise advance
by one and emit $D(n)=E_n(n^2)$. This is a uniform primitive recursion,
including the varying-height tower, so one can mechanically output the
code with $i$ fixed. If there is a witness, the candidate never exceeds the
least witness, so it eventually stops changing. Then $H$ is bounded linearly, giving
order zero. If *any* finite order works, its growth bound rules out
all sufficiently late failures, so the final candidate passes every
test. This reduction only produces instances solving at zero or failing
at every order. It makes no claim about indices of arbitrary partial
programs or the complexity of general infinite graphs.

## Simultaneous type judgements

In [the direct presentation](../bridge/TLCA12/WalkCertRay.lean), use
the same finite kind context, the same $X_n$ and the same commuting
substitutions for the entire family of judgements

$$
 z:T(X_n)\sigma \ \vdash_r\ z:T^{D(n)+1}(X_{n+1})\tau .
$$

Both roots are arrows, even if $D(n)=0$. Variable inversion at arrows
gives the desired comparison on domains. Conversely the comparison gives
the conversion at both children of the outer arrow. All witnesses and
the order are unchanged.

There is a [size-three version](../bridge/TLCA12/WalkCertEncode.lean)
for *every* graph, using the common-target idea in [#304](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/304).
Introduce names $s_x,d_x,p_x$ per vertex. For a request use the pair
$(s_x,s_y)$, for every vertex $(s_x,d_x)$, and for each fork
$(s_a\to s_b,d_x)$. Convert each pair $(L,R)$ at $x$ into

$$
 z:(L\to p_x)\sigma\ \vdash_r\ z:(R\to p_x)\tau ,
$$

reading all names through one shared filling. A graph solution gives
$s_x=A_x\tau$, $d_x=A_x\sigma$ and $p_x=I$. Commutation supplies
the common target. Conversely inversion gives $L\sigma\equiv R\tau$
in every pair. Take $A'_x=s_x\sigma$. The two pairs ending at $d_x$
force the fork. Applying $\sigma$ to the request comparison and
commuting on $s_y$ gives $A'_x\sigma\equiv A'_y\tau$. No new kind
parameter is needed. Only the padding comparison is discarded.

The number of visible arrows **summed over both patterns** is at most
three per judgement. With at most two and both roots exposed, all four
children must be holes. A constant closed filling and identity actions
solve **every** such family simultaneously at zero. Thus three is sharp
with the exposed-root requirement. In the graph presentation of the ray
each vertex also has bounded incidence, independently of $D$. Every
finite subfamily uses requests below some $N$ and is covered by the
closed solution above. This is a failure of compactness even for small,
locally finite simultaneous tests.

## A class admitting an exact height test

Suppose vertices carry pairs of natural numbers $(l_x,r_x)$, constant
at both children of each fork and changing by $(-1,+1)$ on requests.
No uniform bound on the pairs or finiteness of the graph is assumed.
Then [at every order](../bridge/TLCA12/WalkCertGrade.lean) solvability
is equivalent to existence of a natural height constant on links and
strictly decreasing to both children of every fork.

Given a solution, normalize $A_x\sigma^{l_x}\tau^{r_x}$. By commutation
the results agree across requests. They still form arrows across forks.
By induction, including arrow injectivity for projection, results agree
across all links. Take the ordinary height of these finite types.

Conversely, even without a grading, read a closed tree at each vertex.
If no linked vertex has a fork, use $I$. Otherwise use an arrow with
the trees read from any such fork. Existence follows by induction on
height. Two choices at linked vertices have linked corresponding
children by projection. Induction on the first reading therefore gives
equal trees. These readings with identity substitutions work already
at zero. An infinite unshifted chain of forks illustrates exactly the
missing local descent condition. The shifted rays have no such pair
of grades, since the first coordinate would decrease forever.

## A sharper second-order estimate

The following proof refines the general growth bound by one level at
order two. Lean verifies [the estimate and its consequences](../bridge/TLCA12/WalkCertTwo.lean).
For a fixed proper
$A$ and endosubstitution $\sigma$ in a finite context of order at most
two, set $v_n=v(A\sigma^n)$, with no final substitution. Then
$v_n\le 2^{a+bn}$ for some natural $a,b$. In particular $B_1$ is
necessary and sufficient at order two on the rays, and $D(n)=E_2(n)$
has least order three.

**Profiles.** Erase to the simply typed lambda calculus with ground
constants zero and successor. The spine interpretation ignores arrow
domains, applies successor to codomains and interprets a universal
binder by feeding the bound variable its typed zero. Typed zeros return
ground zero after all arguments. This erasure preserves evaluation by
induction. Work with denotations of closed terms of the erased language.
They include every numeral and all typed zeros and are closed under
application. In higher-type relations quantify only over such denotations.
The fundamental lemma follows by structural induction, since substituting
closed representatives gives a closed representative of every result.

Each first-order closed function is constant or a projection plus a
natural offset. Indeed apply it to fresh ground names and normalize.
Only a string of successors over zero or one name can result. A ground
argument counts as a constant of arity zero. For a parameter of order
at most two, fix the shape of each argument, either constant or a
specified projection. There are finitely many such profiles. Write
$p_i$ for the projection offsets and $z_j$ for the constant values.

At time $t$ interpret the parameter by $\rho_t$ as above. At each
profile its value is

$$
 c+\sum_i a_i p_i + Z ,
 \qquad Z=0\quad\text{or}\quad Z=z_j
$$

with natural coefficients depending only on time, parameter and profile.
To see this, normalize its application to fresh names of argument
kinds. The ground normal form is zero, successor of a subterm, or an
argument name applied to ground subterms. Follow the selected child
at each projection, adding its offset. A constant ends the path.
This also proves that the optional terminal and coefficients can be
read off as functions of the independent inputs.

**Freezing.** If a profile ever has a terminal $z_j$, its whole response
there is fixed at every later time. Fix an arbitrary input of that
profile. Use the ternary probe on the term denoting the parameter
after $t$ substitutions, with environments zero, zero and an arbitrary
later iterate at zero. Use that input in places one and three. In place
two change only $z_j$. Projection functions with equal offsets preserve
the probe and the constants are related. The first two outputs differ
so the third must equal the first. This works for every input and
the third environment gives exactly the future response.

Choose a time after all profiles that ever acquire a terminal have done
so. Among later times pick $i<j$ where all other profiles have identical
supports of their coefficients at the two times, by finiteness. Choose
natural $C\ge1$ so each such coefficient at time $j$ is at most $C$ times
the corresponding one at $i$, and $d\ge0$ bounding the intercepts at
$j$ for all these profiles.

**A four-place relation.** Relate ground values $(u,u',v,v')$ when
$u\le Cv+d$, $u'\le Cv'+d$ and

$$
 (u=u'\land v=v') \quad\lor\quad (u=v\land u'=v').
$$

Call the two alternatives horizontal and vertical. The relation is
preserved by adding a common natural, hence by zero and successor.
Lift it through function kinds by preservation of related arguments.

A related quadruple $(f,f',g,g')$ of first-order functions consists
either of four constants with related values or of four identical
projections with identical offsets. Feed arbitrary tuples $(a,b,a,b)$
coordinatewise. If $f(a)\ne g(a)$ for some $a$, the horizontal case
forces $f',g'$ to be distinct constants for every $b$. Now the same
case forces $f,g$ constant too. The symmetric argument applies if
$f'(b)\ne g'(b)$. Otherwise $f=g$ and $f'=g'$. If $f(a)\ne f'(a)$,
feed $(a,a,b,b)$ for every sufficiently large componentwise $b$.
The inequalities hold, and verticality forces both functions to be
constant on this entire tail, impossible for a projection. Thus either
all are constant or all are the same projection with offset.

It follows that $(\rho_j,\rho_j,\rho_i,\rho_i)$ is related. For each
parameter its related arguments have the same profile and projection
offsets. With no terminal, the outputs are horizontal and satisfy the
bounds by choice of $C,d$. With a terminal, the frozen expression adds
one common natural to a related quadruple of terminal values. Apply the
fundamental lemma to $A\sigma^n$ to get

$$
 v_{n+j}\le C v_{n+i}+d.
$$

Choose $2^a$ bounding $1+v_k$ for $k<j$ and $2^b\ge C+d+1$. Strong
induction now gives $1+v_k\le 2^{a+bk}$, since $i<j$. Apply this
at $A=X_0$ and use the spine identity. Sufficiency is the already
verified $q=1$ construction. The lower bound for the double exponential
uses the same tower separation with $q=1$.

### How the checked argument avoids erasure

Lean proves the same bound directly in Peng's semantics. A
[family of evaluations](../bridge/TLCA12/WalkCertFamily.lean) is related
at ground kind by any predicate on vectors closed under the zero vector
and adding one. The usual preservation lemma for these predicates
replaces normalization of the erased language. Require arguments of the
[four-place relation](../bridge/TLCA12/WalkCertQuad.lean) to be
self-related for every family test. Every closed evaluation at zero
has this property. At order one take the index set of all input tuples
and the predicate “constant or a column plus a fixed natural”. This
gives the required selectors directly.

The [finite profiles](../bridge/TLCA12/WalkCertProfiles.lean) use
arbitrary vectors $p,z$ for offsets and constants. For one response
$f(p,z)$ say it uses position $j$ if $p_j\le f(p,z)$ for **all** inputs.
The [cost predicate](../bridge/TLCA12/WalkCertCost.lean) says that
either at every input changing $z$ alone can change the result, or the
result is independent of $z$ and bounded, after adding one, by a fixed
multiple of $1+g(p,z)$ for any $g$ using at least the same positions.
The multiplier may depend on $f,g$. This predicate contains all
constant-argument columns $z_j$ and zero, and is closed under successor
and under adding a projection offset. In the last case a comparison
function $g$ must also dominate that offset, so increasing the factor
by one suffices.

The first case freezes by the ternary probe. The responses are
pointwise nondecreasing in time by lifting $\le$ from zero. Hence every
ever-used position remains used, and finitely many positions per
profile give a common time $i$ for comparing $i+1$ with $i$. The
formal four-place bound uses $u+1\le(C+1)(v+1)$ and likewise for the
primed pair. Frozen responses are self-related. The result is a
[uniform multiplicative step](../bridge/TLCA12/WalkCertTwo.lean)
for every proper input. Iteration gives the exponential bound on
$1+v_n$ globally by monotonicity, with only the finite ambient kind
context required to have order at most two.

## Branching and merging

There is an exact reduction to a single ray. It applies to any set of
vertices with a root at level zero, every vertex reachable by a finite
directed path, and edges $x\xrightarrow{d} y$ increasing the level
$\ell$ by one. The label $d$ is a natural number. An edge requires

$$
 X_x\sigma\equiv T^d(X_y\tau).
$$

There is no bound on branching, merging or the number of vertices per
level. As on the ray, [expand](../bridge/TLCA12/WalkCertLayer.lean)
each vertex to $(x,k)$, with duplicate-child forks from $k+1$ to $k$,
and each edge to the request $(x,0)\to(y,d)$. Every solution of the
displayed constraints extends by duplication. Conversely induction on
$k$ reads off the displayed constraints. The small simultaneous
judgements apply to this expanded graph.

Write $H(x)$ for the sum of labels from the root to $x$, when this is
independent of path. Equivalently $H$ is zero at the root and
$H(y)=H(x)+d$ on every edge. The following tests are exact.

| Question | Necessary and sufficient condition |
| --- | --- |
| Do the two walk tests pass? | $H$ exists |
| Does every finite fragment work at zero? | $H$ exists |
| Can the independent power grid be filled? | $H$ exists and is bounded through each level |
| Is there a solution at zero or at one? | $H(x)\le a+b\ell(x)$ for one such $H$ and fixed $a,b$ |
| Is there a solution at two? | $H(x)\le 2^{a+b\ell(x)}$ for one such $H$ and fixed $a,b$ |
| Does any finite order suffice? | $H(x)\le E_q(a+b\ell(x))$ for one such $H$ and fixed $q,a,b$ |

More precisely, when the grid test passes put

$$
 M(n)=\max_{\ell(x)\le n}H(x),
 \qquad D(n)=M(n+1)-M(n).
$$

At **every** order $r$, the graph works exactly when the ray with
increments $D$ works. In particular it has the same admissible orders
even at the levels where the numerical growth estimate has a one-order
gap. A maximum over an infinite level need not be computable. This is
a mathematical equivalence.

**Walk tests.** Given $H$, the position $H(x)-k$ on the expansion
rules out all strict returns as before. For the converse it suffices
to have Z. Every link and every strict walk has weight equal to the
difference of endpoint levels. A root path of cost $h$ induces a walk
to $(x,0)$ with exactly $h$ descents, by taking the request and
descending $d$ times at each edge. Compare two such walks. When the
starting vertices are linked and both have a descent, follow the
links up to the first descents. Their parents are linked, so the two
children are linked by projection, since left and right coincide.
Repeat. If one walk stops descending first, it ends by links at the
common endpoint. Closing the other walk by links yields a strict
return, necessarily of weight zero. Thus the counts agree. This is
[the trace argument](../bridge/TLCA12/WalkCertLayer.lean). It includes
zero labels, multiple paths and parallel edges.

With $H$, restricting to requests whose target has $H(y)\le b$ allows
$X_x=T^{b-H(x)}I$ with truncated subtraction and identity actions.
The [formal solution](../bridge/TLCA12/WalkCertSpray.lean) retains all
forks. Any finite request set has such a bound. Conversely each
derivation of a zero return uses only finitely many facts, so a
solution for every finite fragment forces Z by necessity.

**Grid.** Normalize the notation by writing $A_x(i)$ for the entry
at $(x,0)$ with powers $(i,\ell(x))$. Then
$A_x(i+1)=T^d A_y(i)$. Following a path of total $h$ gives

$$
 A_{\rm root}(\ell(x)+i)=T^h A_x(i).
$$

The value of the right-hand residual is fixed, so two paths to $x$
have the same total. For $\ell(x)\le n$ take $i=n-\ell(x)$ to see
$H(x)\le v(A_{\rm root}(n))$. Conversely, for any $(x,k)$ and
powers $(i,j)$ take $T^{k+M(\ell(x)+i)-H(x)}I$. The exponent is
nonnegative and every edge comparison holds by the equation for $H$.
The [grid proof](../bridge/TLCA12/WalkCertEnvelope.lean) obtains the
maximum by boundedness of a nonempty subset of the naturals. For
strict separation take infinitely many edges from one root to distinct
level-one vertices with lengths $1,2,\ldots$. Every finite fragment
works and both walk tests pass, yet no grid exists.

**One pair of actions.** Absorb the right action using $\ell$ as the
grading. Then $A_x(i)=\mathrm{nf}(X'_x\sigma^i)$ satisfies the same
table equations. In particular a solution implies a grid exists.
For each $n$ choose a vertex realizing $M(n)$. The path equation at
that vertex proves the ray prefix condition with the very same root
type and action. Conversely, a ray prefix witness $(K,A,\sigma)$
gives at each $x$ a prefix of length at least $H(x)$ in
$\mathrm{nf}(A\sigma^{\ell(x)})$. Strip exactly $H(x)$ layers for
the new $X_x$. On an edge the next level is $\ell(x)+1$ and the
next prefix length is $H(x)+d$. Cancellation proves the comparison
with right action identity, even across merges. This proves the
[reduction and table of growth bounds](../bridge/TLCA12/WalkCertBranch.lean),
since a nondecreasing bound at level $n$ covers $H$ iff it covers
$M$. The theorem *judgement_iff* connects the three-arrow simultaneous
tests on the expansion to the direct ray judgements.

### Why testing each infinite path fails

Fix $c\ge0$ and any $D$. Start on an infinite main path at $(0,0)$.
From $(n,0)$ one can go to $(n+1,0)$ at cost $c$ or to $(n,1)$ at
cost $c+\sum_{j\le n}D(j)$. From $(n,t)$ for $t>0$ one can only go
to $(n,t+1)$ at cost $c$. Every vertex has level $n+t$. **Each
infinite directed path**, even starting away from the root, has costs
eventually constant at $c$. The simultaneous tests of its own ray
therefore work at order zero. This statement permits different
witnesses for different paths.

Through level $m$ the maximum is $cm+\sum_{j<m}D(j)$, attained for
$m>0$ at $(m-1,1)$. The [branching tree](../bridge/TLCA12/WalkCertSpurs.lean)
has exactly the orders of the ray of costs $c+D(n)$. It always has
a grid. Taking $c=0$ simulates **every** ray. For any sequence bounded
below by $c$ subtract $c$ first, so strictly positive costs can be
preserved. In particular all the large least orders persist despite
the order-zero result on each path. Taking $c=1$ and
$D(n)=E_n(n^2)$ gives a tree with all costs positive and failure at
every order. The expanded graph has bounded incidence, even counting
all its auxiliary forks. The same holds after using the local padding
construction for the three-arrow tests.

The effective lower bound persists too. With $c=1$ use the failure
blocks from the earlier reduction for $D$. Eventual success bounds
the cumulative cost of $1+D$ linearly. Any solution bounds the smaller
cumulative cost of $D$ by a fixed tower and forces eventual success.
Lean checks this equivalence in *Branches.hard*. Conversely a code
for primitive-recursive $D$ gives a computable code for $1+D$, so
the prefix argument gives membership. Thus even on this fixed
branching tree shape, with an independent grid and every path
separately solvable at zero, the global question for the indicated
codes is $\Sigma^0_2$-complete at every fixed order and for existence
at some finite order.

## Dependencies, limitations and next question

[Xuyang Peng](https://hexagonmath.org/pdf/2612.01358v1) proved the
unrestricted collapse and endomorphism separation. These extensions
use his intrinsic rules, spine interpretation, tower estimates and
squaring construction, via the pinned [bridge](../bridge/README.md).
The finite equivalence is the existing C330–331. The independent
elimination procedure in #305 predates this comparison. The parallel
[parameter work at 6441f53](https://github.com/mhenglein/TLCA-12-typability-hierarchy/blob/6441f53297056756d4783f7af34c7c3b9997516b/notes/2026-12-14-parameters.md)
also studies persistence of first-order responses via a logical relation,
there for parameter counts under two commuting actions. The emphasis
here is on producing and replaying local certificates and on what
survives without finiteness.

Weighted disjoint sets also occur in [Oliart and Snyder on uniform
semi-unification](https://doi.org/10.1016/j.jsc.2003.03.002), with one
post-substitution on one side. [Fokkink on infinite systems of
equations](https://research.vu.nl/en/publications/unification-for-infinite-sets-of-equations-between-finite-terms/)
studies unification of finite terms with substitutions allowed infinite
domain. Our two commuting actions share one fixed finite kind context.
These comparisons establish scope only. Priority beyond them is
unverified. Ordinary sharing across labellings
([#295](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/295))
and unrestricted retyping
([#298](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/298))
are outside this result.

**Open.** For $r\ge3$ does every order-$r$ iterate without a final
substitution satisfy $v(A\sigma^n)\le E_{r-1}(a+bn)$ for some $a,b$?
This would make $B_{r-1}$ exact at every positive order on rays.
The second-order argument needs more than a finite list of projections
when arguments themselves can transform functions. The prefix criterion
continues to apply regardless. A general replacement for the two walk
conditions on arbitrary infinite networks remains open.

The original route follows to distinguish the initial hypotheses from
the results above.

## End-to-end route before implementation

The starting point is [C330](../research/claims/C330.md) and
[C331](../research/claims/C331.md), after Peng's collapse and separation.
[PR #305](https://github.com/mhenglein/TLCA-12-typability-hierarchy/pull/305)
already has an independent elimination algorithm for #302. Compare at
`5c08f56125558d4cff5a9e28a8d253d1cbfe1822`. Its paths and shared
ledgers are under another claim. Keep this investigation local and separate.

1. For an explicit finite directed request and binary fork graph, certify
   the least order (0, 1, or none). Start with weighted tree links inside
   each class. On merging classes project a link between their two retained
   forks to each pair of children, then retain one fork. A nonzero period
   propagates to both child classes. Bound merges, period discoveries,
   proof size and arithmetic width independently of expanded walks.
2. On the resulting quotient use one weighted edge per retained child.
   Compute strongly connected components. Within each, test both signs
   with integral difference constraints. A rank, sign, potential and
   propagated signs certify safety and, optionally, alignment. Derive an
   actual zero return or connected opposite returns for a negative answer.
   Check local evidence independently. Apply the finite criterion and the
   list and variable equivalences in both directions.
3. Test all graphs on two vertices, the four-arrow pattern family,
   long cancellation, harmless periods, cycles of opposite sign and
   one-way reach. Compare independently to the elimination method and
   mutate evidence. An interrupted test is UNKNOWN.
4. On infinite graphs test a ray of requests Xₙ σ ≡ T^Dₙ(Xₙ₊₁ τ)
   with T(U) = U → U and finite natural Dₙ. Keep one common finite
   context, a single filling and one commuting pair. Give every finite
   fragment closed identity solutions and analyze every finite window
   of powers. Force the prefix sum of D below Peng's tower bound for a
   single iterated type. Try the converse by passing a repeatedly squared
   constructor to one higher-order parameter, storing unused arrows at
   the next vertex. Test a diagonal tower against every fixed order.
   Use exposed arrows to transfer the same witness to simultaneous
   variable judgements. A second target is an exact height test on
   graphs graded by two nonnegative substitution counts.
5. Audit the critical implications in Lean, compare declarations with the
   ordinary proofs, seek independent review and record the actual checks.
   Exact least orders on general infinite graphs, unrestricted retyping
   (#298) and ordinary sharing (#295) are separate questions.

## Investigation log

The first candidate, an infinite unshifted chain of forks, already defeats
compactness by ordinary height descent. It leaves open whether every fixed
window of substitution powers can pass while all orders fail. The shifted
ray above is designed to discriminate these possibilities. A single
root-to-root walk bound is inadequate for the finite question too, since
a short period can require many repetitions to make a return have weight
zero. Use shared rule derivations.

### Branching extension route

After the two low-order bounds, ask whether the criteria extend to all
rooted levelled request graphs carrying duplication lengths, including
merges. First force equal length sums at every merge. Compare arbitrary
vertices at one common root using their depth and total length. Take the
maximum total through depth $n$ and transfer the whole graph to its
successive increments by cancelling common duplicate prefixes. Test the
intermediate power-grid condition separately. For a counterexample to
checking rays one at a time, try a binary branching spine with one
expensive step on leaving it, followed by unit steps. Every infinite
path should have a linear bound of its own. No single elementary bound
should cover them all. Verify both directions and transfer to the
bounded-size variable tests.
