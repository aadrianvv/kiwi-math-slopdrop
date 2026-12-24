# A strictly subcritical interval beyond $\log 2$ at constant pair rate

Research draft, 14 December 2026. Proposed proof, not peer reviewed.

## Statement

Start the [Aldous–Ong–Zhou empire process](https://www.stat.berkeley.edu/~aldous/Papers/me123.pdf)
with the unit squares of the square lattice, identified with vertices of
$\mathbb Z^2$. Each **unordered adjacent pair** of regions merges at
rate one, independently of the number of lattice edges they share.
The question whether an infinite region ever appears at a finite time
[remains open](https://www.stat.berkeley.edu/~aldous/Research/OP/empires.html).
This note gives a strict lower bound on any such threshold.

Set
$$
 D=\frac1{16\cdot12}
       \left(\frac15\right)^2\left(\frac45\right)^9
       \left(\frac{11}{16}\right)^{12},\qquad
 T_*=-\log(1/2-D/8)>\log 2 .
$$
**Theorem.** Up to and including $T_*$ the square-lattice process
has an infinite-volume graphical construction by local stabilization
of finite boxes. Uniformly for $t\le T_*$, the probability that the
region containing a specified site reaches distance $n$ from it is
at most $C e^{-cn}$ for positive absolute constants $C,c$.
In fact the two-point functions at these times are bounded by the
connection probabilities of independent bond percolation at parameter
$1/2-D/8$.

The value of the improvement is not optimized. The familiar comparison
to independent bonds at $p=1-e^{-t}$ gives only the non-strict bound
$\log 2$; this is the common-boundary-length model of §1.2 in the
cited paper. The proof below uses the loss of multiplicity when several
edges represent a **single** available merger. Its comparison with
lower-density independent percolation is for two-terminal connectivity,
not stochastic domination of all increasing events.

## 1. A nonanticipating representative

Color the unit plaquettes of the adjacency lattice black and white
in checkerboard order. Every lattice edge belongs to exactly one
black plaquette. On each black plaquette independently choose uniformly
an ordered pair of distinct edges $(e,e')$, so there are twelve choices.
The other two edges are called the internal edges of this choice.
They form a forest on the four vertices with two components, and
$e,e'$ each connect the components.

Run independent rate-one Poisson clocks on the original bonds. In a
finite box, for each current adjacent pair of regions select just one
of their common bonds as representative. Forbid the first edge $e$ of a
chosen pair from representing the regions whenever $e'$ also joins
these same two distinct regions. At the box boundary use this exclusion
only with the whole plaquette present. A representative always exists:
the alternative $e'$ cannot itself be forbidden because black
plaquettes are edge-disjoint. Use any fixed deterministic order among
eligible bonds. At a clock ring merge only if the ringing bond is
currently representative, recording that bond as used.

The choices $(e,e')$ are independent of all clocks and made at the
start. The rule uses only them and the partition immediately before
the ring. Conditional on this history, each distinct adjacent pair
has a single rate-one clock and different pairs have different clocks.
Redundant rings do nothing. Thus the finite process has exactly the
constant-pair-rate law. No information about future arrivals or about
the auxiliary flags below is used to choose representatives.

## 2. A graph containing all used bonds

For now fix $T$ such that $p=1-e^{-T}\in[1/2,2/3]$. Let $\omega_b$
record whether bond $b$ has rung by $T$. The input bits are independent
Bernoulli of parameter $p$. For a bond with $\omega_b=1$, call it
early if its first ring was by $s=-\log(1-p/5)$, and late otherwise.
For bonds with $\omega_b=0$ supply independent dummy flags with early
probability $1/5$. All flags are then independent of $\omega$, are
independent across bonds, and have early probability $1/5$.

Define an output configuration on the full lattice from the inputs.
In each black plaquette erase $e$ if and only if all of the following
hold:

* of its four edges exactly $e'$ has input zero;
* its two internal edges are early and $e$ is late;
* all eight other bonds incident to its four vertices, outside the
  plaquette, have late flags.

No other erasure is made. This decision uses the **inputs**, not
the outputs of neighboring plaquettes.

Indeed on such an erasure event, by $s$ only the internal edges can
have rung at the four sites, and both have rung. They effect their
mergers: even if the two edges share a vertex, the second contact
is unique because the square lattice has no triangles. Thereafter
either the two components have coalesced or $e,e'$ still represent the
same two regions. Bond $e$ never rang before $s$, and cannot be used
after $s$ by the representative rule. Thus every used bond through
time $T$ is an output bond whenever its black plaquette is wholly
present in the finite box. This statement is independent of all
mergers farther away.

## 3. Conditioning on the exterior outputs

Given all early/late flags, different black plaquette outputs are
independent: they now use disjoint sets of input bits and independent
ordered-pair choices. Write $\pi_p(y)$ for the ordinary product
probability of any specified four-bit pattern $y$. For any flags
the conditional output probability of $y$ lies in
$$
             [\, (11/12)\pi_p(y),\ (4/3)\pi_p(y)\,].               \tag{1}
$$
A loss is possible only from a three-open pattern. The missing edge
would have to be $e'$, and among the other three exactly one must be
late, specifying $e$ uniquely. Thus at most one of twelve choices
removes mass. An incoming contribution is possible only to a two-open
pattern, with at most two choices of the order of the two closed
edges. Relative to $\pi_p(y)$ this adds at most
$2p/[12(1-p)]\le1/3$.

Fix a black plaquette $f$. Condition on any finite list of other
plaquette outputs. Some of those other outputs may instead have
already been replaced by independent bond patterns, independent of
everything else. Under this conditioning, the probability of any
specified two early and nine late flags as in §2 for one specific
choice $(e,e')$ of $f$ is at least
$$
       \left(\frac15\right)^2\left(\frac45\right)^9
                 \left(\frac{11}{16}\right)^{12}.                   \tag{2}
$$
To see this, first fix the flags outside the eleven in question.
The likelihood of the observed outputs factors. Only black plaquettes
at distance at most two from $f$ in the graph of black plaquettes
sharing a vertex can be affected by changing the eleven flags:
these flags lie on edges of $f$ or its four neighbors, and each
output reads only its own and adjacent plaquettes' flags. This graph
is a square grid, with at most twelve other plaquettes in that ball.
By (1) the minimum likelihood divided by the maximum is at least
$(11/16)^{12}$; independent replacements have constant likelihood.
Bayes' rule gives (2), and we can average over the fixed outside
flags. In particular the exterior **outputs themselves stay fixed**.
The four original input bits and the ordered-pair choice at $f$
remain independent of those exterior outputs and of all flags, as
no other output reads these bits or that choice.

## 4. Replacing one plaquette at a time

Take any finite union of complete black plaquette edge sets, keeping
their outputs as defined using full-lattice flags. Specify two terminal
vertices. With all other edge outputs fixed, regard the connection
event as a function of $f$'s four bits. If nonconstant, the terminals'
components with $f$'s edges omitted meet its corners in disjoint
nonempty sets $A,B$. They cannot occupy alternating opposite pairs:
two disjoint paths in the exterior of the open square joining these
alternating pairs would contradict planar separation (compactify the
exterior to a disk).

It follows that we can split the four corners into two connected
intervals in cyclic order, one containing $A$ and the other $B$.
If one set is a singleton, isolate it; otherwise both are adjacent
pairs. Designate the two cut edges in either one fixed order $e,e'$.
The two internal edges alone do not connect the terminals, whereas
adding $e$ connects them. Consequently the conditional probability
of connection using the true output at $f$ is **at least $D$ smaller**
than if $f$ alone used fresh independent bonds at $p$. Indeed the
event causing this strict loss has the flag probability in (2), the
ordered-pair probability $1/12$, and the independent three-open
pattern probability $p^3(1-p)\ge1/16$. Every other erasure can only
decrease the connection event for this fixed exterior.

Under the ordinary uniform coupling, reducing the four independent
parameters from $p$ to $p-D/4$ costs at most $D$ by the union bound.
Therefore replacing $f$ by fresh independent bonds of parameter
$p-D/4$ cannot lower the connection probability, also in the constant
case. This conditional argument applies to every mixture of processed
and unprocessed plaquettes, by §3. Replacing them successively gives
$$
 \Pr(\text{terminals connected by output edges})
    \ \le\ \Pr_{p-D/4}(\text{terminals connected})                  \tag{3}
$$
in every such finite graph. Exhaustion gives (3) on the whole grid.
No monotonicity in $p$ of the erasure procedure is assumed.

## 5. Stabilization and conclusion

Set $T=T_*$. Then $p-D/4=1/2-D/8$ is strictly subcritical by
[Harris–Kesten](https://arxiv.org/abs/math/0410359).
By [sharpness for Bernoulli bonds, Theorem 1.1](https://arxiv.org/pdf/1502.03051#page=2),
two-point probabilities at this parameter decay exponentially.
Summing (3) over the $8n$ sites at maximum-norm distance $n$ proves
an exponential radius tail for the output graph. In particular every
output component is finite almost surely.

Run all finite boxes with common clocks, ordered-pair choices and
consistent tie-breaking order. For any site let $K$ be its finite
output component. Once a box contains $K$ and all plaquettes and
incident bonds needed in §2 for bonds touching $K$, no used bond can
leave $K$ through time $T_*$. The history on $K$ then stabilizes:
for any two current regions inside it, all shared bonds are inside,
and the representative test depends only on these regions and the
fixed choices. The test never needs the exterior partition. Thus the
histories agree in all sufficiently large boxes, simultaneously for
every site. The same holds for the full finite collection of sites
in any given window.

This constructs the process without anticipating the output graph:
at each time its state is the limit of adapted finite-box states.
The output component is used only to prove stabilization. In the limit
each adjacent pair still has precisely its one predictable representative
and hence intensity one, with independent Poisson increments available
after every time. The regions are contained in the output components,
so (3) and their exponential tail give the theorem.
