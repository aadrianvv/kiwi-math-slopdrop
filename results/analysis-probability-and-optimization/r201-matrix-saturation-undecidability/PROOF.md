# Undecidability in one fixed dimension for saturated linear dynamics

> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/r201.md). This is an internal review of a proposed proof, not a formal verification or external peer review.

## Statement

Let $\sigma(s)=\max(-1,\min(1,s))$, acting
coordinatewise on vectors. For a rational square matrix $A$ write
$f_A(x)=\sigma(Ax)$.

**Theorem.** In the fixed dimension $n=59\,786$, even restricted to
matrices satisfying $A^{41}=0$, each of the following decision
problems is undecidable:

1. Does every trajectory of $f_A$ converge to zero?
2. Is the origin globally asymptotically stable?
3. Does every trajectory hit zero in finite time (mortality)?
4. Is some positive iterate of $f_A$ identically zero (nilpotence)?

This holds with initial points in the unit cube $[-1,1]^n$ or in
$\mathbb R^n$. More precisely it is undecidable to distinguish
nilpotence of the **map** from existence of a trajectory whose
norm does not tend to zero, with the stated promise on the
**matrix**. The dimension is simply an implementation bound.

Global asymptotic stability here means convergence to zero from
every initial state together with Lyapunov stability of zero.
The quantifier is over **real** initial states. The algorithm's
input is the matrix, encoded by finitely many rational numbers;
their bit lengths need not be bounded.

Two companion proofs treat different restrictions:

* [Invertible matrices](INVERTIBLE.md): in fixed dimension
  $179\,358$, even for invertible rational matrices of spectral
  radius below one, global convergence to zero and global
  asymptotic stability are undecidable. Mortality and nilpotence
  are impossible for such matrices.
* [Ternary matrices](TERNARY.md): in **variable** dimension all
  four predicates are undecidable for entries in $\{-1,0,1\}$,
  even with $A^{18}=0$ and every rational trajectory eventually
  zero. At any one fixed dimension there are only finitely many
  ternary matrices.

## Prior work and what is new

[Blondel, Bournez, Koiran and Tsitsiklis (BBKT), STACS 2000,
§8](https://web.mit.edu/jnt/www/Papers/C-00-vb-satur-STACS-pre.pdf#page=10), and [JCSS 62 (2001), 442–462, §8, p. 461](https://web.mit.edu/~jnt/www/Papers/J085-01-vb-satur.pdf#page=20)
ask about a fixed dimension (question 1) and give two specific
matrix restrictions (question 2). The main theorem answers
question 1, also listed on [Koiran's problem page](https://perso.ens-lyon.fr/pascal.koiran/problems.html);
the companions address the two cases in question 2. The
equivalence questions for unrestricted saturated maps and the
questions about polynomial maps are not treated here.

BBKT's Theorems 2.1 and 6.1 already give all four undecidability
results in variable dimension, including for nilpotent rational
matrices. Their Theorem 7.1 treats continuous piecewise affine
maps in dimension three without bounding the number of pieces
or the size of a saturated network. We use their starting problem,
separated tape coding and cyclic layering. The key to fixed size
is to **scan**, not hardwire, the transition table, with an
autonomous timeout that works from arbitrary register contents.
The fixed-state-dimension construction in [Löfberg, arXiv:2609.09930](https://arxiv.org/pdf/2609.09930)
concerns model predictive control. Here the update requires just
one rational matrix followed by coordinatewise saturation.

[Koiran, DMTCS 4 (2001), §4, p. 355](https://dmtcs.episciences.org/articles/292/download#page=5) already answered
BBKT question 5 affirmatively in dimension nine. Section 5 below
records only the refinement to the smallest possible dimension.

## 1. The starting problem

Use the undecidability of Turing-machine mortality ([Hooper, 1966](https://www.cambridge.org/core/journals/journal-of-symbolic-logic/article/abs/undecidability-of-the-turing-machine-immortality-problem1/A2FC0E1E98FF1CC7D268FC1F323E45E6),
as stated in [BBKT §3, Theorem 3.2](https://web.mit.edu/~jnt/www/Papers/J085-01-vb-satur.pdf#page=8)): given a deterministic
machine on a doubly infinite tape, decide whether it halts from
**every** tape and internal state. The complement is existence
of an infinite computation from some configuration. The alphabet
and state set are numbered from zero. There is at most one
instruction for a current state and scanned symbol, and absence
of an instruction halts. We can restrict to a nonempty instruction
list, since the empty case is trivial. No blank-tape initialization
or computability of a witnessing tape is assumed.

We first construct a partial map on $[0,1]^{17}$ with at most
73 disjoint closed rational polyhedral domains, affine on each,
with at most 128 defining inequalities per domain, having an
infinite orbit if and only if the machine has one. An orbit of
a partial map must stay in the union of its domains. All constants
of the construction are effective rationals.

## 2. A bounded-width interpreter

### 2.1 Program and data

Let the alphabet size be $n_a\ge1$, put $b=2n_a$, and code a
one-sided tape with symbols $d_i$ by
$\sum_{i\ge1}2d_i b^{-i}\in[0,1]$. Its top symbol $d$ is
recognized by $b x-2d\in[0,1]$. These intervals are disjoint.
Popping gives $b x-2d$, and pushing $d$ onto a tail $u$ gives
$P_d(u)=(2d+u)/b$. The right tape $x$ starts with the
scanned symbol; the left tape $y$ starts with its left neighbor,
going leftwards.

For each instruction make a record
$$
       (q,d,e,q',d',j)
$$
for **each** possible symbol $e$ at the top of the left tape.
Here $q,d$ are the current state and scanned symbol, $q'$ the
new state, $d'$ the new symbol written, and $j=0,1,2$ denotes
a head move right, left, or stay. Use a common bit length
$\ell\ge2$ large enough for all fields, states and symbols, and
write $D=2^\ell$. Call the number of records $R\ge1$, in any
fixed order.

For each of the six fields concatenate the fixed-length binary
words in record order, most significant bit first, with leading
zeros. For the bits $\epsilon_{ik}$ of field $i$ set
$$
      U_i=\sum_{k=1}^{R\ell}2\epsilon_{ik}\,4^{-k},\qquad
      T=R(\ell+1).
$$
The six numbers $U_i$ are rational **constants of the map**,
not writable memory. Only their copies are shifted during a scan.

There are 17 real registers:
$$
      x,y,Q,\quad u_1,\ldots,u_6,\quad v_1,\ldots,v_6,\quad t,g .
$$
$Q$ holds the state divided by $D$; $u$ are shifting copies of the
program, $v$ are field accumulators divided by $D$, $t$ is the
remaining bit count of a record divided by $\ell$, and $g$ is the
remaining scan time divided by $T$. A **fresh scan** has
$u=U,v=0,t=g=1$. All registers must be in $[0,1]$ before and
after every legal step.

### 2.2 Closed guards

Require $g\ge1/T$ on every branch.

* **Bit step.** Require $t\in[1/\ell,1]$. For a six-bit vector
  $\epsilon\in\{0,1\}^6$, require all $4u_i-2\epsilon_i\in[0,1]$.
  The simultaneous update is
  $$
     u_i\gets 4u_i-2\epsilon_i,\qquad
     v_i\gets 2v_i+\epsilon_i/D,\qquad
     t\gets t-1/\ell,\qquad g\gets g-1/T .
  $$
  The three data registers $x,y,Q$ do not change. There are 64
  disjoint guards.

* **Record step.** Require $t=0$. In order, test the expressions
  $$
        D(Q-v_1),\qquad X=b x-2D v_2,\qquad Y=b y-2D v_3 .
  $$
  The matching intervals are $[-1/4,1/4]$, $[0,1]$, $[0,1]$.
  The low and high mismatch tests for the first expression are
  $\le-3/4$ and $\ge3/4$, and for each other expression they are
  $\le-1$ and $\ge2$. Gaps are intentional.

  For a **first mismatch**, require all preceding tests to match
  and the specified low or high mismatch. Leave $x,y,Q,u$
  unchanged; set $v=0,t=1$ and $g\gets g-1/T$. There are six
  disjoint such guards.

  For a **match**, require all three tests to match, and require
  $D v_6=j$ for one of the three directions. With $d'=D v_5$,
  $e=D v_3$, update the pair of tapes to
  $$
      \begin{array}{c|cc}
          j& x_{\rm new}& y_{\rm new}\\ \hline
          0& X&P_{d'}(y)\\
          1& P_e(P_{d'}(X))&Y\\
          2& P_{d'}(X)&y
       \end{array}
  $$
  Set $Q\gets v_4$ and start a fresh scan. These are three more
  guards. Even for noncanonical contents the displayed expressions
  are affine, since each push is affine jointly in the symbol
  and the tail.

There is no successor outside the specified guards. In each guard
include the 34 input and 34 output cube inequalities. All other
requirements use fewer than 30 inequalities per guard, counting
an equality as two. Thus the promised bounds hold; empty domains
cause no difficulty. Pad each list to 128 by repeating a redundant
inequality. The 73 guards are pairwise disjoint even on their
boundaries.

### 2.3 Why arbitrary initial registers cannot fake immortality

Starting a fresh scan, the base-four separated digits uniquely
determine each six-bit step. Induction gives $v_i$ equal to the
prefix integer divided by $D$ within a record, so after $\ell$
bits the entire record is available. At mismatches the shifting
copies are retained, and the accumulators and record clock reset.
There is time for exactly $R$ complete record tests, the last test
being possible with $g=1/T$. With no match the scan ends at
$g=0$ and is stuck.

On genuinely coded data every incorrect field tested gives a low
or high mismatch, including when the tape tail is at an interval
endpoint. The unique matching record, if any, implements exactly
the machine transition. In particular an infinite computation
supplies an infinite orbit.

Conversely from arbitrary registers an infinite orbit must make
infinitely many match steps: every other step decrements $g$ by
$1/T$, and all legal registers are bounded. After its first
match the program and clocks are fresh **regardless of the
previous copies or accumulators**. Each subsequent match therefore
comes from a genuine program record. At the first such honest
match choose the internal state to be its $q$; later the state
register is exact, and any further match necessarily uses that
state. This discards at most a finite startup prefix.

The current real tapes need not have complete digit expansions of
the prescribed form. Nevertheless the two top tests at every
honest match impose consistent symbolic tapes. In detail, for
each initial real stack repeatedly recognize and pop its unique
top symbol for as long as that is possible. This prescribes an
infinite word or a finite prefix with an unrecognizable remainder.
Extend a finite prefix arbitrarily to an infinite word. Pushing
a valid symbol always gives that recognizable top, and popping
it recovers the identical real tail. Hence by induction all
the subsequent tested symbols agree with the chosen symbolic
stacks under the same pushes and pops: testing past an initial
finite prefix without intervening pushes would expose the
unrecognizable remainder, impossible at a match. The displayed
updates are precisely these stack operations, including pop
and replacement for a write. Thus the infinite matches give
one infinite machine computation. This proves the equivalence.

## 3. From exact guards to continuous saturation

Write $r\in[-1,1]^{17}$ for a register vector. Let the closed
guards $D_i$ be described by $a_{ik}(r)\le0$ for $k=1,\ldots,128$,
where $a_{ik}$ are rational affine, and write $f_i$ for the
affine update on branch $i$. We first describe a circuit
permitting affine biases. In this section $U_i$ denotes a guard
indicator, not a program constant. Define
$$
 U_{ik}(r)=\sigma(1-2M a_{ik}(r)),\qquad
 U_i(r)=\min_k U_{ik}(r),\qquad
 V_{ij}(r)=\sigma(2 f_{ij}(r)-1).
$$
Here $M>0$ is a sufficiently large rational. At most one $U_i$
can be greater than $-1$ at a point of the cube: for each pair
of distinct guards the minimum on the cube of the maximum of
all their defining left sides is positive by disjointness and
compactness. These minima are computable by rational linear
programming; take $1/M$ smaller than all of them.
Set
$$
 H(r)=\sum_i(1+U_i(r))/2,\qquad
 h_j(r)=\sum_i(1+\min(U_i(r),V_{ij}(r)))/2 .
$$
Both are in $[0,1]$. We have $H=1$ **exactly** on the union of
the guards; there $h=f_i$ for the unique admissible branch.
Elsewhere $H<1$. All functions are continuous. The minima are
computed with saturation, since for $p,q\in[-1,1]$
$$
 \min(p,q)=\sigma\big(p-\sigma(p-q-1)-1\big).
$$

Add one register $z\in[-1,1]$. Set $z_0=\sigma(2z)$ and replace
each affine bias $b$ in the circuit by the linear term $b z_0$,
passing $z_0$ unchanged through intermediate layers. Saturate
the final sums defining $H,h$ too. Denote the resulting outputs
by $\widehat H,\widehat h$. They lie in $[-1,1]$ everywhere,
agree with $H,h$ at $z\ge1/2$, and are odd in the joint input
$(r,z)$. The following output uses no biases:
$$
 \begin{split}
  G&=\sigma(2z-z_0),\\
  z'&=\sigma\big(G+\widehat H-\sigma(G+\widehat H)\big),\\
  r'_j&=\sigma\left(\widehat h_j-
       \tfrac12\big(\sigma(\widehat h_j+2z_0)+
                     \sigma(\widehat h_j-2z_0)\big)\right).
 \end{split} \tag{1}
$$
Call this joint map $F$. For $1/2<z\le1$ its exact equations are
$$
    r'=h(r),\qquad z'=\max(0,\,2z-1-(1-H(r))).
$$
The negative side follows by oddness. For $|z|\le1/2$ we have
$G=0$, hence $z'=0$ whatever the circuit outputs. If $z=0$ all
the new registers are zero. Therefore, once $|z|<1$ the joint
state dies in finite time: as long as both consecutive magnitudes
are above $1/2$, the deficit $1-|z|$ at least doubles.

It follows that an orbit avoiding death forever must have
$|z|=1$ **at every time**, with constant sign. Up to simultaneous
negation this is exactly an infinite guarded computation. In
the other direction every infinite guarded computation lifts
with $z=1$ and stays away from zero. There is no robustness
assumption about the distance of invalid points from valid
ones. In the absence of infinite computations, every point of
the compact cube eventually enters the open set $|z|<1/2$.
The open preimages under iterates of the continuous $F$ cover
the cube, so a finite subcover bounds the entry time uniformly.
Two more steps suffice for zero. Thus $F$ is then nilpotent
on the cube.

## 4. One fixed square matrix

Here is explicit layer accounting for the bias-free circuit on the
cube. A layer is coordinatewise saturation of a rational linear
map. A pass-through of a bounded coordinate uses coefficient one.
The input has width 18.

* First pass $r,z$ and compute $z_0$: width 19.
* Compute the 73 groups of 128 signed guard indicators and 17
  signed output values, passing $z,z_0$: width
  $73(128+17)+2=10\,587$.
* For $k=0,\ldots,6$, reduce the number of guard values in each
  group from $s=128/2^k$ to $s/2$ by pairwise minima. For
  each pair pass $p$ and compute $\sigma(p-q-z_0)$, then use
  the second layer of the minimum formula. Carry all 17 signed
  output values per group, as well as $z,z_0$. The two widths
  are $73(s+17)+2$ and $73(s/2+17)+2$.
* In two more layers take the 17 coordinate minima per group
  while keeping $U_i,z,z_0$. Widths $73(34+1)+2=2\,557$ and
  $73(17+1)+2=1\,316$.
* Form $\widehat h,\widehat H,G,z_0$ in one layer of width 20.
  Then for each output register pass $\widehat h_j$ and
  compute its two shifted saturations from (1); also pass
  $G,\widehat H$ and compute $\sigma(G+\widehat H)$. Width 54.
* The last layer of width 18 is the final saturation in (1).

There are $L=21$ layer maps $w\mapsto\sigma(W_j w)$, $1\le j\le L$.
The sum of the input width and the intermediate widths, **not**
counting the final copy of width 18, is
$$
 18+19+10\,587+
 \sum_{k=0}^6\left[73\left(192/2^k+34\right)+4\right]
 +2\,557+1\,316+20+54=59\,786 .
$$
Use one square matrix $A$ on these $L$ successive blocks:
$W_j$ maps block $j-1$ to block $j$ modulo $L$, all other
blocks zero. At every step each destination receives exactly
one source. Consequently the block-zero return map at $L$ steps
is $F$, independently of all other initial blocks. Every initial
block travels through block zero in at most $L-1$ steps. Thus
if $F$ is nilpotent on the cube, all blocks are killed uniformly;
from arbitrary real initial points one preliminary step puts the
whole state in the cube. If $F$ has the $z=1$ orbit, initialize
block zero there and the other blocks at zero to witness failure
of convergence.

Finally the circuit vanishes on a neighborhood of zero. Indeed
all its layers are linear there, and in (1) the unsaturated linear
expressions for $z'$ and $r'_j$ cancel. In particular
$W_L\cdots W_1=0$. For the unsaturated cyclic matrix this kills
any initial block in at most $(L-1)+L=41$ steps, proving the
matrix promise. A nilpotent continuous map fixing zero is locally
asymptotically stable by continuity of its finitely many relevant
iterates at zero. Thus all four answers are yes for a mortal
machine, all four no otherwise. An algorithm for any one would
decide the starting problem.

## 5. The minimum dimension for unbounded nilpotence times

BBKT §8 question 5 asks for a fixed dimension permitting
arbitrarily long nilpotent transients. [Koiran, Proposition 1 and
the final sentence of §4](https://dmtcs.episciences.org/articles/292/download#page=5) gives $n=9$. We show that
the minimum is two, even using rational rank-one matrices with
square zero. For rational $0<r<1$, take
$$
 A=\begin{pmatrix}1\\2\end{pmatrix}\begin{pmatrix}2r&-r\end{pmatrix}.
$$
Here $A^2=0$. The scalar $t=(2r,-r)x$ evolves under $f_A$ by
$$
 t'=r\,[2\sigma(t)-\sigma(2t)].
$$
For $|t|\le1/2$ this is zero, for $1/2\le|t|\le1$ its magnitude
is $r(2|t|-1)\le r|t|$, and for $|t|\ge1$ its magnitude is $r$.
After the first step $|t|\le r$ on every trajectory. Subsequent
steps contract its magnitude by a factor at most $r$ until it
falls below $1/2$, so a uniform finite number of steps suffices
for scalar zero, and one more for vector zero. Yet at $r=1$ the point $(1,1)$
is fixed and nonzero. Continuity of any given finite iterate
in $r$ makes it nonzero there for some rational $r<1$ sufficiently
close to one. Dimension one is impossible since a nonzero scalar
linearization cannot have a zero power.

In contrast, the result of §4 in dimension $59\,786$ precludes a computable
bound on nilpotence time in terms of the input bit length in that
larger dimension: for any given iterate, being identically zero
can be tested by enumerating its finite rational affine regions
and checking linear feasibility on each.

## Reproducibility

Run `python3 -I -B checks/verify.py` from this directory with
assertions enabled. The [finite checks](checks/REPLAY.md) cover
scanner examples, scalar gates, the dimension and index arithmetic
and sample two-dimensional transients. None of the proofs depends on
a computation.
