# Undecidability for ternary saturation matrices, even when every rational orbit dies

> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/r201.md). This is an internal review of a proposed proof, not a formal verification or external peer review.

Write $\sigma(t)=\max(-1,\min(1,t))$, applied
coordinatewise. Consider $f_A(x)=\sigma(Ax)$ on $[-1,1]^n$ or on
$\mathbb R^n$. Here $n$ varies with the instance.

**Theorem.** Each of global convergence to zero, global asymptotic
stability of zero, mortality and nilpotence is undecidable for
$A\in\{-1,0,1\}^{n\times n}$. This holds even under the joint promises
$$
 A^{18}=0,\qquad
 \text{every rational initial point reaches zero in finite time}.
$$
In fact the alternatives in the reduction are uniform nilpotence of
the **map**, versus a trajectory not tending to zero. There is no
nonzero periodic orbit in either alternative.

This answers the entries-restricted clause of
[Blondel, Bournez, Koiran and Tsitsiklis, JCSS 62 (2001), §8, question 2](https://web.mit.edu/~jnt/www/Papers/J085-01-vb-satur.pdf#page=20)
(BBKT). They prove undecidability for general rational matrices and
also for nilpotent rational matrices (Theorems 2.1 and 6.1); their
Corollary 2.2 gives examples of systems that are not globally asymptotically stable
and have no nonzero periodic orbit. Here even a common integer
denominator grid cannot witness nonconvergence. We use their machine
mortality starting point and the general idea of cyclically layering
a saturated circuit. The [fixed-dimensional rational construction](PROOF.md)
and [invertible construction](INVERTIBLE.md) are not used here.
The new coding issue is how to implement stack division with integer maps while giving a converse valid for
**arbitrary real** trajectories.

Definitions: mortality means each trajectory eventually hits zero;
nilpotence means some fixed positive iterate is identically zero.
Global asymptotic stability means global convergence and local
asymptotic stability. Uniform nilpotence implies all the others by
continuity at the fixed origin.

## 1. Integer hyperbolic registers

Start with the deterministic doubly infinite tape Turing-machine
mortality problem, undecidable by [Hooper](https://www.cambridge.org/core/journals/journal-of-symbolic-logic/article/abs/undecidability-of-the-turing-machine-immortality-problem1/A2FC0E1E98FF1CC7D268FC1F323E45E6)
([BBKT §3, Theorem 3.2](https://web.mit.edu/~jnt/www/Papers/J085-01-vb-satur.pdf#page=8)).
The question is whether all tapes and internal states halt, not
whether one prescribed input halts. Take alphabet
$\{0,\ldots,n_a-1\}$. Choose integers
$$
 K=2n_a+3,\qquad M=K+1,\qquad
 H=\begin{pmatrix}0&1\\-1&K\end{pmatrix}.
$$
The two eigenvalues are $\lambda,\lambda^{-1}$ with
$K-1<\lambda<K$; both are irrational by the rational root theorem.
The stable eigenvector is $e=(1,\lambda^{-1})^\top$. Both $H$ and
$H^{-1}$ are integer matrices.

Imagine three two-coordinate registers
$$
 S=s e,\qquad X=s x e,\qquad Y=s y e .
$$
Here $s$ is a common positive scale, and the two stacks $x,y$
are coded with digits $2d$ after the radix point in base $\lambda$.
The stack $x$ starts at the scanned cell and runs to the right,
while $y$ begins at its left neighbor and runs leftwards. All coded
values lie in $[0,1]$, since $2(n_a-1)<\lambda-1$. On the stable
line we can pop symbol $d$ or push it by the **integer** operations
$$
    R_d(X)=H^{-1}X-2d S,\qquad
    P_d(X)=H(X+2d S).
$$
For example their scalar effects are $x\mapsto\lambda x-2d$
and $x\mapsto (x+2d)/\lambda$. All these operations refer to the
old $S$ before a common rescaling.

It is essential not to assume that real initial registers lie on
the desired line. The rescaling below ensures that every infinite
legal trajectory necessarily does.

## 2. A partial integer affine map

Use registers $S,X,Y$ as above, one further scalar $u$ and a vector
encoding the internal state by a unit coordinate vector. All registers
are required to lie in $[0,1]$. Require also
$$
 s_0:=1/(M K^2)\le S_1\le 1,\qquad
       0\le X_1,Y_1\le S_1 ,
$$
where subscripts $1$ denote first coordinates. No irrational
constraint is imposed. The following tests and updates specify
finitely many closed rational polyhedral guards, with integer affine
updates on them.

* The state vector must equal a unit vector corresponding to a state
  $q$. For a proposed current symbol $d$ and left neighbor $b$, test
  $$
     0\le R_d(X)_1\le S_1,\qquad
     0\le R_b(Y)_1\le S_1 .
  $$
  Require a machine instruction at $(q,d)$. It specifies a new
  symbol $d'$, a new state $q'$ and a direction for the head.
* Select bit $j=0,1$ by $0\le 4u-2j\le1$, and update
  $u'=4u-2j$. Set $G_0=M I$, $G_1=H^2$.
* With $R=R_d(X)$ and $T=R_b(Y)$ form
  $$
   \begin{array}{c|cc}
    \text{head direction}&\widetilde X&\widetilde Y\\ \hline
    \text{right}& R & P_{d'}(Y)\\
    \text{left}& P_b(P_{d'}(R))& T\\
    \text{stay}& P_{d'}(R)&Y .
   \end{array}
  $$
  Replace the state vector by the unit vector for $q'$, and set
  $$
    S'=G_j S,\qquad X'=G_j\widetilde X,\qquad
    Y'=G_j\widetilde Y .
  $$
  Include the cube and displayed scale and first-coordinate
  bounds on the outputs among the guard conditions.

All branch data are integer affine, with rational inequality
thresholds clearable by positive integer multiplication. Different
guards are disjoint: the state and itinerary bit are unambiguous;
the tested symbol intervals have width $S_1$ and spacing $2S_1$
with $S_1>0$; and the machine is deterministic. Elsewhere the
partial map has no successor.

### 2.1 An infinite computation gives an infinite guarded orbit

Use the stated stack codes and start with $s=1$. When $s\le1/M$
choose bit zero, otherwise bit one. In the first case the new
scale $Ms$ lies in $[s_0,1]$; in the second,
$s/\lambda^2>1/(M K^2)$ and is at most one. These choices are
legal indefinitely: encode their entire sequence $j_t$ by
$u=\sum_{t\ge0} 2j_t4^{-t-1}$. This is an existence argument
for a real initial point; it is not an extra control input.
The maps on the stable line implement exactly the tape operations
and the common rescaling, preserving all bounds. Thus every
immortal configuration yields an infinite orbit.

### 2.2 An infinite guarded orbit gives an infinite computation

Decompose each two-coordinate register into coefficients on the
two eigenlines of $H$. Bounded registers have bounded coefficients.
For $S$ the coefficient on the expanding line is multiplied by
$M$ or $\lambda^2$ at every step. Both exceed one, so that
coefficient must be zero from the start. In particular every
$S$ is on the stable line, and never zero by the first-coordinate
bound.

Now the translations involving $S$ have zero expanding coefficient.
Before common rescaling, the linear coefficient on each of $X$
and $Y$ in its own update is $H^a$ with $a\in\{-1,0,1\}$; there
is no mixing of their unknown register values. For instance
$P_b(P_{d'}(R_d(X)))$ has linear part $H^2 H^{-1}=H$ in $X$.
Thus the expanding coefficient of each is multiplied in magnitude
by at least
$$
        \min(M/\lambda,\lambda)>1
$$
at every step, **even during a pop**. It too must vanish from
the start. Consequently the initial registers and all subsequent
ones really have the form in §1 with $s\in[s_0,1]$ and
$x,y\in[0,1]$.

On these scalar stacks the recognized digits are unique. Although
an arbitrary initial scalar need not code a full tape, repeatedly
pop its unique recognized symbol until no further symbol is
recognizable or an infinite word has been read. Extend any finite
prefix arbitrarily to a word. A legitimate push creates exactly
its own top symbol and popping undoes it. Hence all subsequent
tested symbols agree with these words under the same stack
operations: an attempt to read beyond an initial finite prefix
with no new symbols left above it would expose the unrecognizable
tail and be illegal. This gives one consistent infinite machine
computation. Also, **no rational initial registers** can yield
an infinite legal trajectory, since $S_2/S_1=\lambda^{-1}$ is
irrational.

## 3. Integer gates and uniform death

We detail the circuit because a usual rational clipping formula
or a rational averaging gadget would invalidate the entries
restriction. Denote the register vector by $r\in[-1,1]^m$.
For each guard $i$ write $a_{ik}(r)\le0$ for its integer affine
inequalities and $f_{ij}(r)$ for the integer affine update
coordinates. If there are no branches, use the zero map.
Otherwise choose a positive integer $B$ large enough that
for each pair of different guards, some inequality in the pair
has left side at least $1/B$ at each point of the cube.
Indeed, the maximum of their finitely many left sides has
strictly positive minimum by compactness and disjointness;
compute these minima by rational linear programming.

First allow integer biases. Use
$$
 \phi(t)=\sigma\!\big(\sigma(t)+1-\sigma(\sigma(t)+1)\big)
        =\max(0,\min(1,t)).
$$
Put
$$
 \begin{split}
 D_i &= \sigma\left(B\sum_k\phi(a_{ik}(r))\right),\qquad
 U_i=1-D_i,\qquad V_{ij}=\phi(f_{ij}(r)),\\
 h &=\sigma\left(\sum_i U_i\right),\qquad
 b_j=\sigma\left(\sum_i\min(U_i,V_{ij})\right).
 \end{split}
$$
At most one $U_i$ is positive. Thus $h,b_j\in[0,1]$, and $h=1$
if and only if a guard holds exactly. On such a guard $b$ is
precisely its update. Use the identity
$\min(U,V)=V-1+\sigma(1+U-V)$ on $[0,1]^2$.

Add a clock $z$ in $[-1,1]$ and replace every constant bias $c$
in these formulas by $c z_0$, where $z_0=\sigma(2z)$. Carry
$z,z_0$ as needed. Denote the resulting $h,b$ outputs by
$\widehat h,\widehat b$. These are jointly odd and bounded in
$[-1,1]$, agreeing with $h,b$ whenever $z\ge1/2$. Define
$$
 \begin{split}
 G&=\sigma(2z-z_0),\\
 z'&=\sigma\big(G+\widehat h-\sigma(G+\widehat h)\big),\\
 r'_j&=\sigma\big(\widehat b_j-
                       \sigma(\widehat b_j-2z_0)-\sigma(2z_0)\big).
 \end{split} \tag{1}
$$
Call this map $F$. Its circuit uses only integer linear maps
followed by saturation. For $z>1/2$ the output is exactly
$$
     r'=b,\qquad z'=\max(0,\,2z-1-(1-h)).
$$
For $z<-1/2$ use oddness. When $|z|\le1/2$ the next clock is
zero; from clock zero the full output is zero. Thus any clock
of magnitude strictly below one gives finite death, since while
the magnitude remains above $1/2$ the deficit from one at least
doubles. To avoid death requires an orbit with $z=1$ throughout,
or its joint negative, and hence an infinite legal computation.
Conversely an infinite legal computation with $z=1$ is an orbit
not tending to zero.

In particular every rational point of the cube dies, independent
of the machine. If the machine is mortal, every point eventually
enters $|z|<1/2$; the open preimages of this set under the continuous
iterates of $F$ cover the compact cube. A finite subcover gives
a uniform entry bound, and two further steps kill all points.
This is why arbitrarily small errors near the closed guards do
not provide a counterexample to uniform death.

## 4. Nine layers, then ternary entries

For clarity here is a nine-layer implementation of the bias-free
map on the cube, of variable finite width. A copy of a bounded
coordinate is just a saturation gate with coefficient one.
Carry all named values needed later, including $z,z_0$, through
the intervening layers.

1. Pass the registers and clock and form $z_0$.
2. For every argument $t$ of $\phi$ in the guards and updates
   compute $w=\sigma(t)$, using $c z_0$ for biases.
3. Pass $w$ and compute $\sigma(w+z_0)$.
4. Compute $\sigma(w+z_0-\sigma(w+z_0))$ for all these arguments.
5. Compute $D_i$ and carry all $V_{ij}$.
6. Use $U_i=z_0-D_i$ as linear expressions. Compute
   $\widehat h$ and $\sigma(z_0+U_i-V_{ij})$ and pass $V_{ij}$.
7. Sum and saturate to form $\widehat b_j$ by the minimum identity
   with the bias replacement; also form $G$.
8. Compute $\sigma(G+\widehat h)$, $\sigma(2z_0)$ and
   $\sigma(\widehat b_j-2z_0)$, passing $G,\widehat h,\widehat b,z_0$.
9. Apply the output saturations in (1).

Use a square integer matrix $W$ on the cyclic list of input and
intermediate layers, with the ninth layer returning to the
input block, as in BBKT §6. Each destination receives only its
preceding source block. Thus every initial block reaches the
input block after at most eight steps and subsequently runs $F$
at nine-step intervals. Even arbitrary intermediate blocks
cannot evade this test. The output of the circuit vanishes in
a neighborhood of zero: all saturations there are linear and
the final expressions cancel. Consequently the product of the
nine linear layer matrices from the input back to itself is zero.
For the unsaturated cyclic matrix, from any initial block this
takes at most $8+9$ steps, so $W^{17}=0$.

Each trajectory from rational data stays rational. Hence each
initial block separately dies after reaching the input block,
even in the case of an immortal machine. In the mortal case
there is a common death bound by §3. In the immortal case
initialize the input block with the legal $z=1$ orbit and all
other blocks at zero; the input returns witness nonconvergence.

Finally for each coordinate $j$ of $W$ make
$m_j=\max(1,\max_i |W_{ij}|)$ copies. Write $J$ for the linear
operation of repeating coordinates this way. For **every** output
copy of coordinate $i$, take from the copies of $j$ the first
$|W_{ij}|$ entries with coefficient $\operatorname{sgn}(W_{ij})$,
the rest with coefficient zero. This gives a ternary matrix $A$
with $A J=J W$ and $\operatorname{im}A\subseteq\operatorname{im}J$.
In fact $A^{18}v=A^{17}Jw=JW^{17}w=0$ whenever $Av=Jw$,
so $A^{18}=0$. Saturation commutes with repeating
coordinates. From arbitrary initial copies, after one step they
agree within each group and lie in the cube; rational inputs give
rational common coordinates. Conversely, every orbit of the integer construction in the cube lifts
by $J$. Thus both cases transfer to $f_A$, proving undecidability
and the promise on rational points.

As a check on the distinction, any ternary matrix and rational
initial point with common denominator $q$ stay on the grid
$q^{-1}\mathbb Z^n$, finite after clipping to the cube. In our
construction all these grid trajectories end at zero. Nor can
there be a nonzero **real** periodic orbit: for any proposed
period and clipping itinerary the periodic equations and clipping
inequalities form a rational polyhedron. If it contains a nonzero
orbit it contains a rational nonzero orbit, by fixing one nonzero
coordinate away from zero with a signed rational bound and using
rational feasibility. This contradicts the rational-point promise.
