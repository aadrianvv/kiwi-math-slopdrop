# Undecidability with an invertible, strictly stable rational matrix

> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/r201.md). This is an internal review of a proposed proof, not a formal verification or external peer review.

This companion to the [fixed-dimension theorem](PROOF.md) addresses
the invertible-matrix clause of [Blondel, Bournez, Koiran and
Tsitsiklis, JCSS 62 (2001), §8, question 2](https://web.mit.edu/~jnt/www/Papers/J085-01-vb-satur.pdf#page=20).
Their entries-restricted clause is treated [separately](TERNARY.md).
Let $\sigma$ clip coordinates to $[-1,1]$. The initial points range
over the real unit cube or equivalently over the whole real space.

**Theorem.** In fixed dimension $179\,358$, even under the promise
that the rational matrix $A$ is **invertible** and has spectral radius
strictly less than one, deciding global convergence of
$x\mapsto \sigma(Ax)$ to zero is undecidable. Hence global asymptotic
stability is undecidable there too. Mortality and nilpotence are
impossible with invertible $A$ in positive dimension, since the
preimage of zero is just zero.

Simply perturbing a singular simulator does not justify this
claim: tiny errors could spoil an infinite computation or sustain
an invalid one. The construction below cancels perturbations
**exactly** on every trajectory that keeps its clock high forever.
All other trajectories are forced into a controlled local basin.

## 1. Data from the fixed-size construction

Use the matrix $W$ of [the preceding proof](PROOF.md) for the
given machine. Its dimension is $n=59\,786$, it satisfies $W^{41}=0$,
and its $L=21$ layers are numbered $0,\ldots,L-1$ cyclically.
Here layer zero is the 18-dimensional input $(r,z)$ and after $L$
steps under $y\mapsto\sigma(Wy)$ its return map is $F$.
For each $0\le j<L$ let $S_j$ be the partial circuit from layer
zero through $j$ layers, $S_0$ being the identity. Each layer has a
particular scalar coordinate $c_j$:

* $c_0=z$;
* for $1\le j\le L-2$, $c_j$ is the carried $z_0=\sigma(2z)$;
* $c_{L-1}$ is the carried $G=\sigma(2z-z_0)$ in the last
  intermediate layer of width 54.

Consequently if $|z|\ge3/4$, then
$|c_j(S_j(r,z))|\ge1/2$ for **all** $j$.
Here $c_j$ is just a coordinate projection, and the statement is
about the unperturbed partial circuit on the cube.

Recall also the three exact properties of $F$:

1. If $|z|\le1/2$, the next clock is zero; input with zero clock
   maps to the zero vector.
2. For $|z|>1/2$, the next magnitude is at most $2|z|-1$.
3. If the machine is mortal, $F$ is nilpotent on the cube.
   Otherwise it admits an orbit with $z=1$ at every time.

## 2. An invertible perturbation with paired coordinates

Let $K$ be the integer $n$-by-$n$ matrix whose every output
coordinate in layer $j$ equals four times the clock coordinate of
layer $j-2$ (indices modulo $L$). Adjoin two vectors $u,v$ each
of dimension $n$. For a rational $\varepsilon>0$ use the update
$$
 \begin{split}
    y'&=\sigma(Wy+\varepsilon(u+v)),\\
    u'&=\sigma(Ky+\varepsilon y),\\
    v'&=\sigma(-Ky+\varepsilon v).
 \end{split} \tag{1}
$$
This is a single saturated linear map $T_\varepsilon$ with matrix
$A_\varepsilon$. For $0<\varepsilon<1$ rational, $K+\varepsilon I$
is invertible since every rational eigenvalue of an integer matrix
is integral. A kernel vector of $A_\varepsilon$ therefore has $y=0$
by the second block, $v=0$ by the third, and $u=0$ by the first.
Thus $A_\varepsilon$ is invertible.

At zero perturbation $A_0^{42}=0$: its first block row produces
$W^{42}y$ after 42 steps, the other block rows $\pm KW^{41}y$.
Put
$M=\max(2,\|A_0\|_\infty+2)$ using the induced matrix norm, and
$\rho_0=M^{-42}$. Effectively choose rational $0<\varepsilon<1/100$
so small that
$$
  84\varepsilon M^{41}\le1/2,\qquad
  2\varepsilon \sum_{j=0}^{5L-1}M^j < \min(1/100,\rho_0).
 \tag{2}
$$
There is no machine runtime in this choice. Indeed
$\|A_\varepsilon-A_0\|_\infty\le2\varepsilon$, so telescoping
the 42nd powers gives $\|A_\varepsilon^{42}\|_\infty\le1/2$.
In particular the linear matrix is strictly stable. The cube of
radius $\rho_0$ in sup norm is in a basin of convergence: the
first 42 steps there are linear since $\|A_\varepsilon\|_\infty\le M$,
after which the radius at least halves. Repeating bounds the state
after $42k+j$ steps, $0\le j<42$, by $2^{-k}M^j$ times the initial
norm. This also proves Lyapunov stability.

Coordinatewise saturation is nonexpansive in sup norm. Thus from
any point $p$ of the full unit cube,
$$
 \|T_\varepsilon^k(p)-T_0^k(p)\|_\infty
 \le 2\varepsilon\sum_{j=0}^{k-1}M^j
 <\min(1/100,\rho_0)\qquad(1\le k\le5L).
 \tag{3}
$$
This follows by induction since the states stay in the cube.

## 3. A persistently high clock is an exact computation

At integer time $t$ write $y_j(t)$ for the block in layer $j$
and $z(t)$ for the clock in layer zero. The $y$ part of $T_0$
evolves independently of $u,v$.
Start with any state in the full cube. For each residue class of
time modulo $L$ consider its layer-zero returns. By (3) and properties 1–2, if $|z(t)|\le3/4$, then
$|z(t+L)|<1/2+1/100<3/4$. Hence along a given residue either
the clock eventually stays low or it is high ($>3/4$ in magnitude)
forever.

Suppose one residue stays high. For each of its times $t$,
(3) compares $y_j(t+j)$ to $S_j(y_0(t))$, so
$$
    |c_j(y_j(t+j))|> 1/2-1/100,\qquad 0\le j<L.
$$
Consider the update from layer $j$ at time $t+j$ to layer
$j+1$ at time $t+j+1$, with cyclic indices. The entries of
$u,v$ **used** in that update are those in layer $j+1$
at time $t+j$. By (1) they were formed one step earlier from
opposite copies of four times the clock in layer $j-1$ at
time $t+j-1$, plus errors at most $\varepsilon$. For $j=0$
use the last layer of the **preceding** return in this high
residue, so only the first return need be omitted. The magnitude
of the common clock term exceeds $4(1/2-1/100)$; the entries
of $u,v$ therefore saturate to opposite signs. They cancel
exactly. This holds at every one of the $L$ updates of the
chosen traversal, independently of the other residues.
It follows that on this residue, after the first return,
$y_0(t+L)=F(y_0(t))$ exactly. Such an infinite high orbit is
impossible for a mortal machine.

For a mortal machine, therefore, after some time $t_*$ all
layer-zero clocks are low. Start an unperturbed comparison at the
full state at $t_*$. During the first $L$ times $0,\ldots,L-1$
of this comparison every layer-zero clock has magnitude at most
$3/4+1/100<4/5$ by (3). These times account for every initial
layer reaching layer zero. Under $F$ a clock of magnitude at
most $4/5$ has successive bounds $3/5,1/5,0$, and the fourth
return is the zero vector. Thus all unperturbed $y$ blocks
are zero by step $5L-1$, and both auxiliary vectors too by step
$5L$. By (3) the actual trajectory is now within the local basin
of §2. This proves global convergence, including from arbitrary
real points since the first step enters the cube.

## 4. Nonconvergence in the other case

Given the $z=1$ orbit of $F$, take its first point $p$. Initialize
every layer $j$ of $y$ to $S_j(p)$, and every entry of $u,v$ to
$+1,-1$, respectively. Every layer clock is then $+1$.
Under the unperturbed cyclic evolution each layer always contains
a partial circuit value $S_j(F^k(p))$ for some $k\ge0$: advancing
one layer preserves this form and wrapping increments $k$.
All clocks therefore remain $+1$. In (1) the two auxiliary vectors
stay saturated at opposite signs and cancel, so induction gives
that same exact evolution for the perturbed system. This orbit
does not converge to zero. The two cases decide Turing-machine
mortality if either of the stated decision procedures exists,
a contradiction.
