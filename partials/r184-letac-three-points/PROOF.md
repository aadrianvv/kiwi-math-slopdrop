# Three-point supports with reduced gap four

> **Archived prior-covered result.** Prior stronger theorem: Alessandro Baravelli, Hexagon 2611.00674v2, 20 Nov 2026, Theorem 1 covers any nonnegative monic trinomial factor A of a binary product AB, with arbitrary exponents and unrestricted second factor. R184 A=1+az^4+z^n, 0<a<1 is a special case, contradiction. Own first commit a0afc4cb6ebf26d65f65ded304534db93a78ae9a on 12 Dec 2026 21:13:34 UTC. The manuscript is retained as historical draft, not a novel ranked contribution; prior proof not re-audited here. [Prior theorem](https://hexagonmath.org/pdf/2611.00674v2).


*Proposed proof · 12 December 2026 · requires the exact finite check below*

The theorem in [the three-point draft](../r183-letac-an-isolated-point/trinomials.md) extends to **smaller
reduced gap four**, for every larger gap. We use its normalization, notation
and small-root construction. This is a further special case of
[Green's Problem 28](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf).

It suffices to exclude a finite binary product
$$
F=(1+a z^4+z^n)Q,\qquad
f_i=q_i+a q_{i-4}+q_{i-n},\quad 0<a<1,
$$
where $Q$ is nonnegative, $q_0=1$, and $n\ge9$ is odd.
As before, all $q_i\le1$ and negative indices give zero.

## 1. Four starts forming two pairs

Label the residue classes modulo four by $0,n,2n,3n$. By a start we mean
the first one of $F$ in that class. As in the three-point proof, the
first two classes start at $0,n$ respectively, $q_n=0$, $q_4=1-a$ and
$q_{n+4}=a$. Whenever a class has started with cofactor coefficient one
and receives no contribution from the preceding class, its cofactor
coefficients stay strictly positive by the iteration $u\mapsto1-au$.

The third class starts at some $s\equiv2\pmod4$, with $2\le s\le2n+4$
since $q_{n+4}>0$. If $s\le 2n$, then $q_{s-n}=0$, so $q_s=1$.
If $s=2n+4$, then $q_s=1-a>0$.

The fourth class starts at **exactly** $s+n$. In fact $q_s>0$ forces a
start no later. An earlier start $j$ would give $q_j=1$ since $j-n<s$,
forcing $q_{j+n-4}=0$. But the zero class receives no contribution from
the fourth class until $j+n$, so $q_{j+n-4}>0$ by iteration.

No class has dropped a digit by $3n+4$. Here are details accounting for
the delayed starts.

* The zero class has strictly positive cofactor coefficients below
  $s+2n$. At $s+2n$ it receives the first possible contribution from
  the fourth class. If $s+2n<2n+4$, then $s=2$ and $q_{s+n}=0$
  since $q_s=1$. Thus its cofactor stays positive at all multiples of
  four below $2n+4$.
* For indices $i\equiv n$ with $n+4\le i\le 2n+4$, we have
  $0<q_i\le a$. Indeed $q_{i-n}\ge1-a$ by the initial iteration,
  giving the upper bound. For positivity write
  $q_i=a(q_{i-n-4}-q_{i-4})$ and induct from $q_n=0$.
  Here $a<1/2$, since $q_{n+8}=a(1-2a)\ge0$ and the algebraic
  integer $a$ cannot equal $1/2$. These formulas at $n+4,n+8$ follow
  directly from $q_4=1-a$ and $q_8=1-a+a^2$.
* The third class iterates from its start up to $2n$ if it starts that
  early. From $2n+4$ through $3n+4$ it receives a strictly positive
  contribution at most $a$ from the second class. Its cofactor is then
  at least $1-2a>0$. Consequently the fourth class receives positive
  contributions from its start through $3n+4$.
* To finish the first two classes, the fourth class through index $2n+4$
  receives only the initial third-class iteration, if it has started.
  Its cofactor is zero at $s+n$ and strictly positive thereafter in this
  range, by the same calculation as for the second class with origin
  shifted by $s$. Thus the zero class, after its initial iteration,
  still has product digit one through $3n+4$ (at $s+2n$ use its own
  preceding positive cofactor). Its cofactor is positive also at
  $s+2n$ if this index is in range. This gives positive incoming
  coefficients to the second class through $3n+4$ after its start.

Thus if $N$ is the first index above $3n+4$ with $f_N=0$, we have
$$
(1-z^4)F=(1+z^n)(1+z^s)+\sum_{j\ge N}d_j z^j,
\qquad |d_j|\le1. \tag{1}
$$

## 2. Two choices of direction

As in [Section 2 of the three-point proof](../r183-letac-an-isolated-point/trinomials.md), some
$1+c z^4+z^n$ divides $F$ with $|c|>1$. Write $m=n/4$ and put
$$
L=\begin{cases}(\log m)/3&m<10,\\ 3(\log m)/5&m\ge10,\end{cases}
\qquad r=e^{-L/n}.
$$
For $n\ge11$, among the four directions with $ce^{4i\theta}=-|c|$
choose two adjacent ones for which $e^{in\theta}$ lies in the closed
left half-plane. They exist since $n$ is odd. Their $s$th powers are
opposite, so one choice has $\Re(e^{is\theta})\ge0$.

In this direction the construction in that section gives a root $z$ with
$|z|\le r$ and angular change from $\theta$ at most $\pi/(2n)$.
Indeed its only required inequalities, with angular tolerance $\pi/2$,
are
$$
\sqrt{L^2+(\pi/2)^2}\le m e^{-L},\qquad
m\tan(\pi/(2m))\le m e^{-L}.
$$
They hold at $m=11/4$ and $m=10$ with the respective definitions of $L$.
They persist in each range since the derivative of the first left side
in $\log m$ is smaller than that of the right side, and the second
left side decreases.

If $s\le n/2$, then $s\arg z$ is within $3\pi/4$ of zero
modulo $2\pi$, giving $|1+z^s|\ge1/\sqrt2$.
If $s>n/2$, the radial estimate gives $|1+z^s|\ge1-e^{-L/2}$.

At any such root, (1) gives
$$
|1+z^s|<\frac{r^{N-4}}{1-r}\le e^{-L(N-4)/n}(1+n/L). \tag{2}
$$

For $m\ge10$, since $N>3n+4$, the right side is at most
$m^{-9/5}(1+20m/(3\log m))$, a decreasing function below $0.48$
at $m=10$. Both lower bounds exceed $0.49$, a contradiction.
For $11/4\le m<10$, if $N\ge18n+4$ the upper bound is at most
$m^{-6}(1+12m/\log m)$, decreasing from less than $0.08$.
Both lower bounds exceed $0.15$.

Finally if $n=9$, choose the one direction with angular tolerance $\pi/4$
instead. The construction works because at $m=9/4$,
$\sqrt{L^2+(\pi/4)^2}<m e^{-L}$ and $\tan(\pi/9)<e^{-L}$.
Since $s\ge2$, we have $|1+z^s|\ge1-r^2>0.058$.
If $N\ge25n+4$, (2) gives an upper bound below $0.04$.

## 3. Finite check

It remains to consider odd $9\le n<40$, all $s=2,6,\ldots,2n+4$,
and $3n+4<N<18n+4$ (replace $18$ by $25$ for $n=9$).
By (1), below $N$ each class has a one exactly from its prescribed start
onwards. Compute $q_i$ up to $N-1$ by the recurrence in Section 1 as
integer polynomials in $a$. Nonnegativity forces $q_{N-n}=q_{N-4}=0$.
The [exact check](checks/four.py) rules out a common root in $(0,1)$ for
each candidate by polynomial gcd and real-root counting as in the
three-point draft. Run `python3 partials/r184-letac-three-points/checks/four.py` from
the repository root with SymPy 1.14.0.
