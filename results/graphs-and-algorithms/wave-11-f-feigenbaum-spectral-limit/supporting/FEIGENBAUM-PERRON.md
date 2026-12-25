# The Perron root of Feigenbaum graphs is asymptotic to 2 sqrt(n)

Candidate response to the scaling question and explicit bound (3.1)
in [Flanagan–Lacasa–Nicosia (2019), §3.2](https://arxiv.org/abs/1903.00754).
The tree-number conjecture in the same paper is already proved in
Flanagan's thesis; it is not the selected claim. The thesis gives
other bounds, not this limit in the sections checked. Continue
checking exact equivalences with the finite Farey graphs.

*(Verification campaign, 2026-12.)* $`F_n`$ is isomorphic to the Farey
graph $`F(n)`$ of Zhang–Comellas (Theoret. Comput. Sci. 412 (2011)
865–875, Def. 2.1), and the tree-number conjecture (source eq. (3.10))
was already settled, before the source, by Zhang–Wu–Comellas, Physica A
391 (2012) 3342–3349 (arXiv:1201.4228), eq. (38):
$`\kappa(F_n)=(2^{n+1}-1)\prod_{i=2}^{n}(2^i-1)^{2^{n-i}}`$. The thesis
statement above could not be checked by the campaign (the thesis was
not accessible).

**Theorem.** For the adjacency spectral radius $`\rho_n`$ of $`F_n`$,

```math
\lim_{n\to\infty}\rho_n/\sqrt n=2,\qquad
\rho_n\le \bigl(\tfrac43n(n+1)(n+2)\bigr)^{1/3}\quad(n\ge1).
```

Here $`F_0`$ is one edge. $`F_n`$ is formed from two $`F_{n-1}`$'s
in series, joining the two outer terminals by one additional edge.
This graph is the dyadic-interval endpoint graph on $`[0,2^n]`$.

## Schur recursion

The endpoint Schur complement of $`xI-A(F_j)`$, when the interior
has been eliminated, is $`\begin{pmatrix}a_j&-d_j\\-d_j&a_j\end{pmatrix}`$
with $`a_0=x,d_0=1`$. Combining two copies, their joint terminal
has diagonal $`2a_j-x`$, since $`x`$ was counted twice. Eliminate
it, and subtract 1 from the off-diagonal for the new outer edge.
Writing $`y_j=2a_j-x`$, obtain

```math
y_{j+1}=y_j-\frac{2d_j^2}{y_j},\qquad
d_{j+1}=1+\frac{d_j^2}{y_j},\qquad y_0=x,\ d_0=1.
```

Positive definiteness of $`xI-A(F_n)`$ is equivalent to all
$`y_0,\dots,y_{n-1}>0`$ and $`a_n>d_n`$, since these are the
recursive interior pivots and final endpoint eigenvalues.

Fix a large constant $`K\ge4`$, and set $`\theta=1+4/K`$.
While $`y_j\ge K`$, induction gives $`1\le d_j\le\theta\le2`$;
this remains true at the first next step even if $`y_{j+1}<K`$.
In that range the squared decrement satisfies

```math
4-4\theta^4/K^2
\le y_j^2-y_{j+1}^2
=4d_j^2-4d_j^4/y_j^2\le4\theta^2.
```

The next iterate is positive if $`y_j\ge K`$. Whenever both
iterates are positive, even below K, the squared decrement is
at least $`2d_j^2\ge2`$, since $`2d_j^2/y_j^2<1`$.

For $`x=(2+\epsilon)\sqrt n`$, choose $`K`$ large so that
$`4\theta^2<(2+\epsilon)^2`$. The squared-decrement upper bound
shows by a first-exit argument that every $`y_j,\ j\le n`$,
stays above K for large n: at the supposed exit its square is
at least $`x^2-4n\theta^2`$, which tends to infinity. Thus
$`a_n=(x+y_n)/2>d_n`$ and $`x>\rho_n`$.

For $`x=(2-\epsilon)\sqrt n`$ with $`0<\epsilon<2`$, suppose
$`x>\rho_n`$. Then $`y_0,\ldots,y_{n-1}`$ remain positive.
Before the first decline below K the number of steps is at most
$`x^2/(4-4\theta^4/K^2)`$; below K there are at most $`K^2/2`$
further positive steps. Choosing K large makes this total
strictly less than $`n-1`$ for large n, a contradiction. This
proves the limit.

## The explicit conjectured bound

Orient the new midpoint edges toward the two older endpoints at
each subdivision, and give the original edge either orientation.
The directed adjacency matrix $`B`$ has row sums at most 2 and
column sums at most $`2n`$ (the maximum total degree is $`2n`$).
Then $`\rho_n\le2\|B\|_2\le4\sqrt n`$, which meets the conjectured
bound for all $`n\ge14`$, as $`n^3\ge 48^2`$. For $`2\le n\le13`$
the exact rational pivot check in [`../checks/verify_feigenbaum_bound_2_13.py`](../checks/verify_feigenbaum_bound_2_13.py) verifies
$`x=n+1>\rho_n`$, which is at most the right hand side because
$`3(n+1)^2\le4n(n+2)`$. The base $`n=1`$ is a triangle and has
equality. Thus the finite part is an exact certificate, not an
eigenvalue estimate from floating point.

The separate simple-spectrum conjecture is not asserted.

## Sharper asymptotic: the constant correction is 2

The same recursion gives

```math
\rho_n=2\sqrt n+2+O(n^{-1/2}).
```

Work at $`x=\rho_n`$. For each $`j<n`$, the interior pivot $`y_j`$
is strictly positive: proper principal submatrices have strictly
smaller top eigenvalue by connected Perron–Frobenius, and hence
the interior of $`xI-A(F_n)`$ is positive definite. The final
endpoint Schur complement is singular with positive off-diagonal
magnitude, so $`a_n=d_n`$.

Fix a sufficiently large absolute K, and let T be the first index
with $`y_T<K`$. Such an index occurs by n for all sufficiently large n:
otherwise $`d_n\le2`$ yet $`a_n\ge x/2>2`$. At the crossing, $`y_T`$
is positive and bounded (the preceding iterate is at least K, and
its decrement at most 8/K). For T≤j<n−1 the positive-pivot
decrements in $`y_j^2`$ are at least 2, so $`n-T=O(1)`$.

For $`2\le j<T`$, the previous two states satisfy
$`y_{j-\ell}=y_j+O(y_j^{-1})`$ for $`\ell=1,2`$, since the
decrements are at most $`8/y`$. From $`d_i\le 2`$ it follows
first that $`d_{j-2}=1+O(y_j^{-1})`$ (trivially if $`j=2`$),
and then that $`d_{j-1}=1+y_j^{-1}+O(y_j^{-2})`$.
The recursion and $`1/y_{j-1}=1/y_j+O(y_j^{-3})`$ now yield

```math
d_j=1+y_j^{-1}+2y_j^{-2}+O(y_j^{-3}).
```

Put $`\Psi(y)=y^2-4y`$. Exactly,

```math
\Psi(y_j)-\Psi(y_{j+1})
=4d_j^2-8d_j^2/y_j-4d_j^4/y_j^2=4+O(y_j^{-3}).
```

In particular the coefficient of $`y_j^{-2}`$ cancels
($`20-16-4=0`$). The first two differences are $`4+O(1)`$.
Before T successive squared values differ by at least 2 and
are at least $`K^2`$; the errors therefore have uniformly
bounded sum by comparison to $`\sum_{i\ge0}(K^2+2i)^{-3/2}`$.
Telescoping and $`n-T=O(1)`$ give $`x^2-4x=4n+O(1)`$.
Taking the positive square root gives the stated remainder.

## Lean verification note

The ranked Lean closure proves this asymptotic and the explicit conjectured bound
without using the Python pivot replay as a premise. The finite rational certificate
is kernel-checked with `decide +kernel`, and the remaining estimates are local Lean
theorems. See [the scope](../../../../formalization/WAVE11-F-SCOPE.md) and
[the strict replay](../../../../formalization/replays/check-wave11-f-cold.sh): 24
modules and 40 allowed-axiom reports.
