# Disjoint increments, exact pulse tests, and separation of the variation bounds

Companion to the [finite sample criteria](PROOF.md). Research draft. Proposed proof, not externally reviewed.

Continue with $X=A_p$, $1<p<2$, or $X=W_2^\lambda$, $0<\lambda<1/2$. In the first case set $\lambda=1/p-1/2$. Put
$$
q=\begin{cases}p,& X=A_p,\\2,&X=W_2^\lambda.\end{cases}
$$
For a list $a_1\ge a_2\ge\cdots\ge0$ (append zeros when finite), define
$$
L_X(a)=
\begin{cases}
\displaystyle\sum_{M\ {\rm dyadic}}\sqrt M\, a_M^{p/(2-p)},&X=A_p,\\[3pt]
\displaystyle\sum_i a_i^{1/\lambda},&X=W_2^\lambda.
\end{cases}
\tag{1}
$$
Dyadic means $1,2,4,\ldots$.

**Theorem 3.** If $f\in C(\mathbb T)$ is stable in $X$, then
$$
\sup_{\mathcal I} L_X\big((|\Delta_I f|)_{I\in\mathcal I}^{*}\big)<\infty,
\tag{2}
$$
where $\mathcal I$ ranges over finite families of arcs with disjoint interiors, $\Delta_I$ is endpoint difference and the star indicates decreasing rearrangement. For $A_p$ this is a Lorentz variation condition: in the usual dyadic rearrangement notation the exponents are $(1/\lambda,1/(2\lambda))$.

A **pulse function** is continuous, zero off the union of disjoint open arcs, and on each arc rises monotonically from zero to a height and falls monotonically back to zero. Arcs may have shared endpoints. Let $a$ be the decreasing rearrangement of the heights, ignoring zero pulses. Only finitely many can exceed a fixed positive threshold by uniform continuity.

**Theorem 4.** A pulse function is stable in $X$ if and only if $L_X(a)<\infty$. This is independent of the order, locations, widths and particular unimodal shapes.

**Theorem 5.** For general continuous real functions, (2) is necessary but not sufficient. In fact for each $X$ there are a stable and a nonstable example both satisfying (2) and both having
$$
V_2(f,n):=\sup_{\#\mathcal I=n}\left(\sum_{I\in\mathcal I}|\Delta_I f|^2\right)^{1/2}
\asymp \frac{n^{1/2-\lambda}}{(\log(2+n))^{1/q}} .
\tag{3}
$$

[V. V. Lebedev, Izv. Math. 74:2 (2010), Theorems 6 and 7](https://www.mathnet.ru/eng/im2745) gives the necessary growth $V_2(f,n)=O(n^{1/2-\lambda})$ and the sufficient condition
$$
\sum_{n\ge1}\frac1n\left(\frac{V_2(f,n)}{n^{1/2-\lambda}}\right)^q<\infty.
\tag{4}
$$
Thus (4) is not necessary, and even the order in (3), strictly below his necessary bound, does not decide stability. The refinement (2) implies his necessary bound: in either case $a_i\le C i^{-\lambda}$ for every list of increments. It is strictly stronger: pulses of heights $i^{-\lambda}$ meet his growth bound but fail (2), as also follows from the estimates below. Neither theorem here concerns the separate Fourier multiplier stability problem.

## 1. Disjoint increments

By §1 of the [main note](PROOF.md), finite ordered steps of values of a stable $f$ have uniformly bounded $X$ norm, with arbitrary cell lengths. Work first with disjoint intervals not crossing $0$. Sort their increment sizes in decreasing order $a_i$, but construct steps by placing successive slots according to the **original spatial order** of the intervals. In each slot use first the value at the left endpoint of its interval and then the value at the right endpoint. This is always an ordered step of values of $f$. If the slots occupy less than the whole circle, complete the step with a final constant $f(1)$.

For $W_2^\lambda$ let $Z=\sum_i a_i^{1/\lambda}$, omitting zero increments and assuming $Z>0$. Use slots of lengths $w_i=a_i^{1/\lambda}/Z$, switching values at the midpoint of each. Integrating the squared differences between the two halves of each slot with weight $|x-y|^{-1-2\lambda}$ and using §3 of the main note gives
$$
C(f)\ge c_\lambda\sum_i a_i^2 w_i^{1-2\lambda}=c_\lambda Z^{2\lambda}.
$$

For $A_p$ put $\theta=p/(2-p)$ and write $Z=\sum_M\sqrt M\,a_M^\theta$ over the dyadic ranks with positive $a_M$. Assume $Z>0$. Take rank blocks $(M/2,M]$ for these $M$ (including the single rank $1$ for $M=1$), ignoring unused ranks. In a block $M$ give each slot length
$$
w_M=\frac{\eta\,a_M^\theta}{\sqrt M\,Z},
$$
where $\eta>0$ is a small absolute constant, say $1/100$. The total length is at most $\eta$, and $w_{2M}\le w_M/\sqrt2$ whenever both occur. In each slot independently switch from left to right value either a quarter or three quarters of the way through, with equal probabilities.

For a positive integer $k$ satisfying
$$
\frac1{2w_M}\le k\le\frac{2}{3w_M},
\tag{5}
$$
the two possible contributions from a slot of block $M$ to coefficient $k$ have difference of modulus at least $c a_M w_M$: they differ by the increment times the integral of the character over the middle half, of magnitude $|\sin(\pi k w_M/2)|/(\pi k)$. The centered coefficient is a sum of independent signs times half these complex differences from all slots. Khintchine's inequality gives a lower bound $c_p M^{p/2}a_M^p w_M^p$ for its expected $p$-th power in modulus, since the chosen block alone has at least $M/2$ slots. Here one can derive the lower estimate by interpolation of the second and fourth moments, the latter at most three times the square of the second. Passing back to the uncentered coefficient loses at most $2^p$ by the triangle inequality and Jensen.

The bands (5) are disjoint because $4/3<\sqrt2$, and each contains at least $c/w_M$ integers. Summing the expected bounds and using uniformity over all the step choices gives
$$
C(f)\ge c_p\sum_M M^{p/2}a_M^p w_M^{p-1}
=c_p\eta^{p-1} Z^{2-p}.
$$
This proves (2) also in the $A_p$ case. At most one interval may cross $0$ in its interior; omitting it and reinserting an increment bounded by $2\|f\|_\infty$ changes the estimates only by fixed factors and an additive constant. In the dyadic sum for $M\ge2$, the reinserted list's $M$-th size is at most the shorter list's $(M/2)$-th. This proves Theorem 3. Taking intervals from one end to the peak of each pulse proves necessity in Theorem 4.

## 2. Sufficiency for pulses

Consider $g=f\circ h$ for any homeomorphism and let $\ell_i$ be the lengths of the transformed pulse arcs, indexed in order of decreasing height. Write $g_i$ for the individual pulses, extended by zero. For $0<u\le1$,
$$
\|g(\cdot+u)-g\|_2^2
\le 2\sum_i\|g_i(\cdot+u)-g_i\|_2^2
\le C\sum_i a_i^2\min(\ell_i,u).
\tag{6}
$$
Pointwise at most two pulses contribute to the difference. Each individual bound follows from its $L^2$ size, or by combining the supremum difference bound $a_i$ with the $L^1$ translation estimate $2u a_i$ from total variation $2a_i$ (integrate the variation of the moving arcs).

For $W_2^\lambda$ integrate (6) against $u^{-1-2\lambda}du$ and use Hölder:
$$
D_\lambda(g)^2\le C_\lambda \sum_i a_i^2\ell_i^{1-2\lambda}
\le C_\lambda\left(\sum_i a_i^{1/\lambda}\right)^{2\lambda}.
$$
This suffices by §3 of the main note.

For $A_p$ let $S_M=\sum_{M\le i<2M}\ell_i$, so $\sum_M S_M\le1$. On the frequency band $N\le|k|<2N$ take $u=1/(4N)$ in (6). The character difference factors have modulus at least $\sqrt2$, so by Parseval
$$
\sum_{N\le|k|<2N}|\widehat g(k)|^2\le C\sum_M a_M^2\min(S_M,M/N).
$$
By Hölder on each frequency band and subadditivity of the $p/2$ power,
$$
\sum_{k\ne0}|\widehat g(k)|^p
\le C_p\sum_M a_M^p\sum_{N\ {\rm dyadic}}N^{1-p/2}\min(S_M,M/N)^{p/2}.
$$
For $S_M>0$, splitting at $N=M/S_M$ and summing geometric series with exponents $1-p/2>0$ and $1-p<0$ bounds the inner sum by $C_p M^{1-p/2} S_M^{p-1}$. Thus
$$
\sum_{k\ne0}|\widehat g(k)|^p
\le C_p\sum_M\big(\sqrt M\,a_M^{p/(2-p)}\big)^{2-p}S_M^{p-1}
\le C_p L_X(a)^{2-p}.
$$
This proves Theorem 4.

## 3. Identical variation orders, opposite stability

For any pulse function,
$$
\left(\sum_{i\le n}a_i^2\right)^{1/2}
\le V_2(f,n)\le C\left(\sum_{i\le n}a_i^2\right)^{1/2}
\tag{7}
$$
for infinite positive lists. The lower bound uses rising intervals. For the upper bound only pulses at the $2n$ endpoints can contribute. At most two contribute to each increment; the sum of squared increments of an individual pulse on disjoint intervals is at most $4a_i^2$ by total variation. Summing proves (7).

Take continuous triangular pulses of heights $a_i=i^{-\lambda}(\log(2+i))^{-1/q}$ on disjoint intervals, zero elsewhere. This is continuous by uniform convergence of the tails to zero. It satisfies (3) by (7) and dyadic summation since $2\lambda<1$. The sequence test (1) holds: for $W_2^\lambda$ it reduces to convergence of $\sum_i i^{-1}(\log(2+i))^{-1/(2\lambda)}$; for $A_p$ the dyadic-index series is bounded by a constant times $\sum_{j\ge1}j^{-1/(2-p)}$. Thus it is stable.

For a nonstable example use the classical Rudin–Shapiro recursion
$$
P_0=Q_0=1,\qquad
P_{j+1}=P_j+z^{2^j}Q_j,\qquad Q_{j+1}=P_j-z^{2^j}Q_j .
$$
Both polynomials have sign coefficients at all degrees $0,\ldots,2^j-1$, and on the unit circle $|P_j|^2+|Q_j|^2=2^{j+1}$. Set $z=e^{2\pi i x}$ and
$$
F(x)=\sum_{j\ge1}2^{-j(\lambda+1/2)}j^{-1/q}
\operatorname{Re}\big(z^{2^j}P_j(z)\big).
$$
This converges uniformly by the supremum bounds. The positive frequencies on $[2^j,2^{j+1})$ have modulus $2^{-j(\lambda+1/2)}j^{-1/q}/2$. For $A_p$ the $p$-th power cost on each block is comparable to $1/j$; for $W_2^\lambda$ the weighted square cost is likewise comparable to $1/j$ with its corresponding $q$. Thus $F$ fails even for the identity.

For $0<u\le1/2$,
$$
\|F(\cdot+u)-F\|_\infty
\le C\sum_{j\ge1} 2^{-j\lambda} j^{-1/q}\min(1,2^j u)
\le C' u^\lambda (\log(2/u))^{-1/q}.
$$
The first inequality uses the polynomial derivative bound $C2^j$ times the supremum on each complex block (Cauchy's estimate on disks of radius $2^{-j}$ and the reciprocal polynomial suffice). The second follows by splitting at $\log_2(1/u)$ and summing the two geometrically dominated series. For disjoint intervals the $i$-th largest absolute increment is therefore at most $C i^{-\lambda}(\log(2+i))^{-1/q}$: fewer than $i$ arcs can have length $>1/i$. This proves (2) and the upper bound in (3).

For the lower bound, put $N=2^{j+1}$. The average over a common shift of the sum of squared increments on the $N$ equal arcs is $N\|F(\cdot+1/N)-F\|_2^2$. Restricting Parseval to the first half of the positive frequency block at $2^j$ bounds this below by $cN^{1-2\lambda}j^{-2/q}$, since the translation factors are bounded away from zero there. Thus (3) holds on dyadic $N$ and hence for all large $n$ by monotonicity of the supremum (one can shorten intervals arbitrarily little to insert extra ones). This proves Theorem 5.
