# The discrepancy exponent for every positive power of the logarithm on divisors

Research draft, 14 December 2026. Proposed proof, pending independent review.

## 1. The exponent

Let $\tau(n)$ count positive divisors, and put
$$
F(s)=s^\alpha\quad (s\ge0),\qquad
\Delta(n)=\sup_{0\le u\le v\le1}
\left|\#\{d\mid n:\ u<\{F(\log d)\}\le v\}-(v-u)\tau(n)\right|.
$$
As in G. Tenenbaum, [*Uniform distribution on divisors and Behrend sequences*, L'Enseignement Mathématique 42 (1996), 153–197, author PDF p. 13, conjecture after (2.19)](https://tenenb.perso.math.cnrs.fr/PPP/Udd%2BBehrend.pdf#page=13), let $\ell(\alpha)$ be the infimum of real $\xi$ such that $\Delta(n)<\tau(n)^\xi$ on a sequence of logarithmic density one. The conjectured value is $\max\{0,1-\alpha/(1-\log 2)\}$, with the case $\alpha=1$ singled out for attention.

**Theorem.** For all fixed $\alpha>0$,
$$
\boxed{\displaystyle
\ell(\alpha)=
\begin{cases}
1-\alpha/2,&0<\alpha<1,\\
\log(4/\pi)/\log 2,&\alpha=1,\\
1/2,&\alpha>1.
\end{cases}}
$$
This contradicts the proposed formula at every positive $\alpha$. The linear case has its own proof, in the companion [*The log-divisor discrepancy exponent is positive*](PROOF.md). Below assume $\alpha\ne1$. Write
$$
X=\log N,\quad t=\log X,\quad q=\min(\alpha,1),\quad
b=\log 2,\quad \rho=1-q/2 .
$$
We prove, with $n\le N$ sampled with weights proportional to $1/n$, for each $\epsilon>0$,
$$
\Pr(\Delta(n)\ge\tau(n)^{\rho+\epsilon})\to0,\qquad
\liminf_{N\to\infty}\Pr(\Delta(n)>\tau(n)^{\rho-\epsilon})>0.
\tag{1}
$$
These are exactly sufficient to determine the infimum. The second assertion does not claim a density-one lower bound.

The main mechanism is as follows. At $\alpha<1$, the scale $\log p\asymp X^{1-\alpha}$ separates the primes which can be made coherent from those producing oscillation. For $\alpha>1$ we can use almost all the prime factors as oscillating labels. In a fourth moment the surviving labels have a constrained incidence pattern among the four divisors. The two crossed pair types bring a mixed oscillation gain which just needs the strict inequalities $\log(3/2)<1/2<\log 2$.

## 2. Sampling and smooth scales

Take independent geometric valuations with $\Pr(V_p\ge a)=p^{-a}$ for primes $p\le N$ and nonnegative integers $a$. The law of their product $n=\prod p^{V_p}$ conditional on $n\le N$ is the desired logarithmic sampling. The conditioning probability is
$$
\prod_{p\le N}(1-1/p)\sum_{n\le N}1/n\ \longrightarrow e^{-\gamma_{\rm E}}>0
$$
by Mertens' product theorem. We work **before** this conditioning: for the upper bound we may discard any samples already known to have $n>N$, whereas for the lower bound we ensure $n\le N$ on the event used.

Let
$$
L=\begin{cases} X^{1-\alpha},&0<\alpha<1,\\ t^4,&\alpha>1.\end{cases}
$$
Constants $A\ge1$ and $H\ge3$ will be fixed. Put
$$
m=\lfloor\log(X/(AL))\rfloor-H,\qquad P_j=AL e^j\quad (1\le j\le m)
$$
with $H$ integral. Thus $m=qt+O(\log t)$ and
$e^{-H-1}X<P_m\le e^{-H}X$. Choose a smooth nonnegative $\psi$ supported on $[-1,1]$ whose integer translates sum to one, for instance by normalizing a smooth bump positive on $(-1,1)$ by its sum of translates. In particular $\int\psi=1$.

Fix a further constant $0<\delta<1$. Above $y=\exp(\delta L)$ replace the geometric counts by independent Poisson counts of means $1/p$ at total variation cost $O(\sum_{p>y}p^{-2})=o(1)$. Split each count independently into scales $j$ with probabilities $\psi(\log(\log p/P_j))$ and a residual category with the remaining probability. The supports lie above $y$ and below $N$. Thus each scale count $k_j$ is independent Poisson of mean
$$
\sum_p p^{-1}\psi(\log(\log p/P_j))=1+O(\exp(-c\sqrt{P_j})).
\tag{2}
$$
Conditionally on the counts, the scale labels are independent primes with probabilities proportional to these summands. Let $c_0$ be the **core integer**, the product of the prime powers up to $y$ and of all residual labels, independent of the scale samples. Denote by $K=\sum k_j$ the number of scale labels. With probability $1-o(1)$ no prime above $y$ occurs twice. On this event
$$
n=c_0\prod_{i=1}^K p_i,\qquad \tau(n)=\tau(c_0)2^K,\qquad
\log d=\log a+\sum_{i\in S}x_i,\quad x_i=\log p_i,
$$
uniquely for each divisor, with $a\mid c_0$ and $S\subseteq[K]$. In moment estimates use this labeled description formally even on repeats; transfer only probabilities after removing repeats.

Uniformly for the counts and cores used below, one can replace each log label $x_i$ from scale $j$ in conditional Fourier moments by the continuous law
$$
\psi(\log(x/P_j))\,dx/x .
\tag{3}
$$
Here is the precise justification. The classical prime number theorem with error $O(u e^{-c\sqrt{\log u}})$ and partial summation give (2) and replace the expectation of a test function on $[P_j/e,eP_j]$ by (3) with error $\ll (1+\|f\|_\infty+\|f'\|_\infty)P_j^2 e^{-c'\sqrt{P_j}}$, decreasing $c'>0$ if needed. We use phases with at most four signed terms $hF(\log a+\sum_{i\in S}x_i)$, $1\le h\le X^2$, and the exponential $e(u)=\exp(2\pi i u)$. The core has $\log c_0\le X$, there are $O(t)$ labels, and the derivatives of these exponentials in any active variable have size $X^{O_\alpha(1)}$: their arguments of $F$ are at least $P_j/e$ in the terms depending on it. Terms not depending on that variable are constant, including possible $F(0)$. Since $P_j\ge L\ge t^4$ eventually, the error is smaller than any fixed power of $X^{-1}$, even after replacing all variables one at a time. All moments summed below have at most $X^{O(1)}$ terms, as we restrict to cores with $\tau(c_0)\le X^2$ and $K\le2t$. Thus negligible errors in Fourier moments can be suppressed. This replacement is not a total variation assertion about the labels.

## 3. Profiles

Fix $\eta=1/10$. For $K_j=\sum_{l\le j} k_l$, $K_0=0$, impose
$$
\begin{split}
|K_j-j|&\le\eta j+C_0,\\
|K-K_j-(m-j)|&\le\eta(m-j)+C_0\qquad(0\le j\le m).
\end{split}
\tag{4}
$$
For any desired failure probability these hold with at least the complementary probability, for a sufficiently large constant $C_0$. Indeed (2) has total error $o(1)$, and Poisson exponential bounds give $O_\eta(e^{-c_\eta(l+C_0)})$ for a violation at length $l$ from either end, summable in $l$. We can also require $|K-m|\le t^{2/3}$ at cost $o(1)$. All labels subject to (4) have
$$
\sum_i x_i\ll_{C_0} P_m
$$
by summing the upper suffix bound against a geometric series. Choose $H$ sufficiently large depending on $C_0$ that the sum is at most $X/2$. Some label has $x_i\ge c_1 X$, with a fixed $c_1>0$ depending only on $H,C_0$: take a suffix of fixed length larger than $(C_0+1)/(1-\eta)$. In particular $c_1$ need not depend on $A$.

For the upper bound take $A=1$ and $\delta=1/2$. We may restrict to $\log c_0\le X$. With probability $1-o(1)$ under the unconditioned sampling,
$$
\log\tau(c_0)=b(1-q)t+o(t).
\tag{5}
$$
Indeed primes below $y$ have reciprocal sum $(1-q)t+O(\log t)$, the distinct count there has variance $O(t)$, and repeated factors have bounded expected number. Above $y$ the residual Poisson mass is $O(1)$ since the full reciprocal sum there is $m+O(1)$ and (2) applies. For definiteness the fluctuation tolerance in (5) can be $O(t^{2/3})$.

For the lower bound fix $C_0$ so the profile event has probability at least $3/4$ eventually, and choose $H$ as above. Require that **no** residual labels occur above $y$. This costs only a constant factor in probability for fixed $A,\delta,H$, independently of both the core below $y$ and the scale labels. We impose extra core conditions in §§5–6. In all cases (5) then holds with probability tending to one for the small-prime core, and $\log c_0\le X/2$ on the lower event, ensuring $n\le N$.

## 4. Oscillation and second moments

Condition on the core and profile. Use (3) throughout the moment computations. For any mask $S$ and core divisor $a$, write
$$
s(a,S)=\log a+\sum_{i\in S} x_i,\qquad
T_h=\sum_{a\mid c_0}\sum_{S\subseteq[K]}e(hF(s(a,S))).
$$
All arguments $s$ are bounded by $2X$.

We record an integration-by-parts observation. Suppose the phase is a signed sum of at most four functions $F(s)$, and along a coordinate direction or the difference of two coordinate directions all nonzero signed derivatives have the same sign. Take $P$ to be the smaller relevant label scale (the sole scale in the one-coordinate case). If the modulus of the phase derivative is at least $D>0$, the integral is $O_{r,\alpha}((PD)^{-r})$ for every fixed positive integer $r$. Indeed along this direction every changing $s$ is at least $P/e$, with slope $\pm1$. The derivatives of order $l+1$ of the phase have modulus at most $O_{l,\alpha}(P^{-l})$ times the modulus of the first derivative. The smooth compactly supported amplitude from (3) has directional derivatives of order $l$ bounded in $L^1$ by $O_l(P^{-l})$. Repeated integration by parts with the reciprocal phase derivative gives the estimate. It holds as well if the first derivative dominates a positive constant times the sum of the absolute individual derivatives, with constants also depending on that fraction.

In $|T_h|^2$, for different masks take a coordinate of largest scale $j$ in the symmetric difference. Here $D\gg_\alpha 1/L$ for $\alpha<1$, while $D\gg_\alpha 1$ for $\alpha>1$, uniformly in $h\ge1$. The number of ordered mask pairs with this largest differing scale is at most $2^K2^{K_j}$. Hence by (4) all off-mask terms together have total absolute integral bounded by
$$
\ll_{r,\alpha,C_0} 2^K\tau(c_0)^2
\begin{cases}
 A^{-r},&\alpha<1,\\
 (AL)^{-r},&\alpha>1,
\end{cases}
\tag{6}
$$
for $r\ge2$, using $\sum_{j\ge1}2^{(1+\eta)j} e^{-rj}<\infty$. Same-mask terms trivially cost at most $2^K\tau(c_0)^2$.

Erdős–Turán now gives the upper bound in (1). Indeed apply
$$
\Delta(n)\ll \frac{\tau(n)}{\lfloor X^2\rfloor}
+\sum_{1\le h\le X^2}\frac{|T_h|}h
$$
on distinct labels, with the endpoint convention justified by taking limits. In the formal label model the conditional expected sum is $\ll_{\alpha,C_0}t\,2^{K/2}\tau(c_0)$ by (6) and Cauchy–Schwarz. With probability tending to one it is at most $t^3 2^{K/2}\tau(c_0)$. By (5) and $K=qt+o(t)$ this is $\exp(b\rho t+o(t))$, whereas $\tau(n)=\exp(bt+o(t))$. The profile failure probability can be made arbitrarily small, and conditioning on $n\le N$ costs a bounded factor. This proves the first half of (1).

## 5. Lower-bound second moments

We now use $h=1$ and the lower events from §3. Write $T=T_1$.

**Case $0<\alpha<1$.** Impose $\log c_0\le c_2 L$ for sufficiently small fixed $c_2>0$. The constant can be chosen so that for all masks containing a fixed label $x_i\ge c_1X$,
$$
0\le F(s(a,S))-F(s(1,S))
\le \alpha(c_1X)^{\alpha-1}c_2 L\le1/10.
$$
This core condition costs at most, say, half the probability below $y$ by taking $\delta$ sufficiently small, since the expected log of that core is $O(\delta L)$ by Mertens' estimates. The same-mask part of the second moment is the integral of a sum of squared moduli over masks; the indicated half of the masks contribute at least $2^{K-3}\tau(c_0)^2$. Take $A$ sufficiently large that (6) costs at most half that lower bound. The constants in (6) are independent of $A$. Thus
$$
\mathbb E |T|^2\gg 2^K\tau(c_0)^2 .
\tag{7}
$$

**Case $\alpha>1$.** Use $A=1$, $\delta=1/2$. Set $\beta=\max(2-\alpha,0)<1$ and fix $0<\zeta<(1-\beta)/4$. We may impose
$$
\log c_0\le t^5,\qquad \tau(c_0)\le t^{20},\qquad
|\log(a/a')|\ge X^{-\zeta}\quad(a,a'\mid c_0,\ a\ne a').
\tag{8}
$$
The first two hold with probability tending to one by expectation of the log, variance of the distinct count (mean $4\log t+O(1)$), and the bounded expected number of repeats. For the third, factor out the gcd of any offending pair. Since the probability of divisibility by an integer $l$ in the geometric model is at most $1/l$, the probability of a violation on the first event is bounded by
$$
\sum_{g\le e^{t^5}}\frac1g
\sum_{v\le e^{t^5}}\frac1v
\sum_{0<|u-v|\le 2X^{-\zeta}v}\frac1u
\ll t^{10} X^{-\zeta}.
$$
We have enlarged the sum after imposing coprimality of $u,v$ to compute the least common multiple.

For the lower bound only, truncate $T$ to $T^*$ by using masks containing a label with scale $P_j\ge X^{1/4}$. By (4) the omitted count is at most $\tau(c_0)2^{(1+\eta)t/4+O(1)}=o((2^K\tau(c_0))^{1/2})$. The off-mask bound (6) is $o(2^K\tau(c_0))$ by taking $r$ sufficiently large.

For same-mask different-core terms take a coordinate of scale at least $X^{1-\zeta}$ when present. The derivative of the phase difference along this coordinate has modulus $\gg_\alpha X^{-\beta-\zeta}$ by (8) and $|F''(s)|\gg_\alpha X^{-\beta}$ on $1\le s\le 2X$. It is monotone since $F''$ is monotone. The first derivative test against (3) bounds the integral by $O_\alpha(X^{-1+\beta+2\zeta})$: the amplitude has supremum and total variation $O(1/P_j)$. Masks missing all such coordinates have proportion $\ll 2^{-(1-\eta)\zeta t+O(\log t)}$ by (4), counting the top suffix. Both savings absorb $\tau(c_0)$ by (8). Thus
$$
\mathbb E |T^*|^2=(1+o(1))\,2^K\tau(c_0).
\tag{9}
$$

## 6. Fourth moments: signed columns

The required bounds are
$$
\mathbb E|T|^4\ll 4^K\tau(c_0)^4\quad(0<\alpha<1),
\qquad
\mathbb E|T^*|^4\ll 4^K\tau(c_0)^2\quad(\alpha>1).
\tag{10}
$$
Constants may depend on the fixed profile and cutoff constants and on $\alpha$. The phases here have two positive rows $1,2$ and two negative rows $3,4$:
$$
\Phi=F(s_1)+F(s_2)-F(s_3)-F(s_4),
\quad s_i=s(a_i,S_i).
$$
Each label produces a column, the subset of rows containing that label. Include an artificial empty column, even if none occurred. Transform each column by flipping membership of rows $3,4$.

If two **distinct transformed patterns** are comparable by inclusion, differentiate along the difference of the two corresponding coordinates. All nonzero signed derivatives have the same sign: a row is either unchanged or has its slope equal to its sign, after choosing the appropriate orientation. For comparison with the artificial empty column use just one coordinate. The integration-by-parts observation in §4 applies.

Here is the needed antichain classification. Among columns whose transformed patterns together with the transformed empty column form an antichain:
* Apart from the empty and full columns, there can only be opposite-sign pairs and triples. Indeed singleton and same-sign pair patterns are comparable with the transformed empty column.
* With a triple present there are at most four patterns including the empty one. If there are four, up to switching signs or permuting within each sign, they are exactly
$$
\varnothing,\quad 123,\quad 14,\quad 24
\tag{11}
$$
where strings denote subsets of rows. To check this, $123$ transforms to $124$, and the empty pattern to $34$. The only other patterns incomparable with both are $14,24,124$ in **original** notation; if the second triple $124$ occurs, it rules out both pairs.
* Otherwise the six possible patterns are
$$
\varnothing,\quad 1234,\quad
\underbrace{13,24}_{\mathcal U},\quad
\underbrace{14,23}_{\mathcal V}.
\tag{12}
$$

### Crossed pairs

Suppose there are two opposite-sign pair columns belonging to different groups $\mathcal U,\mathcal V$ in (12), at scales $j,l$. Let their variables be $x,y$. For instance, for $13,14$,
$$
\partial_x\Phi=F'(s_1)-F'(s_3),\qquad
s_1-s_3=y-y_0
$$
where $y_0$ depends only on the other labels and core choices. The other cases are identical with possible signs. Put $\beta=\max(2-\alpha,0)$ for both ranges of $\alpha$. The two arguments depending on $x$ are at least one. The derivative in $x$ is monotone, and its modulus is $\gg_\alpha X^{-\beta}|y-y_0|$. The first derivative test followed by integration over $y$ gives
$$
|\mathbb E e(\Phi)|
\ll_\alpha
\left(\frac{X^\beta}{P_jP_l}\right)^{1/2}.
\tag{13}
$$
Indeed the conditional bound is the minimum of one and $C X^\beta/(P_j|y-y_0|)$; use its square-root majorant and integrate $|y-y_0|^{-1/2}$ against (3). This is uniform in all other labels.

If all columns at scales strictly above some $r$ are restricted to (12) and both groups occur there, let $j\ge l>r$ be the two maximum scales of these groups in decreasing order. For fixed core choices the number of mask tuples is at most
$$
2\cdot 16^{K_r}\, 6^{K_l-K_r}4^{K_j-K_l}2^{K-K_j}
\le 2\cdot 4^K 16^{K_r}(3/2)^{K_l}2^{-(K-K_j)}.
\tag{14}
$$
Below or at $r$ the labels here are unrestricted. Above $j$ only empty and full are possible, and between $l$ and $j$ at most one pair group remains. Formula (4) gives
$$
(3/2)^{K_l}2^{-(K-K_j)}
\ll \exp\{c_3 l-c_4(m-j)\},
\quad c_3=(1+\eta)\log(3/2)<0.45,\quad
c_4=(1-\eta)\log 2>0.6.
\tag{15}
$$

### Case $0<\alpha<1$

Given a mask tuple, let $r$ be the largest minimum scale index of two comparable distinct transformed columns, assigning the artificial empty column index $m+1$. If no comparison exists let $r=0$. Columns strictly above $r$, together with the artificial empty column, have the antichain property. For $r>0$ the directional derivative at the defining comparison is $\gg_\alpha 1/L$, and the smaller scale is $\ge AL e^r$. Hence for any fixed $D$ the integral is $\ll_{D,\alpha} e^{-Dr}$. This bound also holds trivially at $r=0$.

If there are at most four patterns above $r$ including the empty one, there are $O(16^{K_r}4^{K-K_r})$ mask tuples at most, since the possible pattern families are finite. Sum the bound $e^{-Dr}$, taking $D=100$; the result is $O(4^K)$ by (4).

Otherwise (12) holds above $r$ and both pair groups occur. Interpolating the last bound at $D=100$ with (13) with weights $1/10$ and $9/10$ respectively, we obtain
$$
|\mathbb E e(\Phi)|\ll e^{-10r}\exp\{0.45(m-j-l)\},
$$
since $X^\beta/(A^2 L^2)\ll e^m$ for fixed cutoff constants. With (14)–(15), the total is
$$
\ll 4^K\sum_{r\ge0}16^{K_r}e^{-10r}
 \sum_{m\ge j\ge l>r}\exp\{-(0.45-c_3)l-(c_4-0.45)(m-j)\}
\ll 4^K
$$
where the outer sum runs only up to $m$. The last bound follows from (4) and two geometric series. Core choices cost $\tau(c_0)^4$, proving the first bound in (10).

### Case $\alpha>1$

Here every retained row has $s_i\ge X^{1/4}/e$. If any comparison is possible, the derivative modulus is $\gg_\alpha X^{(\alpha-1)/4}$. Arbitrary-order integration by parts makes the total negligible even after counting all $16^K\tau(c_0)^4$ tuples.

Assume therefore the antichain property for all columns. Three or fewer patterns give $O(3^K\tau(c_0)^4)$ terms, negligible by (8). In (11) row 3 can use only the triple columns, hence $s_3\le \min(s_1,s_2)+t^5$ by (8). Along any triple coordinate, $F'(s_1)+F'(s_2)-F'(s_3)$ is at least a fixed positive fraction of the sum of the three magnitudes for sufficiently large $N$, since all arguments are $\gg X^{1/4}$. The §4 observation gives arbitrary power saving again.

In (12) with both groups present use (13)–(15) at $r=0$. Since $X^\beta/(A^2 L^2)\ll e^m X^{-(1-\beta)}$, summation over $j,l$ by the same geometric series (using $1/2$ in place of $0.45$) gives a total
$$
\ll 4^K\tau(c_0)^4 X^{-(1-\beta)/2}
=o(4^K\tau(c_0)^2).
$$

It remains to count paired masks. By symmetry consider $S_1=S_3$ and $S_2=S_4$. If $a_1=a_3$ and $a_2=a_4$, there are at most $4^K\tau(c_0)^2$ tuples. Otherwise, say $a_1\ne a_3$. At any label of pattern $13$ at scale $P_j\ge X^{1-\zeta}$, the only contributions to the derivative come from that pair. The argument following (8) gives a saving $O_\alpha(X^{-1+\beta+2\zeta})$. If no such label exists, in the top suffix each label uses at most three of the four paired patterns, so the proportion of the $4^K$ assignments is $\ll (3/4)^{(1-\eta)\zeta t+O(\log t)}$. Either saving absorbs $\tau(c_0)^2$ by (8). The mismatched second pair is treated with pattern $24$. This proves the second bound in (10).

## 7. Conclusion

For every allowed core and profile on our lower events, (7) or (9) and (10) give, by Paley–Zygmund applied to the squared magnitude, a probability bounded below by a positive constant that
$$
|T|\gg
\begin{cases}
2^{K/2}\tau(c_0),&0<\alpha<1,\\
(2^K\tau(c_0))^{1/2},&\alpha>1.
\end{cases}
$$
In the second case the discarded part of $T$ is uniformly negligible as noted before (9). These moment bounds transfer by the uniform errors from (3). The core and profile requirements have probability bounded below independently of $N$, the constructed integers lie below $N$, and repeated large labels and the initial Poisson replacement together cost $o(1)$ in probability. On genuine divisor samples $|T|\le2\pi\Delta(n)$ by integrating $e(u)-1$ from zero to each fractional part and subtracting the uniform integral. By $K=qt+o(t)$ and (5), the displayed lower scales are $\exp(b\rho t+o(t))$ while $\tau(n)=\exp(bt+o(t))$. Conditioning back to logarithmic sampling therefore gives the second half of (1). This proves the theorem for every nonlinear power.

