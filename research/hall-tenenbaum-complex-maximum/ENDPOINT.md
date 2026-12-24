# Gaussian fluctuations at Hall's fixed-interval exponent

**Research draft, pending independent review. Companion to [*The fixed-interval exponent of the complex divisor function*](PROOF.md).** Retain its notation: $a,b>0$ are fixed,
$$
M_n=M_n(a,b)=\max_{a\le\theta\le a+b}\left|\sum_{d\mid n}d^{i\theta}\right|,\quad
g(u)=|1+e^{iu}|,\qquad F(s)=\int_0^{2\pi}g(u)^s\,\frac{du}{2\pi}.
$$
Write $m(s)=(\log F)'(s)$, let $v>2$ solve $v m(v)-\log F(v)=1$, and set $\lambda_*=m(v)/\log 2$. The companion identifies $\lambda_*$ as the infimum in the question from Hall and Tenenbaum, *Divisors* (1988), §3.2, as recorded in [Tenenbaum (2005), pp. 1–3](https://tenenb.perso.math.cnrs.fr/PPP/Ecart_quad%2C2.pdf#page=2). This note treats the behavior **at** that exponent.

**Theorem.** For a uniform integer $1\le n\le N$, put $X=\log N$, $t=\log X$, $L=\log t$. For a constant depending only on the fixed interval, with probability $1-o(1)$,
$$
\boxed{\displaystyle
\log M_n=\frac{t+\omega(n)\log F(v)}{v}+O_{a,b}(L^2).
}
\tag{1}
$$
In particular
$$
\frac{v}{\sqrt t}\left(\log M_n-\lambda_*\log\tau(n)\right)
\ \Longrightarrow\ \mathcal N(0,1).
\tag{2}
$$
Thus $M_n<\tau(n)^{\lambda_*}$ holds on a set of natural density **one half**. Equality has density zero. The infimum for density one is not attained.

The argument uses a critical tilt. Keeping a prefix barrier under this tilt costs a possibly small mass, but no more than $\exp(-O(L^2))$. We use multiplicative estimates for discretized phase probabilities to preserve even such rare events in the two-frequency calculation.

## 1. Shell parameters

Use the model and integer approximation of §1 of the companion, now with
$$
j_0=\lceil D L^2\rceil,\qquad
j_1=\lfloor t-4\log t\rfloor-1,\qquad
J=j_1-j_0+1,
$$
where $D$ is a sufficiently large **fixed** constant chosen at the end. Thus $Y=\exp(e^{j_0})$, $R=\exp(e^{j_1+1})$. The upper cutoff is unchanged, so the same Bonferroni proof applies verbatim. The small core $c$ has independent geometric valuations through $Y$, and medium labels $x_i=\log p_i$ in shells $e^j<x_i\le e^{j+1}$ have independent Poisson counts $k_j$ of means $1+O(e^{-c_1 e^{j/2}})$ and conditional probabilities proportional to $1/p_i$. Repeated medium primes have probability $o(1)$. We may impose
$$
\Omega(c)\le 3 j_0,\qquad
k=\sum_j k_j\le 2t,\qquad \max_j k_j\le \log t,
$$
and for the true integer, $\Omega(r)\le20\log t$ for its residual part above $R$, all with probability $1-o(1)$ by the estimates of the companion. In particular $k=\omega(n)+O_D(L^2)$ on transfer. The prime averaging estimate (3) there is valid also for Lipschitz constants growing like any fixed power of $t$, by the same partial summation since $e^{j_0/2}$ exceeds all powers of $t$.

We will work conditionally on typical counts, with one further profile condition specified below. From the derivative upper estimate of §2 of the companion the conditional expectation of the maximum of the $v$th power of the medium product is $\ll_{a,b}(1+kX) F(v)^k$. Markov's inequality with factor $t$ and the trivial bounds for the core and residual prove the upper side of (1).

## 2. A critical path in a discretized product law

Divide the phase circle into $H=2\lceil t^{10}\rceil$ equal half-open cells. Let $\tilde g$ take the value of $g$ at the midpoint of the cell, and put
$$
w=g^v/F(v),\qquad \widetilde w=\tilde g^v/F(v).
$$
No midpoint is a zero. For now consider $k$ **independent uniform cells**, tilted independently by $\widetilde w$ divided by its uniform mean $\mu_0=1+O(H^{-1})$. Under the tilted cell law put $Y_i'=\log\widetilde w_i$, one variable for each medium label. Its mean is $1+O(H^{-1})$ since $\int w\log w=1$ for normalized circle measure. Its variance tends to a strictly positive finite limit. On further tilting by $\exp(\zeta Y_i')$ for all sufficiently small $|\zeta|$, the variances stay bounded above and away from zero uniformly in $t$. These facts follow by midpoint summation for $w^{1+\zeta}(\log w)^j$, $0\le j\le2$, extended at zero; for sufficiently small fixed tilt range these functions are uniformly bounded and Lipschitz.

We claim that under the independent tilted cell law, for profiles of counts of probability $1-o(1)$, the event $\mathcal E$ below has probability at least $\exp(-C_* L^2)$, for an absolute $C_*$ independent of $D$:
$$
\begin{split}
&\sum_{i\ \mathrm{in\ first}\ s\ \mathrm{shells}}Y_i'
   \le s+j_0/4\quad(1\le s\le J),\\
&\sum_{i=1}^k Y_i'\ge J-C_2 L,\qquad
\tilde g_i\ge 2t^{-3}\quad\text{for every }i.
\end{split}
\tag{3}
$$
Here $C_2$ is absolute. We prove the claim in detail.

Put $m_0=\lceil L^2\rceil$. From each end of the $J$ shells take successive blocks of lengths $m_0,2m_0,\ldots,2^{r_0-1}m_0$ with $r_0$ maximal such that $S=(2^{r_0}-1)m_0\le J/4$. The central block has length $J-2S$. There are $O(L)$ blocks. Consecutive lengths are comparable by absolute constants, since $S>J/8-m_0/2$. For each block of length $\ell$, let $h_u$ count labels in its first $u$ shells and let $h=h_\ell$. Use the profile condition
$$
|h_u-u|\le C_3\sqrt{\ell L}\qquad (0\le u\le\ell)
\tag{4}
$$
with a fixed sufficiently large $C_3$. This holds simultaneously with probability $1-o(1)$ by the Poisson exponential tail bound and a union bound over $O(t)$ prefixes: the mean is $u+o(1)$, and $\ell\ge L^2$ gives a tail $\le 2e^{-c C_3^2 L}$ for large $t$. In particular $h\sim\ell$ uniformly.

At block endpoints $0\le s\le J$ prescribe the target
$$
A(s)=s-M\sqrt{\min(s,J-s)L}
$$
for a large constant $M$ to be fixed. Work successively from the left. At a block starting at $s$ with length $\ell$, let $P$ be the preceding sum. Assume $P$ is within $C_4\sqrt{\ell_{\rm prev}}$ of $A(s)$, or $P=0$ initially. For a fixed sufficiently large $C_4$, the desired mean
$$
\mu=(A(s+\ell)-P)/h=1+O_M(\sqrt{L/\ell})
$$
is achieved by an additional tilt parameter $\zeta=O_M(\sqrt{L/\ell})$, uniformly $o(1)$, by (4), the square-root modulus of the target correction, and the positive lower variance bound, since the derivative of the tilted mean is the variance. Under this tilt the centered sums up to every label in the block stay within $C_4\sqrt\ell$ with probability at least $3/4$ by Kolmogorov's maximal inequality for independent centered variables; the constant $C_4$ can be fixed from the uniform variance upper bound. Also the probability of any $\tilde g_i<2t^{-3}$ in the block is $O(h\, t^{-3v/2})=o(1)$ since the tilted law has weights proportional to $\tilde g^{v(1+\zeta)}$. Require both successes.

Returning to the original critical tilt costs at most $\exp(O_M(L))$ on this event. Indeed for $\Lambda(\zeta)=\log\mathbb E_{\rm crit}\exp(\zeta Y_i')$, the logarithm of the inverse likelihood ratio is $h\Lambda(\zeta)-\zeta\sum_{\rm block}Y_i'$, whose absolute value is $O(h\zeta^2+|\zeta|\sqrt\ell)$ by $\Lambda'(\zeta)=\mu$ and the bounded second derivative. Thus each block has conditional success probability at least $\exp(-C_M L)$, uniformly in the preceding successful history. This is a lower bound under the product law, not a claim of independence of the success events.

For the prefix ending after $u$ shells in the block the resulting sum is
$$
(1-\alpha)A(s)+\alpha A(s+\ell)+O(\sqrt\ell),\qquad \alpha=h_u/h.
$$
The linear part is $s+u+O(\sqrt{\ell L})$ by (4), with a constant independent of $M$. For every block except the first and last, both endpoint distances from the nearest end of $[0,J]$ are at least an absolute constant times $\ell$ by the block construction. Hence choosing $M$ sufficiently large absorbs this whole error. For the two extreme blocks the possible excess is $O(\sqrt{m_0 L})=o(j_0)$, since the target correction is nonpositive. At the final endpoint the sum is within $C_4\sqrt{m_0}$ of $J$. This proves (3) for a suitable $C_2$, and multiplying the conditional lower bounds over the $O(L)$ blocks proves the claim. All constants in this construction can be fixed before choosing $D$.

## 3. Off-resonance multiplicative estimates

Let $\nu$ be uniform measure on $J'=[a+b/4,a+3b/4]$. As in the companion define
$$
B(\theta,\phi)=\log\frac1{\min\left(1,\inf_{u,z\in\mathbb Z\setminus\{0\}} |u\theta+z\phi|\,|uz|^2\right)}.
$$
The strip estimate $(\nu\times\nu)(B\ge w_0)\ll_b e^{-w_0}$ for $w_0>0$ includes all rational resonances.

For a single label $x$ from any medium shell, any one cell $I$, and any two cells $I,I'$ when $B(\theta,\phi)\le j_0/2$, we have
$$
\begin{aligned}
\Pr(\theta x\bmod 2\pi\in I)&=H^{-1}+O(t^{-40}),\\
\Pr(\theta x\bmod 2\pi\in I,\ \phi x\bmod 2\pi\in I')&=H^{-2}+O(t^{-40}).
\end{aligned}
\tag{5}
$$
To check this, sandwich the cell indicators by smooth periodic functions between zero and one with transitions at distance at most $t^{-50}$ from the endpoints and derivatives of orders one and two $O(t^{50})$ and $O(t^{100})$. Their means are $H^{-1}+O(t^{-50})$. Apply the prime averaging estimate of Section 1 to each smooth product. For the integral, the Fourier estimate of §4 of the companion applied to these two smooth functions gives error $O_{a,b}(t^{200}e^{-(j-B)/4})$ in shell $j$, from the coefficient bounds $O(t^{100}(1+|u|)^{-2})$ and the summable series $\sum_{uz\ne 0}|uz|^{-3/2}$. Here $j-B\ge j_0/2$; a single phase has the same estimate with $B=0$. This proves (5), including for cells meeting the cut of the circle.

By independence across labels and $k\le2t$, each entire cell string in the one-frequency law, and each pair of strings in the off-resonance law, has probability $1+o(1)$ **times** its uniform independent probability, uniformly in the strings. This multiplicative estimate applies after weighting and restricting by any nonnegative functions of the strings, regardless of how rare the constraints are.

## 4. Finding the path with high probability

As in the companion write $G_{p,h}(\theta)=|\sum_{q=0}^h e^{iq\theta\log p}|$. On $J'$ choose the set $\mathcal C$ where all core factors are at least $t^{-3}$ and their product is at least $\exp(-C_5 j_0)$. We can take $C_5$ depending only on the interval so that $\nu(\mathcal C)\ge1/2$ uniformly in the retained cores. Indeed the sine bound (5) of the companion shows that the first exclusion costs $O_b(j_0t^{-3})$, and by integrating that bound each $(-\log G_{p,h})_+$ has bounded integral, so Markov's inequality handles the sum.

Put $\widetilde W(\theta)=\prod_i\widetilde w(\theta x_i)$, and use (3) for the cell string at $\theta$. Define
$$
Z=\int_{\mathcal C}\widetilde W(\theta)\,1_{\mathcal E(\theta)}\,d\nu(\theta),
\qquad
A_0=\mu_0^k\Pr_{\rm crit}(\mathcal E).
$$
By (5), $\mathbb E Z=(1+o(1))\nu(\mathcal C) A_0$, and the contribution to $\mathbb E Z^2$ from $B\le j_0/2$ is at most $(1+o(1))\nu(\mathcal C)^2 A_0^2$. In particular $A_0\ge(1+o(1))\exp(-C_*L^2)$.

For $B>j_0/2$ put $l=\lceil B+12\log\log t\rceil$. For all labels in shells $j>l$ the product of their joint weight expectations is $1+o(1)$ uniformly: the one-label estimate (8) of the companion applies with $s=v$ and an additional $O(H^{-1})$ due to the uniform approximation $\widetilde w=w+O(H^{-1})$. The sum of the errors is $O_{a,b}((\log t)e^{-(l-B)/4}+t/H+tX^{-2})=o(1)$. Single-frequency products over any prefix also have expectation $1+o(1)$.

If $l<j_0$, dropping the indicators thus costs at most $O_b(e^{-j_0/2})$ in the integral over these pairs. Otherwise use (3) at one frequency through shell $\min(l,j_1)$ and average the other prefix before averaging the independent tails, discarding remaining indicators by positivity. The resulting integrated bound is
$$
\ll\int_{B\ge j_0-12\log\log t-1}
\exp\left\{j_0/4+\min\big(J,B+12\log\log t+2-j_0\big)\right\}\,d(\nu\times\nu)
\ll_b (1+J)(\log t)^{12}e^{-3j_0/4}.
$$
For the last step sum over unit intervals of $B$ up to saturation of the minimum, then use the exponential tail beyond. The cap at $J$ matters at the critical slope one.

Taking $D>4C_*+10$, both exceptional contributions are $o(A_0^2)$. Thus $\mathbb E Z^2\le(1+o(1))(\mathbb E Z)^2$ and $\Pr(Z>0)\to1$, uniformly on the retained profiles and cores.

## 5. Integer transfer and the endpoint

At a successful frequency, every true medium factor is at least $t^{-3}$ and its log differs from the discretized one by $O(t^3/H)$, so (3) gives
$$
v\sum_i\log g(\theta x_i)
\ge k\log F(v)+J-C_2L-o(1)
=k\log F(v)+t-O_D(L^2)
$$
with the last equality interpreted as a lower estimate. The core contributes at worst $-C_5 j_0$ in logarithms. These are events on primes through $R$ and transfer by the companion's total variation approximation. To restore the residual, move $\theta$ by at most $1/(Xt^{10})$. The core and medium factors change in absolute value by at most $O(j_0^2 t^{-10})=o(t^{-8})$ each, so their combined product is preserved up to relative $o(1)$. Since $\log p\gg X/t^4$ for residual primes, the same sine exclusion as in §5 of the companion allows a shift keeping every residual factor at least $t^{-20}$; with $\Omega(r)\le20\log t$ the total log loss is $O(L^2)$. This yields (1) since replacing $k$ by $\omega(n)$ costs $O_D(L^2)$.

Finally $\log\tau(n)-(\log 2)\omega(n)=O_{\mathbb P}(1)$ by the bounded mean excess prime multiplicity. Using $v m(v)-\log F(v)=1$ in (1) gives
$$
v(\log M_n-\lambda_*\log\tau(n))=t-\omega(n)+O_{\mathbb P}(L^2).
$$
As $L^2=o(\sqrt t)$, Erdős–Kac proves (2). The centered Gaussian has no atom at zero, which proves both density statements.

