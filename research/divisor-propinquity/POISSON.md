# A mixed Poisson law for the closest divisor ratios

Research draft. Proposed proof, not externally reviewed.

For an integer $n\ge2$, write $\omega(n)$ for its number of distinct prime factors and let
$$
A(n)=\frac{3^{\omega(n)}}{\log n},\quad
E(n)=\min_{d<d',\,d\mid n,\,d'\mid n}\log(d'/d).
$$
Consider the point process
$$
\Xi_n=\sum_{\substack{a<b,\,ab\mid n\\ (a,b)=1}}\delta_{A(n)\log(b/a)} .
$$
It counts **distinct** positive log ratios, not their multiplicities among all pairs of divisors. Dividing out the gcd shows that its first point is $A(n)E(n)$.

**Theorem.** As $n$ is sampled uniformly from $2,\ldots,N$ and $N\to\infty$, $\Xi_n$ converges to a mixed homogeneous Poisson process on the positive half-line. In particular, for every $s\ge0$,
$$
\lim_{N\to\infty}\Pr\big(A(n)E(n)>s\big)
=\mathbb E\exp(-s R f(\mathbf x)). \tag{1}
$$
The random rate $R f(\mathbf x)$ is finite, strictly positive and not almost surely constant. Convergence here includes joint convergence of counts on any fixed finite collection of disjoint bounded intervals $(a,b]$, $0\le a<b$.

There are two independent random objects in the rate:

* For independent geometric exponents $V_p$ with $\Pr(V_p\ge j)=p^{-j}$, set $R=\prod_{p:V_p\ge2}(2V_p+1)/3$. This product is finite almost surely.
* The sequence $\mathbf x$ is a Poisson process of intensity $dx/x$ on $(0,1]$ pinned to total sum one as defined below. With fresh independent uniform signs $\sigma_i\in\{-1,0,1\}$, put
$$
f_h(\mathbf x)=\frac1h\,\Pr_\sigma\left(0<\sum_i\sigma_i x_i\le h\right).
$$
Here $f$ is the limit in probability of $f_h$ as $h\downarrow0$ under the pinned law. We prove its existence; we do not need to postulate a pointwise continuous density.

The present argument for convergence and finiteness is independent of estimates for typical individual integers. For **strict positivity** of the rate we invoke the tight upper bound for $A(n)E(n)$ proved in the [companion on the tight normal scale](PROOF.md).

For historical comparison see [Erdős–Hall (1979)](https://www.renyi.hu/~p_erdos/1979-26.pdf), [Tenenbaum's survey of the Maier–Tenenbaum theorem, p. 4](https://tenenb.perso.math.cnrs.fr/PPP/Erdos-100.pdf#page=4) and [Raouj–Stef–Tenenbaum (2011), Theorem 1.1 and Corollary 1.4](https://tenenb.perso.math.cnrs.fr/PPP/RST.pdf#page=2). The macroscopic environment is the classical Poisson–Dirichlet law for normalized log prime factors (Billingsley; see [Arratia–Kochman](https://arxiv.org/abs/1401.1553)); the proof below obtains the microscopic process jointly with that environment. [Mao–Song](https://arxiv.org/abs/2609.22296) study exponents for groups of close divisors, a different scale of conclusion. A Gaussian limit on a growing logarithmic fluctuation scale does not give a limit after normalization by the actual $3^{\omega(n)}$. For a probabilistic analogue using factorial moments in a different setting see [Borgs, Chayes, Mertens and Nair, *Proof of the local REM conjecture for number partitioning I*](https://staff.ie.cuhk.edu.hk/~cnair/pub/papers/comb/REMI-rsa09.pdf). Here the logarithms of the primes live at geometrically different scales, the signs are ternary and the limiting intensity is random.

## 1. The pinned law

Take independent counts $Z_\ell$ of law $\operatorname{Pois}(1)$ in shells
$$
(e^{-\ell-1},e^{-\ell}],\qquad \ell=0,1,\ldots .
$$
Given these counts, sample the points independently with density $1/x$ on their respective shells. Order them by increasing shell index, retaining sampling order within a shell. Write $\ell_i$ for the shell of point $i$. The sum of the points is finite almost surely by expectation. For a fixed typical count sequence $Z$, define a finite measure $Q_Z$ by integrating all points except the first as above, setting
$$
x_1=1-\sum_{i\ge2}x_i
$$
and weighting by $1/x_1$ if $x_1$ lies in its designated shell, zero otherwise. With $\gamma$ Euler's constant, the pinned probability law is
$$
dQ(Z,\mathbf x)=e^\gamma\,d\Pr(Z)\,dQ_Z(\mathbf x).
$$

To check normalization, replace $1$ by $v$ in the construction. The mass $g_Z(v)$ is the conditional density of the sum, continuous in $v$ because the other points have an atomless total and the first density is bounded for fixed $Z$. Its expectation is continuous near $1$: on $v\ge1/2$, the bound $e^{\ell_1+1}$ is needed only when $\sum_\ell e^{-\ell}Z_\ell\ge1/2$. Given $\ell_1=j$, this last event has probability $O(e^{-j})$ by the conditional first moment; also $\Pr(\ell_1=j)=O(e^{-j})$. This gives an integrable majorant. For the unconditioned total $U$ and $0<v\le1$, independence and scaling give $\Pr(U\le v)=v\Pr(U\le1)$ by requiring no point above $v$. Finally
$$
\mathbb E e^{-\lambda U}=\exp\left(-\int_0^\lambda\frac{1-e^{-u}}u\,du\right)
\sim e^{-\gamma}/\lambda,
$$
using the elementary integral for Euler's constant (or integration by parts and $\Gamma'(1)=-\gamma$). Thus $\Pr(U\le1)=e^{-\gamma}$ and $\mathbb E g_Z(1)=e^{-\gamma}$, as claimed.

Set $a=0.98$, so $a\log3>1$. For fixed integer $C\ge1$ use the truncation
$$
\mathcal G_C:\quad a j-C\le K_j:=\sum_{\ell< j}Z_\ell\le 2j+C\qquad(j\ge1).
$$
These events increase to full probability both before and after pinning by the strong law and absolute continuity for the count sequence. On $\mathcal G_C$ one has $\ell_i\le(i+C)/a$ and uniformly summable tails $\sum_{\ell\ge j}Z_\ell e^{-\ell}\ll_C (j+1)e^{-j}$. We will use also the same bounds for a finite sequence by imposing the inequalities only up to its last endpoint.

## 2. Pivot estimates

Fix an integer $r\ge0$. For $r$ independent assignment rows form columns
$$
w_i=(1,\sigma_{1i},\ldots,\sigma_{ri})^t
$$
with independent uniform ternary entries after the first component. Call the first column a pivot and thereafter take the first column outside the span of previous columns until rank $r+1$ is reached. For rank $p\ge1$ the probability of not increasing rank at the next column is at most $3^{-(r+1-p)}$. Indeed the affine slice of the span at first coordinate one has dimension $p-1$, and some $p-1$ sign coordinates project it injectively to $\mathbb R^{p-1}$.

Suppose among the first $k_0\ge1$ columns the pivot indices are
$$
i_0=1<i_1<\cdots<i_q,\qquad d_*=r-q.
$$
Then this schedule has probability at most
$$
3^{-\sum_{j=1}^q(i_j-1-j)-d_*(k_0-1-q)}. \tag{2}
$$
Each skipped column pays one power of $1/3$ for every later pivot plus $d_*$ more. If the final slice has strictly fewer than $3^q$ ternary points, the probability of the schedule **and** this restriction gains a further factor $(1-3^{-r})^{k_0-i_q}$ for $r\ge1$: condition at the final pivot and use the improved count on subsequent skips.

For a fixed schedule the matrix of the pivot columns admits a nonsingular square minor using the total row and $q$ of the sign rows. Indeed the total row of ones is nonzero, and can be extended to a row basis. The absolute determinant is at least one. If the pivot labels have their continuous shell densities, a prescribed box of widths $h_0,\ldots,h_q$ for these linear forms has probability at most
$$
\prod_{j=0}^q e^{\ell_{i_j}+1}\prod_{j=0}^q h_j, \tag{3}
$$
given all other points. This follows by linear change of variables. Under $Q_Z$ the analogous full-rank bound for $r$ sign intervals has no total width factor: use the fixed total one and the same Jacobian. Explicitly, after eliminating the first point, subtract the first column from the other pivot columns; the determinant on the remaining $r$ rows is the same up to sign.

Combining (2)–(3) on $\mathcal G_C$, the cost for a given full-rank schedule, after dividing out the widths, is at most
$$
O_{C,r}(1)\exp\left(-(\log3-1/a)\sum_{j=1}^r i_j\right). \tag{4}
$$
This is summable over all pivot indices. Full rank occurs almost surely for infinite columns, for example because every ternary column pattern occurs infinitely often.

## 3. Existence of the intensity

Let $g$ be a bounded continuous function of finitely many point coordinates. For a typical fixed $Z\in\mathcal G_C$, consider
$$
\int g(\mathbf x)\prod_{j=1}^r f_{h_j}(\mathbf x)\,dQ_Z(\mathbf x).
$$
As all $h_j\downarrow0$ this has a finite limit $J_r(Z;g)$ independent of the relative rates. To describe it, average over the assignment matrix, and integrate all nonpivot points with their independent shell laws. Solve for the pivot coordinates so that the total is one and all $r$ signed sums are zero. At this solution use the weight
$$
\frac{g(\mathbf x)}{|\det(w_{i_0},\ldots,w_{i_r})|}
\prod_{j=0}^r \frac{1_{\{x_{i_j}\text{ in its shell}\}}}{x_{i_j}}, \tag{5}
$$
understood as zero outside the designated shells. For $r=0$ this gives just $\int g\,dQ_Z$.

Indeed for positive widths, replace the zero right-hand sides by independent uniform values in $(0,h_j]$ in this formula and average. The formula is the preceding change of variables. At the limiting solution no pivot falls on a shell boundary almost surely: conditional on almost every sign matrix, the nonpivot columns still span the entire space, so each solved coordinate varies nontrivially with at least one independent continuously sampled nonpivot. Dominated convergence first for fixed pivots and then by (4) proves the assertion, uniformly bounded by a constant depending on $C,r,\|g\|_\infty$.

For any positive even $r$ expand $(f_h-f_{h'})^r$ and apply this result to every term with $g=1$, integrating in $Z$ restricted to $\mathcal G_C$. Their limits cancel. Hence $f_h$ is Cauchy in every such $L^r$ on this restriction of $Q$. The limits are compatible as $C$ increases, giving the stated $f$ in probability under $Q$. In particular $J_r(Z;g)$ integrates on $\mathcal G_C$ to the corresponding moment of $f$ with test $g$ (with the factor $e^\gamma$ for the pinned law). All moment estimates here are on fixed truncations, not unqualified estimates averaged over all environments.

## 4. An exact weighted sampling formula

Use the temporary normalization $3^{\omega(n)}/X$ where $X=\log N$ and write $t=\log X$. We may include $n=1$ with an empty process. For large $N$ put
$$
L=\lfloor\log(X/\sqrt t)\rfloor,\quad B=\lfloor\log(X/t^3)\rfloor,\quad
Y=\exp(X e^{-L}).
$$
Then $\sqrt t\le \log Y<e\sqrt t$. Sample the small part $D=\prod_{p\le Y}p^{V_p}$ using the independent geometric variables defining $R$. Independently sample a Poisson process on primes $Y<p\le N$ with intensities $1/p$; write $\mathcal D$ for the event of no repeats. The associated point coordinates are $x_i=(\log p_i)/X$, ordered in shells as before, with counts $Z_{\ell,N}$ for $0\le\ell<L$ and $k=K_L$ total points, using $K_j$ also for these finite prefix counts. Within each shell keep random sampling order. Define
$$
u=X\left(1-\sum_{i\le k}x_i\right)-\log D,\qquad
W_N=Xe^{-u}1_{\{u\ge0\}},\qquad
c_N=\frac{\exp(\sum_{Y<p\le N}1/p)}{X\prod_{p\le Y}(1-1/p)}.
$$
Then $c_N\to e^\gamma$ by Mertens' theorem. Under weighting by $c_N W_N1_{\mathcal D}$, the integer $D\prod_i p_i$ has mass exactly $1/N$ on each $n\le N$ squarefree above $Y$, and zero elsewhere. Indeed before weighting, each such choice of exponents and primes has probability $\prod_{p\le Y}(1-1/p)\exp(-\sum_{Y<p\le N}1/p)/n$. The omitted uniform mass is at most $\sum_{p>Y}p^{-2}=o(1)$.

Given counts, labels within a shell are independent with probabilities proportional to $1/p$. The classical prime number theorem with de la Vallée Poussin remainder implies by partial summation
$$
\sum_{p\le\exp v}1/p=\log v+c_0+O(\exp(-c\sqrt v)).
$$
Consequently shell means differ from one by $O(\exp(-c t^{1/4}))$ and the joint count law can be coupled to $Z_0,\ldots,Z_{L-1}$ with error $O(t\exp(-c t^{1/4}))$: couple Poisson variables by using a common part of the smaller mean. Label distributions converge for each fixed shell to $dx/x$. In the first $B$ shells the discrepancy on any interval from $dx/x$ is $O(\exp(-c t^{3/2}))$ uniformly since $\log p\ge t^3$. In the remaining, intermediate shells the probability for a label to be in any interval of normalized width $h$ is
$$
O(Xh+e^{-\sqrt t}), \tag{6}
$$
by summing reciprocals of all integers. The maximum atom for any label above $Y$ is $O(e^{-\sqrt t})$.

For fixed $C$ retain only outcomes satisfying
$$
\begin{split}
&\mathcal G_C\text{ on }1\le j\le L,\qquad k-k_0\le t^{1/4},\qquad k_0=K_B,\\
&\log D\le t^{3/4},\qquad \omega(D)\le t^{1/4},\qquad
R_D:=\prod_{p: v_p(D)\ge2}(2v_p(D)+1)/3\le C. \tag{7}
\end{split}
$$
No unweighted approximation of a rare event is passed through the factor $X$ in $W_N$ without a uniform integral bound. We will compute all moments, **including the mass**, on (7), then remove $C$ by the mass limit.

On (7) set $M=3^{k+\omega(D)}$; for large $N$,
$$
\exp(1.04t)\le M\le\exp(3t),\qquad M/3^{k_0}\le 3^{2t^{1/4}}. \tag{8}
$$
Indeed $k\ge a L-C$ and $a\log3>1.04$. A reduced ratio is determined by one ternary sign per high label together with a small ratio
$$
b=\prod_{p\le Y}p^{b_p},\qquad |b_p|\le v_p(D),\quad b_p\in\mathbb Z.
$$
Either numerator or denominator is allowed to be one. There are $3^{\omega(D)}R_D$ choices of small ratio, the numerator and denominator both at most $D$. On $\mathcal D$ the assignment is unique by factorization, and its normalized log ratio is
$$
M\left(\sum_{i\le k}\sigma_i x_i+\frac{\log b}{X}\right).
$$
Keep only positive values.

## 5. Factorial moments and singular assignments

For disjoint bounded intervals in $(0,\infty)$ of the form $(v,w]$ allowing $v=0$, choose arbitrary nonnegative factorial orders. Repeat each interval according to its order to make a list $I_1,\ldots,I_r$. The product of the falling factorial counts selects ordered **distinct** assignments with row $j$ in $I_j$. Conditional on $D$ and the counts, sample $r$ independent uniform assignments (including their small ratios $b_j$). Thus this product is evaluated in expectation by multiplying by $(M R_D)^r$ and imposing distinctness and the constraints
$$
M\left(\sum_i\sigma_{ji}x_i+\frac{\log b_j}{X}\right)\in I_j
\qquad(1\le j\le r). \tag{9}
$$
All expectations below include $W_N1_{\mathcal D}$, and can include a bounded test function of the point coordinates and $R_D$. The normalization $c_N$ is restored at the end.

Use the pivot schedule from Section 2 for the first $k_0$ columns; $k_0\ge1$ for large $N$ on (7). For a fixed sign matrix and small ratios, conditioning on every label except the $q+1$ pivots, we have the bound
$$
\mathbb E_{\rm piv}\big[W_N1_{\{(9)\}}\big]
\ll_r M^{-q}\prod_{j=0}^q e^{\ell_{i_j}+1}
+O_r(Xe^{-c t^{3/2}}), \tag{10}
$$
where constants may also depend on the intervals. Retain just the $q$ selected independent sign rows. Replace the pivot distributions successively by their continuous densities. For one pivot with all other variables fixed the constraints are intervals and the exponential weight is monotone up to its cutoff, with total variation $O(X)$ including the cutoff and restrictions. Hence the discrepancy cost stated in (10). With continuous variables use (3), integrating the total with weight $Xe^{-u}1_{u\ge0}$, whose integral in the total coordinate is one. The error in (10) is negligible even multiplied by $(M R_D)^r$, by (8), and may be averaged over all pivot schedules at once.

Multiply the main term by $(M R_D)^r$ and the schedule probability (2). The resulting bound on the contribution at that schedule is
$$
\ll_{C,r}\left(\frac{M}{3^{k_0}}\right)^{d_*}
\exp\left(-(\log3-1/a)\sum_{j=1}^q i_j\right),
\qquad d_*=r-q. \tag{11}
$$
For full rank this is summable uniformly. In particular we can first restrict to a fixed finite range of pivot indices at a cost tending to zero with that range. We show that **all** rank-deficient contributions are $o(1)$, uniformly under (7).

Suppose $q<r$. If the final affine slice contains fewer than $3^q$ ternary points, we have the extra factor $(1-3^{-r})^{k_0-i_q}$ in (11). For $i_q\le k_0/2$ this is exponentially small in $t$; for $i_q>k_0/2$ the exponential in (11) itself saves this much. In either case it dominates $\exp(O_r(t^{1/4}))$ in (8), even summing over $O_r((1+t)^r)$ schedules.

In the remaining case the slice contains exactly $3^q$ points. Project to $q$ independent sign coordinates: the image contains the entire ternary cube of dimension $q$. Each other sign coordinate is an affine function of these $q$ coordinates mapping the entire cube into $\{-1,0,1\}$. Its coefficients are integers by evaluation at zero and the unit vectors, and the absolute constant term plus the sum of absolute slopes is at most one by evaluation at vertices. Thus at least one row, on the first $k_0$ columns, is constant in $\{-1,0,1\}$ or equal up to sign to another row.

The contribution of $u>X/2$ is $o(1)$ even before the pivot bound, by (8) and $W_N\le Xe^{-X/2}$ there. Otherwise the first $k_0$ labels have sum at least $1/2-o(1)$, since all intermediate labels together have normalized size $O(t^{1/4}t^3/X)$ and $(\log D)/X=o(1)$. So the constant $1$ and $-1$ cases cannot satisfy (9). For a zero row or rows equal up to sign, take the corresponding relation on the full assignments. If the relation holds also on the intermediate labels, the small log ratio or signed difference of two such logs must have magnitude $O(X/M)$. If nonzero it has magnitude at least $D^{-2}$, impossible by (7)–(8). If zero, the full row is zero, two assignments coincide, or they are opposite; these are excluded by strict positivity and distinctness.

If the relation fails at some intermediate label, impose the relation from (9) first. It does not involve any of the first $k_0$ labels and restricts the chosen intermediate coordinate, given the others in those shells, to an interval of width $O(1/M)$, a coefficient of magnitude one or two being nonzero. By (6) this saves a factor $O(X/M+e^{-\sqrt t})$ in the main term of (10) and hence (11). This beats $\exp(O_r(t^{1/4}))$ and the polynomial number of schedules. This treats the maximal slices and proves the asserted negligible contribution.

All these bounds remain valid after discarding prohibited coincidences of primes: upper bounds only drop their indicator. In the full-rank main term with bounded pivot indices we may in fact omit $1_{\mathcal D}$. Coincidences among nonpivots have probability $O(k^2 e^{-\sqrt t})$, harmless by the uniform conditional estimate (10). For a coincidence involving a pivot in a fixed bounded range of indices, its shell index is bounded in terms of this range and $C$. Its maximum atom is $O(\exp(-c'X))$ for some $c'>0$, so the union bound remains negligible even multiplied by $X(MR_D)^r$. Distinct assignment rows are automatic in full rank.

## 6. The full-rank limit and the environment

For a bounded continuous cylinder function $g$ of $(\mathbf x,R_D)$, let $\mathcal M_{N,C}(g)$ denote the expectation on (7) of the product of factorial counts times $g$, under the finite measure with weight $c_NW_N1_{\mathcal D}$. Pad the point sequence by zeros after the last label. We claim
$$
\lim_{N\to\infty}\mathcal M_{N,C}(g)=
\mathbb E_{Q,R}\left[1_{\mathcal G_C}1_{\{R\le C\}}\,
g(\mathbf x,R)\,(R f(\mathbf x))^r\right]\prod_{j=1}^r |I_j|. \tag{12}
$$

Here are the approximation details. By (10)–(11) and the rank-deficiency estimates, all conditional contributions averaged over assignments are bounded uniformly on (7), also for $r=0$. Thus we may replace the distribution of the shell counts by the first $L$ coordinates of the independent mean-one sequence using the coupling of Section 4, while keeping the actual conditional prime laws. With these coupled counts the finite $\mathcal G_C$ event tends to $\mathcal G_C$. The further restriction $k-k_0\le t^{1/4}$ fails with probability $o(1)$ since the mean there is $O(\log t)$. The restrictions on $\log D,\omega(D)$ likewise fail with probability $o(1)$ by the independent geometric model and Mertens' estimates, giving expectations $O(\sqrt t)$ and $O(\log t)$ respectively. $R_D=R$ eventually almost surely since only finitely many prime exponents exceed one. These statements concern the unweighted variables **after** the uniform integral bound.

By uniform approximation it suffices to consider polynomial tests in finitely many coordinates and the last variable on $[0,1]^{\mathbb N}\times[0,C]$. Fix a bounded range of pivot indices and use only full rank. As in (10), replace the pivot labels by continuous ones: the polynomial test leaves the one-variable variation $O_g(X)$, and $X(MR_D)^r e^{-c t^{3/2}}=o(1)$. In the resulting integral over the pivots use the variables $u$ and
$$
y_j=M\left(\sum_i\sigma_{ji}x_i+\frac{\log b_j}{X}\right)\in I_j .
$$
The Jacobian cancels $X M^r$ up to the factor $1/|\det(w_{i_0},\ldots,w_{i_r})|$. This leaves $R_D^r e^{-u}\,du\,dy_1\cdots dy_r$ times the evaluated shell densities, test and determinant factor, with $u\ge0$.

Couple the signs using one infinite matrix, and the nonpivot labels by common independent uniform quantiles in the corresponding shells. For each fixed label the actual law tends to the continuous law; along the coupled sequence this gives almost sure convergence at all fixed indices. On $\mathcal G_C$ the uniform tails from Section 1 give convergence of the nonpivot totals and signed sums. For fixed $u,y_1,\ldots,y_r$, the total right-hand side tends to one and the signed right-hand sides to zero, uniformly over the allowed small ratios since $|\log b_j|\le\log D\le t^{3/4}$. The solved pivot coordinates therefore converge to the solution in (5). As in Section 3, boundary coincidences have probability zero in the limit. Thus the integral converges to (5) integrated in the nonpivots, with $g(\cdot,R)$ in place of $g$, and multiplied by $R^r\prod_j|I_j|$ since $\int_0^\infty e^{-u}du=1$. For bounded pivot indices all evaluated densities are bounded in terms of $C$ and the index cutoff. This justifies dominated convergence; restrictions failing with probability $o(1)$ can equivalently be handled by subsequences with almost sure eventual validity. Removing the pivot cutoff by (4) and (11), integrating over counts and the independent geometric variables, and restoring $c_N\to e^\gamma$, gives (12) by Section 3.

## 7. Identification and removal of the truncation

For $r=0$ formula (12) gives the limiting finite environment measure: the restriction of the independent $Q,R$ law to $\mathcal G_C,\ R\le C$, projected to $(\mathbf x,R)$. For fixed $C$, joint laws of this environment and the finite list of counts are tight: the environment lies in a compact product and first moments of counts are bounded. Along any weakly convergent subsequence the mixed factorial moments with continuous cylinder tests converge to those of the limit by uniform integrability, using (12) also at higher orders. Cylinder tests determine finite measures on the compact product. Thus under the limiting finite measure, conditional on the environment, **all** joint factorial moments of the counts equal those of independent Poisson variables of means
$$
R f(\mathbf x)|I| .
$$
Here each interval is listed once with its requested factorial order. The function $f$ can be taken measurable in the coordinates $\mathbf x$ alone by its construction from $f_h$. The conditional laws are determined: expand the generating function at $1$ with nonnegative increments by monotone convergence, obtaining the finite exponential generating function of the independent Poisson laws. This conditional step avoids any assumption that the unconditioned moments of the random rate determine its law. All subsequential limits are consequently the same.

The mass in (12) for $r=0,g=1$ tends to one as $C\to\infty$. The finite weighted measure before (7) omits only $o(1)$ of the uniform integer mass. Thus for any bounded test of the counts the effect of the restriction can be made arbitrarily small, proving the untruncated mixed Poisson limit. Finally $\log n/X\to1$ in probability. Replacing the temporary normalization by $A(n)$ preserves the count limit: squeeze the intervals between ones with endpoints enlarged or shrunk by factors tending to one, and use that the limiting random rate is finite so that fixed endpoints have no atoms. This includes intervals $(0,s]$ and proves (1).

By the tight upper estimate of the companion, the left side of (1) tends to zero as $s\to\infty$ after taking the stated limit. Hence $R f(\mathbf x)>0$ almost surely. The geometric factor is nonconstant: with positive probability all exponents are at most one, and with positive probability the exponent of two alone is at least two. Since it is independent of the positive finite $f(\mathbf x)$, their product cannot be constant.
