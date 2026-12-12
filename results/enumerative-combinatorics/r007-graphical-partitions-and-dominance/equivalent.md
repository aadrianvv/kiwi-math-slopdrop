# Leading constants for graphical partitions and dominance

Let $p(n)$ be the probability that a uniform partition of $n$ is graphical and $r(n)$ the probability that two independent uniform partitions are comparable in dominance order. With $\theta$ the persistence rate for $R(t)=(1+|t|/2)e^{-|t|/2}$ as in the [exponent proof](PROOF.md), we propose
$$
   p(n)\sim C_g n^{-\theta/2}\quad(n\text{ even}),\qquad
   r(n)\sim C_d n^{-\theta},\qquad 0<C_g,C_d<\infty.                 \tag{1}
$$
In particular $r(2n)/p(2n)^2$ has a positive finite limit. Also for all $n$ the probability that a uniform partition is dominated by its conjugate is asymptotic to $C_g n^{-\theta/2}$ with the very same constant. Thus among such partitions of even size, the proportion that are graphical tends to one.

The question of the two rates goes back to [Pittel, p. 3](https://arxiv.org/pdf/1603.00923#page=3). See also [Melczer, Michelen and Mukherjee, Problems 15 and 16](https://arxiv.org/pdf/2003.12872#page=11). We do not evaluate the constants numerically.

## 1. Sizes and comparisons

Use the Boltzmann distribution and notation in [§2 of the exponent proof](PROOF.md#2-durfee-coordinates-and-the-final-block). In particular $b=\log 2$, $n=M^2(b^2+2\int_0^b x/(e^x-1)\,dx)$, $c=b/2$, $m=\lfloor cM\rfloor$, $S=M^{3/2}$. The Durfee side $d$ satisfies $u=(d-bM)/\sqrt M\Rightarrow N(0,1/4)$. Indeed the log weight ratio is $-4(d-bM)/M+O((d-bM)^2/M^2+1/M)$ near $bM$. Summing gives relative weight $e^{-2u^2+o(1)}$ on compacts and the derivative bound gives a uniform Gaussian tail. Restrict to $|u|\le\log M$, with superpolynomially small loss. Outside the window the reference noises below can be sampled independently of the arrays.

Given the side take the independent geometric arrays $X,Y$ of that proof. Write
$$
 V_i^X=i(X_i-\mathbf E X_i)/M,\qquad
 \sigma(x)=x/(2\sinh(x/2)),\quad \sigma(0)=1.
$$
Expectations are given the side. The $V_i$ have variance $\sigma(i/M)^2$ and uniformly bounded exponential moments near zero. The exact size condition is
$$
 M^{-1/2}\sum_{i\le d}(V_i^X+V_i^Y)=z_M(d)
 =\frac{n-d^2-2\sum_{i\le d}i/(e^{i/M}-1)}S=-4bu+o(1),             \tag{2}
$$
uniformly in this window by Riemann summation.

Take $a=1$ for graphicality, $a=2$ for the ordered comparison $\lambda\unrhd\mu$. Form the $a$ ordered array pairs $(Y,X)$ or $(X^\lambda,X^\mu),(Y^\mu,Y^\lambda)$ respectively. For $1\le k\le d_{\min}$ test the difference of the corresponding cumulative sums, first minus second, subtracting also $k$ for graphicality. Require each result to be nonnegative. For domination by the conjugate omit the subtraction. In the two-partition case continue the row and reversed column tests through $d_{\max}$ using actual rows and columns. These are necessary and sufficient by [§4 of the exponent proof](PROOF.md#4-joining-the-scales), including the conjugate case by taking the dominant partition equal to the conjugate. For an array from side $d$, the cumulative sum at $k\le d$ is
$$
 kd+\sum_{i\le d}\min(k,i)/(e^{i/M}-1)
       +M\sum_{i\le d} w_k(i)V_i,\qquad w_k(x)=\min(1,k/x).
$$
Call the event of all comparisons $B$. Each test for $k\le m$ is normalized by dividing by $2M\sqrt k$.

## 2. A reference event and local conditioning

For each array take independent white noise $W$ on $[1,m+1]$. Write $T=\log(m+1)$ and $d_T(t)=\min(t,T-t)$. For each pair use
$$
 U(\log k)=\frac1{2\sqrt k}\int_1^{m+1} w_k(x)\,(dW^+(x)-dW^-(x)),
               \qquad 1\le k\le m+1.
$$
In logarithmic coordinates $s=\log x$ the normalized difference noise has kernel $g(s-t)=2^{-1/2}e^{-|s-t|/2}$. Its full-line covariance is $R$. Fix $\eta>0$ sufficiently small as specified below. Let $A(D)$ require all outputs above $-D e^{-\eta d_T(t)}$ throughout, $D\ge0$, and $Z=\Pr(A(0))$.

We use the [endpoint theorem for Gaussian moving averages](../../../self-posed/r031-finite-gaussian-kac-polynomials/blocks.md). Its proof also holds for this kernel. The differentiability estimate there, (4), uses the fundamental theorem of calculus into $L^2$ followed by integration, valid for the absolutely continuous kernel with its a.e. derivative bounded by $g/2$ in absolute value. Thus
$$
 Z\sim C_0 e^{-a\theta T},\qquad
 \Pr(A(D))/Z\longrightarrow C(D)\in[1,\infty)                      \tag{3}
$$
for fixed $D$. Under $A(D)$ the log-coordinate noises seen from both ends converge jointly on compact sets with independent ends, each locally absolutely continuous with respect to the ordinary noise law. Independent sum noises are unaffected. On each unit interval the conditional chance that any output comes within $\epsilon$ of its barrier is $O(\epsilon)$, uniformly in $D$. Moreover
$$
                    \Pr(A(D))/Z\le C(1+D)^C .                        \tag{4}
$$
Indeed drop tests within $\eta^{-1}\log(1+D)$ of the ends. For barrier zero this costs at most the right hand side by association and the uniform unit probability bound. For the remaining tests the sum of barrier changes over unit blocks is bounded, so §1 of the endpoint theorem applies.

On a log interval $I$ of length at most two, the marginal law of all the noises there under $A(D)$ has density at most $C(1+H)^C$ relative to their original law, where $H$ is the sum of suprema of the absolute noise primitives started at the left of $I$. Indeed by integration by parts the contribution to each output is bounded by $C H e^{-\mathrm{dist}(t,I)/2}$. Given these noises, discard tests within $l=2\log(1+H)+2$ of $I$. An independent replacement has its own $H$ bounded by a fixed constant with probability at least $1/2$. Therefore the conditional probability of acceptance is at most twice the unconditional probability of the retained tests with barriers lowered by $C'(1+H)e^{-\mathrm{dist}(t,I)/2}$. As for (4) this is at most $C e^{Cl}\Pr(A(D))$. The same reasoning works for any fixed length with constants depending on it. In particular any local random variable $F$ using these noises and independent auxiliary randomness satisfies
$$
               \|F\|_{L^p(A(D))}\le C_p \|F\|_{2p},\qquad p\ge1.      \tag{5}
$$
For fixed compact pieces we can include measurable functions of the left noise in the joint endpoint convergence. Approximate bounded functions by bounded continuous ones in ordinary $L^2$, using (5) and the limiting absolute continuity. Independent auxiliary randomness may also be included.

## 3. Coupling on a dyadic block

For each array separately couple its $V_i$ through $m$ on independent blocks $L\le i<2L$ for dyadic $L$, stopping at $m$. Use only the corresponding noise on $[L,\min(2L,m+1)]$ and local auxiliary randomness. For every fixed $p\ge2$ arrange
$$
 \left\|\max_j\left|\sum_{i=L}^j V_i-
           \int_L^{j+1}\sigma(x/M)\,dW(x)\right|\right\|_p
          \le C_p\sqrt L\, L^{-\rho},                               \tag{6}
$$
where $j$ runs over this block and we may use $\rho=1/32$.

For $L\le\sqrt M$ couple iid $E_i-1$ with $E_i$ standard exponentials to ordinary noise increments by a rule independent of $M$ for full blocks. Use $X_i=\lfloor ME_i/i\rfloor$. The cost of the centered rounding errors even summed absolutely is $O(L^2/M)$ and that of changing the noise integrand from $1$ to $\sigma(x/M)$ is $O_p(\sqrt L(L/M)^2)$ in maximal $L^p$ norm. For larger blocks couple $V_i$ directly to increments with integrand $\sigma(x/M)$.

In both couplings split into chunks of $q=\lfloor\sqrt L\rfloor$ indices with a possible shorter last chunk. Couple each standardized full chunk sum by increasing quantiles to the standardized Gaussian integral there, then sample the entries conditionally on the sum. This preserves the product law of the entries. The standardized sum has Kolmogorov distance $O(q^{-1/2})$ from normal by Berry–Esseen and uniformly bounded moments of each fixed order. The quantile coupling therefore has mean absolute error $O(q^{-3/8})$ by integrating the difference of distribution functions on $[-q^{1/8},q^{1/8}]$ and bounding the tails by fourth moments. Interpolation with $L^4$ gives $L^2$ error $O(q^{-1/8})$. The two standard deviations are comparable to $\sqrt q$ and have relative difference $O(1/M)$ or zero by smoothness of $\sigma$. Thus the independent centered unstandardized errors have second norms $O(\sqrt q\,q^{-1/8})$ and $p$-norms $O_p(\sqrt q)$.
By Rosenthal's inequality and the martingale maximal inequality the cumulative error over chunk endpoints has maximal norm
$$
          O_p(\sqrt L\,q^{-1/8}+(L/q)^{1/p}\sqrt q).
$$
The second term also bounds the maximum of within-chunk fluctuations by the same inequalities separately on each side and summing $p$th moments, including the final short chunk sampled independently. Taking $p\ge8$ proves (6) and covers smaller moments. In this argument subscripts on $O$ denote dependence of the constant.

Estimate (6) holds also under $A(D)$ by (5), and between cell endpoints by the same within-chunk bound for continuous noise integrals. Changing $\sigma$ to one costs an additional $C_p\sqrt L(L/M)^2$. Thus replacing the weighted sum of $V_i$ through $m$, divided by $2\sqrt k$, by the corresponding reference integral costs on each block at most
$$
 C_p\min(1,k/L)\sqrt{L/k}\,(L^{-\rho}+(L/M)^2)
$$
in conditional norm by integration by parts with $w_k$ (place each atom at $i$, using also the within-cell bound). This holds for the supremum over comparable $k$ with a fixed factor. Summing over blocks gives $C_p(k^{-\rho}+\sqrt{k/M})$. We may take the reference at any $t$ with $k=\min(m,\lfloor e^t\rfloor)$, since varying its argument by at most two in the original coordinates costs $O_p(1/k)$ uniformly on a log unit interval. Indeed $U$ is differentiable and its derivative is a difference of two one-sided exponential convolutions with bounded maximal norms there by (5), integration by parts and geometric summation.

## 4. Inserting the lattice constraints

Include the side window and all $a$ exact size events in a finite measure $\nu_D$ obtained by conditioning on $A(D)$, restricting to those events and multiplying by $S^a$. Its total mass is bounded uniformly. Indeed given the sides and initial arrays, the final arrays $m<i\le d$ are independent with the original laws before imposing sizes. Reserve one per partition and apply the uniform $O(1/S)$ bound of [§2 of the exponent proof](PROOF.md#2-durfee-coordinates-and-the-final-block). This bounds integrals of nonnegative functions of the initial arrays, noises, sides and any one final array per partition by a constant times their integrals before imposing sizes. In particular (5)–(6) still give the stated moment bounds. Each final array has, in every fixed moment, bounded supremum of its partial sums of $V_i/\sqrt M$ by the same maximal inequalities, reserving its partner. At $k\le m$ its normalized contribution is therefore $O_p(\sqrt{k/M})$ by summation by parts. The normalized deterministic differences in §1 are bounded by $C(1+\sum |u|)\sqrt{k/M}$.

Consequently on any log unit interval at distance $l$ from the nearer endpoint, the supremum of the discrepancy between the reference outputs and the corresponding normalized tests at $\min(m,\lfloor e^t\rfloor)$ has $L^p(\nu_D)$ norm at most
$$
                          C_p e^{-\rho l}.                          \tag{7}
$$
This includes both pairs in the dominance problem. Take $\eta=\rho/2$. For fixed $D$ the $\nu_D$-mass of failure of any test in $J\le\log k\le T-J$ tends to zero uniformly as $J\to\infty$. Sum the margin estimates of §2 with tolerance $D e^{-\eta l}+e^{-\rho l/2}$ and use (7) with Markov's inequality. The margin estimates pass to $\nu_D$ by the same reserved-array bound.

## 5. Joint endpoint limits

First work under $A(D)$ before imposing sizes. At each fixed integer $k$ the normalized comparison converges to
$$
       (2\sqrt k)^{-1}\sum_{i\ge1} w_k(i)(E_i^+-E_i^-)
$$
using the left limiting noises and the auxiliary randomness of §3. Every finite set of blocks converges by §2, since the rounding vanishes there. The tails from $L\gg k$ have first moments $O(\sqrt{k/L})$ per dyadic block by (5) and the original variance bound. Each such limit has no atom at zero. In fact given the suffix after the first full log prefix of integer length at least two, the prefix noises are absolutely continuous by [§2 of the endpoint theorem](../../../self-posed/r031-finite-gaussian-kac-polynomials/blocks.md#2-resampling-and-uniqueness). We may instead cut at any dyadic block boundary beyond that integer length by conditioning first on the suffix of a longer integer prefix and then on the intervening noise, using disintegration of an absolutely continuous law. The local auxiliary uniforms remain independent. Under ordinary noise with those uniforms the prefix exponentials have a product density. This proves atomlessness after adding any suffix contribution.

Jointly, the initial paths
$$
      P_M(v)=M^{-1/2}\sum_{i\le \min(m,Mv)}V_i,\qquad 0\le v\le c
$$
with linear interpolation converge to continuous paths from the right limiting noise. Indeed (6) makes the uniform error in replacing the sums by the corresponding integrals against $\sigma(x/M)dW(x)/\sqrt M$ tend to zero in mean by geometric summation. The interval below $\delta M$ costs $O(\sqrt\delta)$ in maximal first moment by (5). On the remaining compact piece the change of coordinates $s=\log((m+1)/x)$ gives weight $\sqrt{c e^{-s}}\sigma(c e^{-s})$ in the limit, integrated from $\log(c/v)$ up to $\log(c/\delta)$. Integration by parts gives continuity in the noise primitives, with the cell endpoints shifted by at most $1/M$ in $v$. These limits are independent of the left limits and the sides.

For each partition add two independent Gaussian paths on $[c,b]$ starting at zero with independent increments of variance density $\sigma^2$, independent across partitions and of the preceding variables. To pass to the $\nu_D$ limit, require their endpoints to sum to
$$
                     z=-4bu-P^X(c)-P^Y(c)
$$
and weight by the density of that sum at $z$. This gives joint weak convergence of finite measures. Indeed before conditioning, the final paths of partial sums of $V_i/\sqrt M$ converge to these Gaussian paths by the functional CLT, rescaling the domain linearly to $[c,b]$. Keep the positive array free and apply the lattice local CLT and bridge convergence of [§2 of the exponent proof](PROOF.md#2-durfee-coordinates-and-the-final-block) to the negative array at the residual target. This target is always on the correct shifted lattice by integrality of $n$. After multiplication by $S$ probabilities are uniformly bounded and converge to the Gaussian endpoint density whenever the standardized target converges. Thus convergence holds jointly, for example by representing the preceding convergent variables with almost sure convergence and applying bounded convergence to bounded continuous tests. The same argument without reference conditioning, using the ordinary functional CLT on initial arrays, gives $\Pr(\text{size }n)\sim C_* / S$ with $0<C_*<\infty$.

Join the initial limiting paths to the final increments, writing $Q$ for the whole path on $[0,b]$. For $k/M\to v$ in a compact subinterval of $(0,b]$, $k\le d_{\min}$, the comparisons divided by $S$ converge as processes to
$$
  2v(u^+-u^-)+\int_0^b \min(1,v/x)\,d(Q^+-Q^-)(x).                 \tag{8}
$$
Indeed the per-index deterministic contribution from changing the side is asymptotic to $2k$ near $bM$ (including the square term), the graphical subtraction is negligible, and summation by parts gives continuity in the paths uniformly on these intervals. The weights have bounded variation and the linear change of domain tends uniformly to the identity.

The $O(\sqrt M)$ extra comparisons between sides for bounded $u$ change the scaled tests by $o(1)$ in measure. Each row or column there has length $bM+o(M)$ uniformly. For the upper bound use the length at $d_{\min}$ and the terminal $O(\sqrt M)$ geometric entries as in the exponent proof. For the lower bound on the smaller side there are with probability tending to one at least $d_{\max}-d_{\min}$ extra rows and columns of length at least $(b-\epsilon)M$ for each fixed small $\epsilon>0$. Indeed the corresponding terminal interval of indices has unweighted sum of mean of order $\epsilon M$ and fluctuations $O(\sqrt M)$ in second norm by the reserved-array estimate. Now let $\epsilon$ decrease and use tightness of the sides.

On any such compact interval the joint minimum in (8) has no atom at zero. Conditional on the sum of the two final paths in each partition, their differences are still free Gaussian paths. A common direction adding positive multiples of $\sigma^2(x)\,dx$ to positive increments and subtracting the same from negative ones increases every test uniformly there. Conditioning on the remaining Gaussian coordinates proves the assertion. Thus both compact ends have convergent test masses and by §4 so does $\nu_D(B)$.

## 6. Removing the reference condition

Write $\nu$ for the measure with size and side restrictions and factor $S^a$, without any reference conditioning. Then $\nu(B\cap A(D))/Z$ converges by (3). For integer $j\ge1$,
$$
  \nu(B\cap(A(j+1)\setminus A(j)))/Z\le C_p (2+j)^C j^{-p}.
$$
Indeed under $A(j+1)$ there must be a discrepancy at least $j e^{-\eta(l+1)}$ on some unit interval, so use (7), sum over intervals, and apply (4). This is summable for large fixed $p$. As the events exhaust the space, $\nu(B)/Z$ has a finite limit, unchanged on omitting the $k$ subtraction in the graphical case since every fixed-$D$ limit is unchanged.

To see strict positivity, first use only low arrays through $m$, with no size constraint. For each pair require
$$
             \sum_{i\le m} w_k(i)(V_i^+-V_i^-)\ge0
                     \quad(1\le k\le m).
$$
Call the joint event $B_0$. Its probability is $\gg Z$. Indeed under $A(0)$ the middle tests on $J\le\log k\le T-J$ pass with probability at least $1/2$ for fixed sufficiently large $J$ by §3 and the margin bound. Each remaining dyadic interval of tests has unconditioned probability bounded below by the block argument of [§3 of the exponent proof](PROOF.md#3-a-pair-of-low-arrays), which uses only variance and moment bounds valid up to $cM$. Apply Harris's inequality to the middle and these boundedly many end events, all increasing in the independent differences.

The same summable estimate applies to $\Pr(B_0\setminus A(D))/Z$ by summing the shells from $D$ onwards, now using §3 alone. Thus for large fixed $D$ we retain probability $\gg Z$ inside $A(D)$. Under $A(D)$ the individual initial endpoints $P_M(c)$ are tight by §5. By (4), imposing a large fixed bound on these endpoints still retains probability $\gg Z$. Restrict independently to $|u|\le1$ for each side. The [final-block construction of the exponent proof](PROOF.md#4-joining-the-scales) now supplies all required margins and exact sizes at conditional cost $\gg S^{-a}$. Its only initial inputs are nonnegative contributions, constant for $k\ge m$, and bounded normalized totals, both available here. This proves positivity.

Divide by the size probabilities and use $T=\log M+\log c+o(1)$ and (3). For comparability double the ordered answer, since equality has exponentially small probability on the $\sqrt n$ scale by the partition asymptotic. The discarded side tails are negligible even after all polynomial factors. This proves (1).

## Scope

We checked the two project collections, arXiv, zbMATH, Crossref and DataCite including theses, Zenodo, GitHub README results and available Semantic Scholar citations for graphical partitions, graphicality, Pittel, partition comparability, dominance and persistence. [Blum (2021)](https://arxiv.org/abs/2103.03196) uses Frobenius coordinates for upper and lower bounds. [Levy (2025)](https://arxiv.org/abs/2510.00007) imposes restrictions on parts. We found no earlier equivalent for either unrestricted probability. Some citation and database queries were rate limited and the searches do not establish priority.

## Two nearby counting models

[Counting graphic sequences via integrated random walks](https://arxiv.org/abs/2301.07022) fixes the number of vertices and allows the total degree to vary. Here the total degree is fixed and the number of parts varies. [Entangled states are typically incomparable](https://arxiv.org/abs/2406.03335) concerns the order on random spectra from Haar states. Neither sampling law is uniform on integer partitions of a fixed integer.
