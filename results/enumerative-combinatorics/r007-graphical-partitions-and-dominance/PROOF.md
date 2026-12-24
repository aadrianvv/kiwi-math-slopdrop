# The exponents for graphical partitions and dominance

> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/r007.md)

[Pittel](https://arxiv.org/abs/1603.00923) also bounds the probability of dominance between a partition and its conjugate. [Melczer, Michelen and Mukherjee](https://arxiv.org/abs/2003.12872) give polynomial upper bounds for the graphicality and comparability probabilities. [Pak and Robichaux, §9.2](https://doi.org/10.5802/alco.413) note that the bounds for dominance remain far apart. [Balister, Donderwinkel, Groenland, Johnston and Scott](https://arxiv.org/abs/2301.07022) fix the number of vertices and vary the degree sum. They list the fixed-sum asymptotic considered here as open.

Let $p(n)$ be the probability that a uniform integer partition of $n$ is a simple graph degree sequence, and $r(n)$ the probability that two independent uniform partitions of $n$ are comparable in dominance order. Let $G$ be the centered stationary Gaussian process of covariance
$$
 R(t)=(1+|t|/2)e^{-|t|/2},\qquad
 \theta=\inf_{T>0}\frac{-\log\Pr(\min_{0\le t\le T}G(t)\ge0)}{T}.
$$
Then $0<\theta<\infty$ and
$$
 p(2n)=n^{-\theta/2+o(1)},\qquad r(n)=n^{-\theta+o(1)}.
$$
[Pittel (2016), p. 3](https://arxiv.org/pdf/1603.00923v1#page=3) explicitly asks for the actual convergence rates of both probabilities. The proposed formulas give the rates on the logarithmic scale and address the more precise exponent formulation of [Melczer, Michelen and Mukherjee, Problems 15 and 16](https://arxiv.org/abs/2003.12872). We use the text of Problem 16 defining $r(n)$, correcting $p(n)$ in its display. The value is characterized by Gaussian persistence, without claiming a closed form. The older vanishing conjectures of Wilf (1982) and Macdonald (1979) were proved by Pittel (1999). Melczer, Michelen and Mukherjee already compare exponential walks to a Brownian functional by KMT and prove polynomial upper bounds. Our argument uses the Durfee square to keep both ends independent over virtually the full logarithmic range, then imposes the exact sizes in a final block.

A [subsequent proof](equivalent.md) strengthens both estimates to equivalents with finite positive constants.

## 1. The Gaussian exponent

With standard Brownian motion $W$ on the positive half line put
$$
 G(\log k)=(2k)^{-1/2}\int_0^\infty \min(1,k/x)\,dW(x),\qquad k>0.
$$
Integration of the product of two kernels gives $R$. This process has a continuously differentiable version, since the unnormalized integral is $W(k)+k\int_k^\infty x^{-1}dW(x)$ with derivative $\int_k^\infty x^{-1}dW(x)$. Nonnegative covariances and Gaussian association give supermultiplicativity of the survival probabilities (apply first on finite grids). These probabilities are positive on bounded intervals, for example by regressing on the starting value and using the continuous independent residual. Thus the infimum is a limit as $T\to\infty$. To see positivity, sample at a fixed spacing so large that all covariance matrices have eigenvalues in $[.9,1.1]$ by row sums. On $m$ samples, bounding the Gaussian density by $(1.1/.9)^{m/2}$ times that of independent variables of variance $1.1$ gives an exponentially small orthant probability.

The same exponent holds for any constant barrier $o(1)$ as $T\to\infty$. In fact shifting the white noise by $C\delta x^{-1/2}\mathbf1_{[1,e^T]}(x)$ raises the process by at least $\delta$ on $[0,T]$ for $T\ge2$ and a fixed large $C$, by integrating over $[k/e,k]$ or $[k,ek]$ inside the support. The squared shift norm is $C^2\delta^2T$. By Cameron–Martin and Hölder with exponent $q>1$, a shifted probability of an event of original probability $a$ is at most $a^{1-1/q}\exp((q-1)C^2\delta^2T/2)$. Apply this to pass from the $+\delta$ barrier to zero, and from zero to $-\delta$, then take $q\to\infty$ slowly as $\delta\to0$.

Useful explicit bounds are
$$
 \frac1{4\sqrt3}\le\theta\le\frac14.
$$
Indeed the normalized Lamperti transform of integrated Brownian motion has covariance $I(t)=(3e^{-|t|/2}-e^{-3|t|/2})/2$ by direct integration and persistence exponent $1/4$ (see [Aurzada and Kilian, §§1–2](https://arxiv.org/abs/2007.01254v2)). Using strict or weak inequalities here has the same effect, since regression on the starting value gives a continuous distribution of the minimum on compact intervals by the strictly positive covariance. With $x=|t|/2$ and $a=1/\sqrt3$, we have $I(t)\le R(t)\le I(at)$. The first inequality uses $1-e^{-2x}\le2x$. For the second, $3e^{(1-a)x}-e^{(1-3a)x}$ has value and derivative two at zero and nonnegative second derivative on the positive half line because $3(1-a)^2=(1-3a)^2$. Slepian's inequality gives the bounds.

## 2. Durfee coordinates and the final block

Use $n$ for the target size (even in the graphical problem). Set $b=\log 2$, and choose $M$ by
$$
 n=M^2\left(b^2+2\int_0^b\frac{x}{e^x-1}\,dx\right).
$$
Draw partitions with probability proportional to $e^{-|\lambda|/M}$. Conditional on size $n$ these are uniform. A Durfee square of side $d$ leaves independent diagrams on the right and below. For $1\le i\le d$, let $X_i$ count right-hand columns of height $i$ and $Y_i$ lower rows of length $i$. Given $d$ they are independent geometric variables with
$$
 \Pr(X_i\ge a)=\Pr(Y_i\ge a)=e^{-ia/M}\qquad(a\ge0\text{ integral}).
$$
Consequently the size equals $d^2+\sum_{i\le d}i(X_i+Y_i)$. For $k\le d$ the first $k$ rows and first $k$ columns have sums respectively
$$
 kd+\sum_{i\le d}\min(k,i)X_i,\qquad kd+\sum_{i\le d}\min(k,i)Y_i.
$$
The side probabilities are proportional to $e^{-d^2/M}\prod_{i\le d}(1-e^{-i/M})^{-2}$. The ratio of successive weights is $e^{1/M}(e^{(d+1)/M}-1)^{-2}$. Its logarithm has derivative at most $-2/M$ and derivative $O(1/M)$ near $bM$, with zero at $bM+O(1)$. Thus $|d-bM|\le\sqrt M$ has probability bounded below and $|d-bM|>\sqrt M\log M$ has probability smaller than every inverse power of $M$. In the narrower window the conditional expected size is $n+O(M^{3/2})$ by Riemann summation.

Here and below fix $c=b/2$. We use the following elementary bridge estimate for one array $X$ on $cM<i\le d$, $d/M\to b$. The probability that $\sum iX_i$ equals a specified integer is $O(M^{-3/2})$. If the centered target divided by $M^{3/2}$ is $z$ in a fixed compact set, the same probability is $\gg M^{-3/2}$ even with the additional requirement that the path of centered partial sums, divided by $M^{3/2}$ and linearly interpolated in relative index time, lies within any fixed positive uniform distance of the line $t\mapsto zt$ on $[0,1]$.

To prove this, the unconditioned paths converge by the functional CLT for independent triangular arrays to a Brownian motion with deterministic time change given by the integrated variance density $x^2e^x/(e^x-1)^2$ from $c$ to $c+(b-c)t$. The summands after division by $M$ have uniformly bounded moments of each fixed order. On any fixed positive-length subinterval of indices the same CLT has a uniform lattice local version for the sum, with lattice spacing $M^{-3/2}$ after rescaling. Indeed at frequency $|w|\le\pi$ the unscaled characteristic function is bounded by
$$
 \exp\left(-c_1\sum_i\sin^2(iw/2)\right)
 \le \exp(-c_2 M\min(1,M^2w^2)).
$$
The second bound follows for small $M|w|$ by the small-angle estimate, for bounded $M|w|$ away from zero by Riemann sums, and for large $M|w|$ by the geometric series. Fourier inversion and the CLT give the assertion. Conditional on the exact endpoint along a subsequence $z\to z_0$, the local estimates on the remaining segment give the finite-dimensional distributions of the Gaussian bridge to $z_0$ by weighting the unconditioned path by the last-segment probability divided by the full probability. Tightness on each half follows by the same bounded ratio, reversing the increments on the second half. The time-changed bridge has full support on continuous paths with those endpoints by Brownian bridge support and invertibility of the time change. This proves the estimate uniformly by subsequences.

In particular the unconditioned probability of size exactly $n$ is $\asymp M^{-3/2}$. For the upper bound reserve one final block in the wider side window. For the lower bound take the narrower window, use Chebyshev on the other summands (total variance $O(M^3)$), and apply the bridge estimate at the residual target.

## 3. A pair of low arrays

For two independent arrays of the geometric variables put
$$
 H_k=\sum_{i=1}^{m}\min(k,i)(X_i-X'_i),\quad
 m=\lfloor M/(\log M)^8\rfloor,\quad
 K=\lceil(\log M)^8\rceil,\quad J=\lfloor m/(\log M)^8\rfloor .
$$
For any deterministic $\delta_M=o(1)$,
$$
 \Pr(H_k\ge \delta_M M\sqrt k\text{ for }K\le k\le J)=M^{-\theta+o(1)}. \tag{1}
$$
Write $X_i=\lfloor ME_i/i\rfloor$ with independent mean-one exponentials, and likewise for $X'_i$. The centered differences of the rounding errors contribute at most $O(k\sqrt m\log M)$ simultaneously by Hoeffding, outside events of probability smaller than any inverse power. The KMT coupling (see also [Melczer et al., Lemma 13](https://arxiv.org/abs/2003.12872)) for the iid differences $E_i-E'_i$ of variance two matches their partial sums to $\sqrt2 W(i)$ with uniform error $O(\log^2 M)$ and the same exceptional probability. The resulting weighted error is $O(M\log^2 M)$ by summation by parts since $\min(k,i)/i$ decreases. Replacing the Brownian increment weights by $\min(1,k/x)$ on each unit interval costs a Gaussian error with standard deviation $O(M)$ since the squared oscillations sum to at most one. Extending the integral beyond $m$ costs standard deviation $O(Mk/\sqrt m)$. Allow a $\log M$ factor for simultaneous bounds. Altogether
$$
 H_k/(2M\sqrt k)=G(\log k)+o(1)
$$
uniformly on the indicated range outside a superpolynomially small failure event. The continuous-time gaps between the samples cost $o(1)$ as well, since the stationary continuous Gaussian derivative has supremum $O(\log M)$ there with the same tail bound by the Gaussian supremum inequality on unit intervals. Now $\log(J/K)\sim\log M$, proving (1).

We also have
$$
 \Pr(H_k\ge0\text{ for all }1\le k\le m)\ge M^{-\theta+o(1)} . \tag{2}
$$
The omitted ranges are covered by $O(\log\log M)$ dyadic intervals $a\le k\le\min(2a,m)$. Each block event has probability bounded below uniformly. Indeed the indices $a/2<i\le a$ give a common random offset with standard deviation comparable to $M\sqrt a$. The probability of exceeding any fixed multiple of this scale is bounded below by the CLT if $a\to\infty$, and by the exponential limit if $a$ stays bounded. The rest has expected supremum of absolute value $O(M\sqrt a)$ independently. For this last bound use the variance for the terms up to $a/2$, and for indices above $a$ use the maximal inequality on reversed partial sums of $X_i-X'_i$, with variance sum $O(M^2/a)$, multiplying by at most $2a$ by summation by parts. All events are increasing in the independent differences, so Harris's inequality and (1) prove (2).

In (2) we may additionally require that each array's centered total $\sum_{i\le m}i(X_i-\mathbf E X_i)$ be at most $M\sqrt m\log M$ in absolute value. The failure probability is superpolynomially small by Bernstein's inequality for uniformly exponential tails of $iX_i/M$.

## 4. Joining the scales

Use one partition and one ordered pair of arrays $(Y,X)$ for graphicality, or two partitions $\lambda,\mu$ and two ordered pairs $(X^\lambda,X^\mu)$ and $(Y^\mu,Y^\lambda)$ for the direction $\lambda\unrhd\mu$. Write $a=1,2$ respectively for the number of partitions, also the number of independent ordered pairs. An array in first position has sign $+$, the other sign $-$. For each pair we seek nonnegative differences of the corresponding cumulative sums, with a further margin $k$ required in the graphical case by Erdős–Gallai in Durfee form for even size [Melczer et al., Lemma 1](https://arxiv.org/abs/2003.12872). In the dominance case conjugation reverses dominance, so both comparisons are necessary.

**Upper bound.** Work in the wider side window for all partitions. For $K\le k\le J$ all indices above $m$ have weight $k$. The centered contribution from these indices in an array has absolute value at most $O(kM\log M/\sqrt m)$ except with superpolynomially small probability. This follows by Bernstein since the variance sum before multiplication by $k$ is $O(M^2/m)$ and the exponential scale is $O(M/m)$. Between two sides in the window the unequal expected contributions, including square terms, differ by $O(k\sqrt M\log M)$ since unmatched indices are near $bM$. Both errors are $o(M\sqrt k)$. Each comparison therefore requires the event in (1) with a vanishing negative barrier, up to negligible exceptions. These events involve only low indices. Given those indices, achieving all $a$ exact sizes costs at most $O(M^{-3a/2})$ by the final-block estimate. Dividing by the unconditioned size probabilities gives $M^{-a\theta+o(1)}$ as an upper bound.

**Middle blocks for a lower bound.** Take all sides in the narrower window. Require (2) and the additional size bounds in every pair. For $k>m$ the low contributions to comparisons remain nonnegative, being constant. Partition the indices $m<i\le cM$ into $O(\log\log M)$ blocks $(l,u]$ with $2l\le u\le4l$, by doubling and merging the last short block. On each, with probability bounded below independently of the block, require the following two properties for each pair.

* the contribution to its comparison is nonnegative simultaneously for all $k$,
* each individual centered weighted total on the block is at most $3M\sqrt l$ in absolute value.

Indeed the paths of centered weighted sums $\sum_{l<i\le v}i(X_i-\mathbf E X_i)/(M\sqrt l)$ in relative index time can be required to lie within $1/10$ of the lines $t$ and $-t$ respectively. This has uniformly positive probability by the functional CLT along every subsequence on which $l/M$ and $u/l$ converge. The variance density after scaling is bounded above and below by positive constants, using the continuous extension of $x^2e^x/(e^x-1)^2$ to zero. For comparison, multiply the increments by $w_i=\min(k/i,1)$, a decreasing sequence with $\max w_i\le4\min w_i$. The two lines give at least $2\min w_i$ in normalized units and the error by summation by parts is at most $.2\max w_i$. The expectations cancel. This proves both properties. The product cost over blocks is $M^{-o(1)}$ and the total size error per array through the middle blocks is $O(M^{3/2})$ by geometric summation.

**Exact sizes and the final comparisons.** Put $S=M^{3/2}$. For each partition the two remaining centered totals on $cM<i\le d$ must add to a prescribed value bounded by $C S$ in absolute value, for a fixed $C$, by the preceding bounds and the narrower side window. Prescribe the positive array's centered total in $[A S,(A+1)S]$ for a fixed sufficiently large $A>C+1$, and the negative array's total by the exact size. There are $\asymp S$ choices of the first lattice value, each giving an admissible lattice value for the second since the target size is integral. Require each normalized path to lie within uniform distance $1$ of the straight line through its endpoints. By the bridge estimate and independence this costs probability $\gg S^{-1}$ per partition, uniformly in the earlier choices.

For $1\le k\le d_{\min}$, the least side, the final centered contribution of a positive array is at least
$$
 S\left(A\min_{cM<i\le d}w_i-\max_{cM<i\le d}w_i\right),
$$
by summation by parts, and the negative array has at least the same favorable contribution with $A$ replaced by $A-C$. Here $\min w_i\ge k/(2M)$ and $\max w_i\le k/(cM)$. The deterministic differences from unequal sides, including the squares, cost $O(k\sqrt M)$ as before in the narrower window. Thus the margins can be made at least $B k\sqrt M$ for any fixed $B$ by choosing $A$ sufficiently large. This proves graphicality when $n$ is even.

For dominance both directions of comparison (rows and reversed columns) continue to hold through the larger side $d_{\max}$ if $B$ is large. Indeed there are at most $2\sqrt M$ additional indices, and every additional row or column has length $O(M)$ with an absolute constant independent of $A$ for sufficiently large $M$. For the smaller side these lengths are at most its side. For the larger side use the row and column lengths at index $d_{\min}$, which equal $d_{\max}$ plus sums of at most $2\sqrt M+1$ unweighted terminal variables. Their means sum to $O(\sqrt M)$ and their centered sums are $O_A(\sqrt M)$ by the path bounds and summation by parts with $1/i$. Thus the total possible loss is bounded by an absolute multiple of $M^{3/2}$.

For $k>d_{\max}$, column comparisons through $d_{\max}$ imply the row comparison by
$$
 \sum_{i\le k}\lambda_i=\min_{0\le t\le d_{\max}}
 \left(kt+n-\sum_{i\le t}\lambda_i'\right).
$$
Indeed $t=\lambda_k$ is a minimizer, with missing rows interpreted as zero. The same holds for $\mu$. This completes the dominance proof.

Multiplying the probabilities and dividing by the probability of the $a$ size constraints gives a lower bound $M^{-a\theta+o(1)}$. Either direction for comparability costs at most a factor two. Since $M\asymp\sqrt n$, the asserted exponents follow.

## Comparison

The graphicality rate was also studied numerically by [Wang and Purvis (2018)](https://doi.org/10.1109/CSCI46756.2018.00037). The polynomial upper bounds in Melczer, Michelen and Mukherjee already exclude the slower rates suggested in some earlier work. [Levy](https://arxiv.org/abs/2510.00007) studies restrictions on the parts. The above proposal concerns unrestricted uniform partitions. Literature checks included both comparison repositories, arXiv, Crossref, DataCite including dissertations, GitHub README searches and Zenodo. Some citation searches were rate limited. No matching exponent identification surfaced in these checks, which do not establish priority.

## Prior work and what is new

*Added in the verification campaign (2026-12).* The question is [Pittel (2016), p. 3](https://arxiv.org/pdf/1603.00923v1#page=3) (published in Adv. Math. 330 (2018)), who proves the upper bound $`e^{-0.11\log n/\log\log n}`$ for both probabilities and notes that it also bounds the probability that a partition dominates its conjugate. [Melczer, Michelen and Mukherjee](https://arxiv.org/abs/2003.12872) (IMRN 2021) prove $`p(n),r(n)\le Cn^{-0.0033}`$ and pose Problems 15 and 16; Erdős and Richmond (Combinatorica 13 (1993)) proved $`p(2n)\ge cn^{-1/2}`$. The ingredients used here are credited as follows: the Durfee form of the Erdős–Gallai criterion is [Melczer et al., Lemma 1](https://arxiv.org/abs/2003.12872); the KMT coupling and the comparison of the low rows and columns with a Brownian functional and a Gaussian process follow the framework of Melczer et al. (§2 there); the exponent $`1/4`$ for integrated Brownian motion is Sinai's, as recalled by [Aurzada and Kilian](https://arxiv.org/abs/2007.01254v2); Slepian's inequality, Harris's inequality and the existence of persistence exponents for stationary Gaussian processes with nonnegative correlations are standard. As of 2025, [Pak and Robichaux, §9.2](https://doi.org/10.5802/alco.413) and [Balister et al., §6](https://arxiv.org/abs/2301.07022) still describe the rates as open.

What this writeup adds: the identification of both exponents with the persistence rate $`\theta`$ of the stationary process with covariance $`R`$, with matching upper and lower bounds (Durfee coordinates under Boltzmann sampling, which cover the whole logarithmic range, together with a final block that imposes the exact sizes), and the bounds $`1/(4\sqrt3)\le\theta\le1/4`$. No closed form for $`\theta`$ is given. The strengthening to equivalents with positive constants (the claim in the ranking) is in [equivalent.md](equivalent.md). That proof uses the endpoint theorem of the separate draft [blocks.md](../../../self-posed/r031-finite-gaussian-kac-polynomials/blocks.md), applied to the kernel $`2^{-1/2}e^{-|x|/2}`$, which is not smooth at the origin; equivalent.md §2 explains why the proof of that theorem still applies.

## Reproducibility

*Added in the verification campaign (2026-12).* The proof does not depend on any computation. [check.py](check.py) is a `SANITY-ONLY` finite check of the Durfee reductions: for every partition of sizes 1 to 30 it checks the array formulas for cumulative rows and columns, and checks the Durfee form of the Erdős–Gallai test against an independent Havel–Hakimi test. For all ordered pairs of partitions of sizes 1 to 18 it checks that the row and column comparisons through the larger Durfee side are equivalent to dominance. Run `python3 check.py` (Python 3, standard library only, do not use `-O`); it takes about one second and prints

```
Sizes 1 to 30: 28628 shapes, 6087 graphical
Sizes 1 to 18: 361844 ordered pairs, 192030 with unequal Durfee sides, 148448 with the first dominating the second
```

The count of 6087 graphical partitions equals the sum of the terms of OEIS [A000569](https://oeis.org/A000569) for even sizes 2 to 30. The asymptotic and probabilistic estimates are not tested by any computation.

## Reviewed companion from the December campaign

Full cold proof PASS conditional on incumbent equivalent.md reference-shell, endpoint, and uniform reserved-array lattice local-limit estimates. At fixed Durfee side, graphical inequalities depend solely on difference field; independent symmetric Gaussian sum gets exact size bridge endpoint, reference-shell domination shows same Durfee law in TV and same symmetric path. Common mins A_i exactly independent of differences B_i before size condition; finite-prefix resampling with o_P(1) residual shift preserves comparison and factors independent rate-two exponential prefix through reserved lattice bridge. Dyadic low-index and split terminal-array moment bounds control centered tails; Riemann constants and exponential spacings give common independent Gumbel, extremity gap strictly positive by atomless skew test. Distinct from Pittel ordinary partitions and incumbent graphicality asymptotic. See [pittel-graphical-partitions-conditional-durfee-and-common-gumbel](supporting/pittel-graphical-partitions-conditional-durfee-and-common-gumbel.md).
