# Typical scale of a positive Kostka number

Let $\lambda,\mu$ be independent uniform partitions of $n$. We address [Melczer, Michelen and Mukherjee, Question 17](https://arxiv.org/abs/2003.12872). Under the law conditioned on $K_{\lambda,\mu}>0$, the random variable
$$
                   \frac{\log K_{\lambda,\mu}}{n^{7/8}}
$$
is tight and bounded away from zero in probability. Explicitly, for each $\epsilon>0$ its probability of lying in $[c_\epsilon,C_\epsilon]\subset(0,\infty)$ exceeds $1-\epsilon$ for all large $n$. Its moments of every fixed positive order are bounded. This determines the scale, leaving convergence in law open.

We use weakly increasing rows and strictly increasing columns. Write $D_k=\sum_{i\le k}(\lambda_i-\mu_i)$. Positivity is equivalent to $D_k\ge0$ for all $k$. We use the notation and estimates of the [leading-constant proof](../r007-graphical-partitions-and-dominance/equivalent.md) with $a=2$, $M\asymp\sqrt n$, $S=M^{3/2}$ and $b=\log 2$. All norms below refer to the conditioned law unless otherwise indicated.

## Transferring estimates

We need three consequences of that proof. Use $d$ for the Durfee side of either partition.

1. $(d-bM)/\sqrt M$ has bounded moments of all fixed orders. For either geometric array, on a dyadic block $L\le i<2L$ truncated to $i\le d$, the maximum absolute partial sum of $V_i=i(X_i-\mathbf E_d X_i)/M$ has $L^p$ norm $O_p(\sqrt L)$ for each fixed $p\ge2$. Here $\mathbf E_d$ is the original Boltzmann expectation given the side, and the same assertion holds with $Y$.
2. On $I=[bM/4,bM/2]\cap\mathbb Z$, the minimum of $D_k/S$ is bounded away from zero in probability.
3. Events of superpolynomially small probability under the independent Boltzmann laws remain negligible under conditioning, even after any fixed polynomial factor, by the size and dominance probabilities.

For 1 use the measures $\nu_D$ of [§4](../r007-graphical-partitions-and-dominance/equivalent.md#4-inserting-the-lattice-constraints). The original Boltzmann estimates follow from the Gaussian side tail and the independent centered sum maximal inequality, using the uniform exponential moments of $V_i$. They hold in every fixed moment uniformly under $\nu_D$ by (5) there and the reserved-array estimate, splitting a block at $m$ if necessary. To transfer any such moment bound, normalize the variable to have uniformly bounded moments. On $A(1)$ use (4) there. On $B\cap(A(j+1)\setminus A(j))$ use Cauchy–Schwarz under $\nu_{j+1}$ and (4). The mass of this set under $\nu_{j+1}$ is $O_q((2+j)^C j^{-q})$ for arbitrary $q$ by §6 and $\Pr(A(j+1))\ge Z$. Thus the resulting polynomial factors are summable for large $q$. The normalizing mass $\nu(B)$ is comparable to $Z$. Outside the side window all quantities at exact size are polynomially bounded, so 3 applies.

For 2 first restrict to $A(D)$ with $D$ fixed. Under $\nu_D$ the minimum converges in finite measures to the minimum in (8) there, which has no atom at zero by §5. On $B$ it is nonnegative. Thus the mass where it is below a small positive threshold is arbitrarily small in the limit. The remaining mass outside $A(D)$ is uniformly small as $D$ increases by §6.

## A weighted cost for the upper bound

Put $g(i)=i+i^3/M^2$ and $G(x)=\sum_{1\le i\le x}g(i)$ for integer $x\ge0$. We claim that for every fixed $p\ge2$,
$$
  V=\sum_i g(i)(\mu_i-\lambda_i)\ge0,\qquad
                   \|V\|_p=O_p(M^{5/2}).
$$
Indeed, the sum for $\lambda$ alone equals
$$
     \sum_{j\le d}G(\lambda'_j)+\sum_{j\le d}G(j) X_j ,
$$
since the columns to the right of the square have height multiplicities $X_j$. Work on the side window. In the second sum replace $X_j$ by $\mathbf E_d X_j$. The error on a dyadic block has norm $O_p(ML^{3/2})$ by 1 and summation by parts since $MG(j)/j$ increases and is $O(ML)$ there. The total is $O_p(M^{5/2})$. Replacing $d$ in this deterministic sum by $d_0=\lfloor bM\rfloor$ costs the same by 1, each affected term being $O(M^2)$.

For the first sum put $u_j=d_0+\sum_{j\le i\le d_0}1/(e^{i/M}-1)$. For $j\le d$ the column length is $d+\sum_{i=j}^d Y_i$. Thus
$$
 \|(\lambda'_j-u_j)\mathbf1_{j\le d}\|_p\ll_p M/\sqrt j
$$
on the side window, by summing $O_p(M/\sqrt L)$ over blocks meeting $[j,d]$ and allowing $O_p(\sqrt M)$ for the change in side. Extend $G$ by its polynomial formula. Since $u_j\ll M\log(eM/j)$ and $j\le M$ on this window, Hölder and the derivative bound for $G$ give
$$
 \|(G(\lambda'_j)-G(u_j))\mathbf1_{j\le d}\|_p
 \ll_p M^2 j^{-1/2}\log^3(eM/j).
$$
This sums to $O_p(M^{5/2})$. Replacing the cutoff in $\sum_{j\le d}G(u_j)$ by $d_0$ costs the same as before. Both partitions now have the same deterministic approximation, proving the norm bound.

An entry $j$ in row $i$ satisfies $j\ge i$. The total of $g(j)-g(i)$ is $V$, so $V\ge0$. The numbers of entries $j>i$ in each row determine the tableau. Counting all such arrays with the given cost and putting $z=M^{-3/4}$ gives
$$
 \log K_{\lambda,\mu}
 \le z V+\sum_{i\ge1}\sum_{d\ge1}-\log(1-e^{-zd(1+i^2/M^2)})
 \le z V+\frac{\pi^2}{6z}\sum_{i\ge1}\frac1{1+i^2/M^2}.
$$
Here $g(i+d)-g(i)\ge d(1+i^2/M^2)$ and the last bound follows by expanding the logarithm and summing in $d$. This proves the claimed upper moment bounds since $M^{7/4}\asymp n^{7/8}$.

## Filling blocks

Given $\epsilon>0$, take $\eta>0$ such that with probability at least $1-\epsilon/2$ for large $n$, $D_k\ge\eta M^{3/2}$ throughout $I$, using 2. Fill $I$ except for a final remainder by disjoint consecutive row blocks of length $l=\lfloor c_\eta M^{3/4}\rfloor$. With probability tending to one the variation in $\lambda_i$ on each block is at most $Cl$ and the difference between any row in its first quarter and any row in its last quarter is at least $c'l$. These estimates follow by Chernoff bounds for sums of independent $X_i^\lambda$ over the whole block and its middle half given the side under Boltzmann sampling. Their means are bounded above and away from zero in $I$, and their exponential moments are uniformly bounded near zero. Use 3 and the side window. Choose $c_\eta>0$ small enough that $Cl^2<\eta M^{3/2}$.

Make a partition $\nu$ from $\lambda$ by balancing the row lengths within each block, preserving each block total and distributing it as equally as possible in decreasing order. It remains decreasing across boundaries. The loss of any prefix sum inside a block is at most $Cl^2<\eta M^{3/2}$, and outside the blocks it is zero. Hence $\nu\unrhd\mu$ and
$$
 K_{\lambda,\mu}\ge K_{\lambda,\nu}.
$$
Here we use the elementary weight monotonicity of Schur polynomials. To recall its proof, a unit transfer from a higher to a lower coordinate making them closer cannot decrease the multiplicity. Fix the other diagonal weights of the polynomial $GL_H$ representation of character $s_\lambda$ and restrict their weight space to the remaining $GL_2$. Each irreducible summand contributes one on an interval symmetric about balance at its total degree. Symmetry and successive balancing transfers give the dominance assertion.

To bound $K_{\lambda,\nu}$ below, fill rows outside the blocks by their row number. Fill each block independently by tableaux on the alphabet of its own row indices, with the balanced content. This preserves strictness across blocks because the alphabets are ordered and disjoint. For the block shape $\tau$ the total count over all contents is
$$
 s_\tau(1^l)=\prod_{1\le i<j\le l}\left(1+\frac{\tau_i-\tau_j}{j-i}\right)\ge \exp(c''l^2)
$$
by the Weyl dimension formula and the separated quarters. There are at most $(n+1)^l$ contents on the size event, and the balanced one maximizes the count by the same weight monotonicity. Thus every block contributes logarithm at least a constant times $l^2$. Multiplication gives
$$
 \log K_{\lambda,\mu}\gg Ml\gg_{\eta} M^{7/4}.
$$
This gives the lower bound outside a set of conditional probability at most $\epsilon$, as required.

## Scope and comparison

[Melczer, Michelen and Mukherjee, Question 17](https://arxiv.org/abs/2003.12872) asks for typical behavior conditional on positivity. We use the uniform fixed-size partition law in that question. The positivity probability itself is treated in the [companion draft](../r007-graphical-partitions-and-dominance/equivalent.md). The upper bound here uses a cost growing cubically in the row index to account for the long tail of short rows. The lower bound balances consecutive blocks of rows on a macroscopic interval with positive surplus.

The literature screen included the question paper, arXiv combinatorics and probability listings, Semantic Scholar, DataCite, GitHub including the comparison repository, and Zenodo records on Kostka numbers. Exact computation and stretching a fixed pair of shapes have different parameters. We found no matching conditional scale theorem. This search cannot establish priority.
