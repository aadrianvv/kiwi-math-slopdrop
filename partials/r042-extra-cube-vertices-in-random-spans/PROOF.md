# Higher-order terms for extra sign vectors through codimension two

> **Verification campaign (2026-12):** VERIFIED — [report](../../review/reports/r042.md)

Take independent uniform $v_1,\ldots,v_r\in\{-1,1\}^n$. Let $H$ count the **antipodal pairs** of sign vectors in their real span other than the sampled pairs. We use $(c+o(1))^n$ as an error bound meaning $O_\eta((c+\eta)^n)$ for every fixed $\eta>0$. All bounds below are uniform in the indicated ranges of $r$.

**Theorem 1.** For $1\le r\le n-2$,
$$
\begin{aligned}
 \mathbb E H={}&4\binom r3(3/4)^n+16\binom r5(5/8)^n
                    +64\binom r7(35/64)^n+O((1/2+o(1))^n),\\
 \Pr(H>0)={}&4\binom r3(3/4)^n
       +\left[16\binom r5-48\binom r4\right]\,(5/8)^n
       +O(n^{15}(9/16)^n).
\end{aligned}
$$
Odlyzko and then Kahn, Komlós and Szemerédi obtained the leading probability term, the latter for $r\le n-C$ with $C$ sufficiently large. Here the probability expansion includes the second term, the expectation includes three terms and both reach $r=n-2$. The endpoint $r=n-1$ is **not** proved here. See [the prior-work discussion](PRIOR.md) for a previous claim covering that endpoint and the status of its proof.

**Theorem 2.** For $1\le r\le n-1$ the probability of linear dependence is
$$
     \sum_{a=1}^4 2^{2a-1}\binom r{2a}
                  \left(\frac{\binom{2a}a}{2^{2a}}\right)^n
             +O((1/4+o(1))^n).
$$
[Xie, Theorem 7](https://arxiv.org/abs/2609.29756v2) gives the leading dependence term through $r=n-1$. Theorem 2 adds three exponential orders. This is the counterpart of the first four terms proposed for square matrices by [Arratia and DeSalvo](https://arxiv.org/abs/1105.2834). The key point is the same error bound for the event that **any minimal dependent subset** other than the listed types occurs. This permits adjoining another random vertex and summing over the cube even when the initial vectors are dependent.

**Source questions.** The probability in Theorem 1 is the failure probability in the Kalai–Linial–Odlyzko conjecture, stated in [Xie, §1.3, p. 3](https://arxiv.org/pdf/2609.29756v2#page=3): the span of $v_1,\ldots,v_r$ contains no sign vector other than $\pm v_1,\ldots,\pm v_r$ with probability $1-o(1)$ up to $r=n-1$, and the failure probability is asymptotic to $4\binom r3(3/4)^n$. Theorem 1 proves this asymptotic with a second term for $r\le n-2$ only. The leading term of Theorem 2 is the Kahn–Komlós–Szemerédi conjecture that their Corollary 4(a) holds up to $r=n-1$, settled in [Xie, §1.6, Theorem 7, p. 5](https://arxiv.org/pdf/2609.29756v2#page=5). In both theorems the matrices are $n\times r$ with independent uniform $\pm1$ entries, $n\to\infty$, and the implied constants do not depend on $r$.

## Prior work and what is new

* **Known ingredients.** The leading term $4\binom r3(3/4)^n$ of $\Pr(H>0)$ is due to Odlyzko (1988) for $r\le n-10n/\log n$ and to [Kahn, Komlós and Szemerédi (1995), Corollary 4(b)](https://doi.org/10.1090/S0894-0347-1995-1260107-2) for $r\le n-C$. Odlyzko's estimate as restated in [Irmatov, (1.1), p. 2](https://arxiv.org/pdf/2405.05082v1#page=2) already places the next correction at order $r^4(5/8)^n$. [Irmatov (2024), Theorem 1.2](https://arxiv.org/pdf/2405.05082v1#page=3) claims the leading asymptotic through $r=n-1$ with error $O((5/8+o(1))^n)$; [Xie, §1.3](https://arxiv.org/pdf/2609.29756v2#page=3) states that he does not see how that proof gives the asymptotic, and [irmatov.md](irmatov.md) gives a counterexample to its intermediate bound (2.18). The leading dependence term $2\binom r2 2^{-n}$ with error $O(2^{-n}e^{-cn})$ for $r\le n-1$ is [Xie, Theorem 7](https://arxiv.org/pdf/2609.29756v2#page=5). The templates $11,1111,1^6,1^8$ and rates $1/2,3/8,5/16,35/128$ are those of [Arratia and DeSalvo, Conjecture 1](https://arxiv.org/pdf/1105.2834#page=3) for square matrices. Input (1) is assembled from [Tikhomirov, §§4–5](https://arxiv.org/pdf/1812.09016v4#page=26) (Corollary 4.3, Lemmas 5.1, 5.3, 5.6, Corollary 5.5); the kernel-after-deleting-rows step resembles [Jain, Sah and Sawhney, *Rank deficiency of random matrices*](https://arxiv.org/abs/2103.02467). The bound $\binom94/2^9$ is the Erdős–Littlewood–Offord bound (Sperner), and the remaining tools (compressible/incompressible splitting, nets, Bonferroni) are standard.
* **What this writeup adds.** The bound $O((1/4+o(1))^n)$ for minimal dependences of $n\times(n-1)$ sign matrices other than equal-coefficient relations on at most eight columns; from it, the four-term expansion of Theorem 2 for $r\le n-1$, the three-term expansion of $\mathbb E H$, and the two-term expansion of $\Pr(H>0)$ with explicit coefficient $16\binom r5-48\binom r4$, uniformly for $r\le n-2$. For $n-C<r\le n-2$ even the leading term of $\Pr(H>0)$ had no accepted proof before (apart from Irmatov's disputed claim). The endpoint $r=n-1$ remains open here. A fuller discussion is in [PRIOR.md](PRIOR.md).

## Reproducibility

The proof uses no computation and the folder bundles none. The finite per-coordinate probabilities of §5 ($5/8$ for coherent triple pairs, at most $9/16$ for every other pair and every threefold intersection, and the count $48\binom r4$) can be checked by exhaustive enumeration over $\{-1,1\}^r$ for small $r$; the verification campaign did so for $r=6,7$ as a sanity check (see the report).

## 1. An input from inversion of randomness

Call a unit vector in $\mathbb R^N$ compressible if within Euclidean distance $\nu$ of a vector supported on at most $\delta N$ coordinates, and incompressible otherwise. For any fixed $\delta,\nu\in(0,1/4)$, fixed nonnegative integer $a$, $\eta>0$ and $B>0$, let $A$ have $N-a$ independent uniform sign rows of length $N$. With probability at least $1-e^{-BN}$, **every** incompressible unit vector $x\in\ker A$ satisfies
$$
                  \Pr_\xi(\langle\xi,x\rangle=0)\le(1/2+\eta)^N,        \tag{1}
$$
where $\xi$ is an independent uniform sign vector. All assertions of this kind are for sufficiently large dimensions.

For clarity we give the reduction to [Tikhomirov, §5, pp. 26–28](https://arxiv.org/pdf/1812.09016v4#page=26). Use his threshold $\tau(x)=T_{1/2}(x,L)$, the supremum of $u\in(0,1]$ for which the maximum mass of a radius-$u$ interval for $\langle b,x\rangle$ exceeds $Lu$, with $b$ uniform on $\{0,1\}^N$. Then the sign atom is at most $L\tau(x)$ by $\xi=2b-\mathbf1$. Fix $0<\alpha<\min(\eta,1/4)$. Here is precisely the net input used, in the notation of the construction of $\mathcal N_T$ on those pages, taking $p=1/2$ and shift $-1/2$.

* For constants $L,C,K$ depending on $\delta,\nu,\alpha$ we have $\tau(x)\le K/\sqrt N$ on incompressible vectors. For every fixed $M\ge1$ and dyadic level $T=2^{-j}K/\sqrt N$, $j\ge0$, with $D=\lfloor\nu/T\rfloor-1$ in $[1,(1/2+\alpha)^{-N}]$, there is a deterministic set $\mathcal N_T$ of at most $e^{-MN}(CD)^N$ integer vectors. Every incompressible $x$ with $T/2<\tau(x)\le T$ has
$$
                 \|y-\sqrt N x/\tau(x)\|_\infty\le1
                       \quad\text{for some } y\in\mathcal N_T.
$$
* For every $y$ in this set and $u\ge\sqrt N$,
$$
                    \Pr_\xi(|\langle \xi,y\rangle|\le u)
                         \le C T u/\sqrt N.
$$

Indeed the threshold upper bound is Lemma 5.1. Properties (a)–(d) on p. 27 follow from the rounding Lemma 5.3 and give the rounding and small-ball assertions after multiplying the shifted Bernoulli form by two (use monotonicity at $u<2\sqrt N$). The lower concentration property (c), Corollary 5.5 and Lemma 5.6 put these vectors in at most $C^N$ permutations of an admissible set, each restricted to concentration at least $L_{4.3}/D$ by taking $L$ large enough. Corollary 4.3 with parameter $\alpha$ bounds the restricted cardinality by $e^{-MN}(C D)^N$. Its constant $L_{4.3}$ is independent of $M$, so the arbitrary fixed exponent $M$ can be chosen last. These deterministic nets do not require a particular number of matrix rows.

Except on an event of probability $\le e^{-(B+2)N}$ we have $\|A\|\le C_B\sqrt N$ by the usual sign matrix operator norm bound (also immediate by a fixed mesh sphere net and Hoeffding). Any rounded kernel vector then gives $\|Ay\|\le C_B N$. For fixed $y$ the small-ball bound gives
$$
           \Pr(\|Ay\|\le C_B N)\le (C'_B T)^{N-a}.
$$
Indeed $\mathbb E\exp(-|\langle\xi,y\rangle|^2/N)\le C'T$ by integration, and one applies Markov to the product. The union bound at this level is therefore at most $e^{-MN}C_B''{}^N T^{-a}$ since $DT\le\nu$. To violate (1) one needs only levels with $T\ge (1/2+\eta)^N/L$, hence $D\le(1/2+\alpha)^{-N}$ eventually. There are $O(N)$ such levels and $T^{-a}\le e^{O_a(N)}$. Choosing $M$ sufficiently large proves (1).

## 2. Extending a bounded number of fixed columns

We use two elementary small-ball facts. Uniformly over unit vectors $x$ of arbitrary dimension, for every $\zeta>0$ there is $u>0$ such that
$$
 \Pr(|\langle\xi,x\rangle|\le u)\le 1/2+\zeta .
$$
For each fixed $\rho>0$, on unit vectors at distance at least $\rho$ from all vectors supported on at most eight coordinates, the bound improves to
$$
                \Pr(|\langle\xi,x\rangle|\le u)\le 63/256+\zeta .       \tag{2}
$$
To see this take a hypothetical counterexample sequence with $u\downarrow0$, order absolute coefficients decreasingly, pad by zeros and pass to coordinatewise limits. If the first coefficient has positive limit, conditioning off it gives the first assertion. Otherwise the Lindeberg theorem gives a continuous normal limit. For (2), if coefficient nine has positive limit, condition on all but the first nine and apply the Littlewood–Offord bound $\binom94/2^9$ by Sperner's theorem (comparable subsets differ by more than the interval length). Otherwise the tail after eight coordinates has variance at least $\rho^2$ and maximal coefficient tending to zero. Pass to a subsequence with convergent tail variance. Its normal limit is continuous, so its maximal mass on shrinking intervals goes to zero.

Here and below we use the following elementary net consequence. If the atom-neighborhood bound at some fixed radius for unit vectors in a class is $p<1$, then for a sign matrix with $N-O(1)$ rows and $N+O(1)$ columns the probability of a kernel unit vector in the class which is also compressible is at most $(p+\zeta)^N$, for any $\zeta>0$ and sufficiently small fixed $\delta,\nu>0$. Indeed discard an operator norm tail $\|\cdot\|>K\sqrt N$ of arbitrarily small exponential base by taking $K$ large. Cover the compressible part of the class at fixed mesh $h$ by centers **in the class**, using $\nu<h/8$ and first covering each sparse unit ball at mesh $h/4$, then choosing a representative in each occupied covering ball enlarged by $\nu$. For fixed $h$ the number of centers has exponential base arbitrarily near one as $\delta\downarrow0$, by the support count and the usual ball net bound. A center near a kernel vector has at most $K^2 h^2 N/u^2$ rows with absolute inner product above $u$. The binomial union bound for each center has base tending to $p$ or smaller as $h\downarrow0$. This proves the assertion, with the same argument for distance to a fixed-size support class by a polynomial-size net.

**Extension lemma.** For any fixed number $a$ of linearly independent deterministic columns in $\mathbb R^N$, adding $N-a$ independent uniform sign columns fails to give full rank with probability at most $(1/2+\eta)^N$, uniformly over the deterministic columns.

Indeed any dependence involves a random column. Omit one such column, taking a union bound over the possibilities. A unit normal to the other columns annihilates $N-a-1$ independent sign columns. The chance there is any compressible such normal is at most $(1/2+\eta/3)^N$ by the first small-ball bound and net argument with sufficiently small parameters. Outside this exception apply (1) with $a+1$, error $e^{-2N}$ and tolerance $\eta/3$. Choose a normal measurably from the exposed columns. The omitted independent column must be perpendicular to it, giving the assertion after absorbing the polynomial loss. The same bound holds when adding fewer columns, by padding to square size.

## 3. Large minimal dependences

Let $A$ be $n\times(n-1)$ with i.i.d. uniform signs. We claim the probability that it has a minimally dependent column subset of size at least nine is $O((1/4+o(1))^n)$. Fix any target base $1/4+\eta$, with $\eta>0$ arbitrarily small. For a minimal dependence take a unit kernel vector $x$ supported exactly on the subset.

First consider the event that the matrix has an incompressible kernel vector. If the columns are dependent the row space has a spanning set of $n-2$ rows, padding a basis as needed. For each of the $\binom n2$ choices apply (1) with $N=n-1,a=1,B=3$ to the exposed rows. When their kernel has an incompressible unit vector, choose one measurably. If those rows span, both remaining independent rows must annihilate this vector. Therefore the cost is at most
$$
          \binom n2\left[e^{-3(n-1)}+(1/2+\zeta)^{2(n-1)}\right].
$$
Here and below $\zeta>0$ can be chosen arbitrarily small in terms of $\eta$.

Next choose a small fixed $\rho>0$. Compressible $x$ at distance at least $\rho$ from all eight-sparse vectors are handled by (2) and the net argument, with base $63/256+2\zeta$ for sufficiently small $\delta,\nu$. For the remaining $x$ let $J$ be the eight largest coordinates. The columns in $J$ are independent by minimality. Except for an operator norm tail of probability at most $e^{-3n}$, their matrix has least singular value at most $2K\rho\sqrt n$, by restricting and normalizing $x$ on $J$. For each fixed $J$ this event concerning **only those eight columns** has probability at most $(1/2+\zeta)^n$ by the first small-ball bound and the fixed-dimensional net argument, taking $\rho$ sufficiently small after fixing $K$. Condition on the columns in $J$ being independent and satisfying this event. By the extension lemma the conditional probability of dependence of the entire matrix is at most $(1/2+\zeta)^n$. Thus the cost of this case is bounded by
$$
                      e^{-3n}+\binom n8(1/2+\zeta)^{2n}.
$$
The choices are made in order $\zeta,K,\rho,\delta,\nu$. This proves the claim. It holds for every $r\le n-1$ by adjoining extra random columns, since minimal dependence of a specified subset persists. The two compressible bounds also hold for square matrices.

For a minimal dependence on at most eight specified columns, its coefficients are determined up to scale by the span of the sign rows restricted to those coordinates. There are boundedly many possible spans. If two nonzero coefficients have different absolute values, fixing the other signs leaves at most one of the four possibilities for these two signs. Thus all such events together have probability $O(n^8 4^{-n})$. Otherwise the dependence has equal absolute coefficients and even support. Each support of size $2a$ admits $2^{2a-1}$ choices of signs up to global reversal, each giving dependence with probability $(\binom{2a}a/2^{2a})^n$. Two different such events cost at most $4^{-n}$ jointly, by conditioning in each row off a nonsingular two-column minor of the two relations. The first two Bonferroni inequalities now prove Theorem 2.

## 4. Counting extra pairs

For every odd $t\in\{3,5,7\}$, take a $t$-subset of the sampled indices and form a signed sum of the corresponding vectors, with signs up to global reversal. Call it a witness if its output is in the sign cube. For each such choice this has probability
$$
               \left(2\binom{t}{(t-1)/2}/2^t\right)^n .
$$
Each output counts as one antipodal pair. The probability it equals a sampled pair is $O(r2^{-n})$ per choice. Indeed for an outside index condition on the sum. For an inside index use the bound $1/2$ per coordinate for any fixed nontrivial sign relation. Two distinct choices agree up to sign with probability at most $2^{1-n}$ for the same reason. Thus replacing the number of witnesses by the number of distinct new pairs they supply costs $O(n^{14}2^{-n})$ in expectation.

Any other extra vertex $y$ gives a minimal dependence involving $y$ in the augmented matrix, by representing it in an independent subset. That dependence cannot be a signed sum of equal absolute coefficients on at most eight positions, since then $y$ would be sampled up to sign or witnessed. Average first over $y$ uniform independent of the sample. The probability of such an exceptional minimal dependence is $O((1/4+o(1))^n)$ by §3 since $r+1\le n-1$. Multiplication by $2^n$ bounds the expected number of exceptional vertices. Summing witness probabilities proves the first formula of Theorem 1.

## 5. Probability of at least one extra pair

It remains to compute the union probability of triple and quintuple witnesses. Seven-term witnesses and all preceding exceptional terms are smaller than the stated error. All intersection bounds in this paragraph refer to one coordinate, and are raised to power $n$ by independence.

Two distinct triple choices have joint probability $9/16$ if their supports meet in at most one position, by conditional independence given the common sign when present. On the same support the probability is $1/2$, since two distinct antipodal patterns are forbidden. For supports meeting in two positions, call the choices coherent if their sign patterns on the intersection agree up to reversal. In the coherent case the two common signed entries cancel half of the time, forcing both successes, and otherwise each remaining sign must be prescribed. This gives $5/8$. In the incoherent case exactly one common sum vanishes and the probability is $1/2$. There are $48\binom r4$ unordered coherent pairs with two common positions. Choose the common pair in six ways on a four-set, then the first pattern in four ways and the second in two.

Three distinct triple choices have joint probability at most $9/16$. It suffices to treat the case where every pair has two common positions and is coherent. If they share a common pair, the probability is $1/2+1/16$. Otherwise they are three triples on four positions sharing a single common position. Orienting all patterns alike at that position gives globally consistent signs by pairwise coherence. Among the sixteen patterns there are two monochromatic patterns and six with a single outlier making one of the three triples monochromatic. All eight fail, proving the bound.

A quintuple and a triple have joint probability at most $9/16$, since the quintuple has at least two unshared entries and fixing all except those two allows at most three of four sign choices. The same argument applies to two quintuples with at least two unshared positions each. With four shared positions, condition on those positions. For each quintuple its conditional probability is $1,1/2,0$ according as the absolute signed common sum is $0,2,4$. The joint probability is at most $1/2$ by Cauchy–Schwarz. On identical supports orient distinct patterns so they differ in one or two positions. Both sums have absolute value one only if the sums over agreeing and disagreeing positions have absolute values zero and one in some order. The even part must vanish, with probability at most $1/2$.

Consequently among pair intersections only the coherent triple pairs contribute above $9/16$, and all threefold intersections cost at most $(9/16)^n$. The Bonferroni inequalities through order three prove the second formula.
