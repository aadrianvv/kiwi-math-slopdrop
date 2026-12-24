# Strictness at every level of the exact additive-complement hierarchy

*Research draft. The argument is independent of any prescribed-profile theorem. All sets here are subsets of the nonnegative integers.*

For an infinite set $`A`$ write $`A(x)=|A\cap[0,x]|`$. For $`h\ge2`$, let $`\mathcal A_h`$ consist of the infinite sets $`B`$ for which there are $`h-1`$ further infinite sets $`A_1,\ldots,A_{h-1}`$ satisfying

```math
 B+A_1+\cdots+A_{h-1}=\mathbb N_0,\qquad
 B(x)\prod_j A_j(x)\sim x.                                             \tag{1}
```

Exactness means the counting product, not unique representations.

## Theorem

For every $`h\ge2`$,

```math
             \mathcal A_h\supsetneq\mathcal A_{h+1}.
```

The inclusion was proved by Kiss and Sándor. It also follows by merging two of the factors other than $`B`$, since the merged product is at least $`\lfloor x\rfloor+1`$ and no greater than the original product. We construct a witness to strictness.

Set $`r=h-1`$. Our $`r`$ partners for $`B`$ will each have approximately $`n/r`$ points on a long range of scales. If there were $`r+1`$ partners, the smallest of their counts at the beginning of the range would be at most about $`(n/r)^{r/(r+1)}`$. We reserve a separate interval inside that range for every possible such small set. On its interval the specified set barely enlarges $`B`$, whereas all $`r`$ intended partners together still cover. Exactness prevents the competing partners from significantly increasing their counts during the test range.

## 1. Phase interpolation with one prescribed collapsed set

Fix sufficiently large $`n`$ (depending on $`r`$), set $`\delta=n^{-(r+3)}`$, $`H=n^{2r+10}`$ and $`L=(n+1)!\, H^{n+1}`$. Let $`u_1,\ldots,u_l`$ be positive integers with $`l\le n`$ having no nonzero integer relation with all coefficients bounded in absolute value by $`L`$. Let $`C\subseteq\mathbb N_0`$ have size $`s\le n`$.

After discarding at most $`s`$ of the $`u_i`$, for **any** prescribed targets $`y_i\in\mathbb T=\mathbb R/\mathbb Z`$ on the remaining indices there exists $`\theta\in\mathbb T`$ with

```math
 \|u_i\theta-y_i\|_{\mathbb T}<\delta,\qquad
 \|c\theta\|_{\mathbb T}<\delta\quad(c\in C).                             \tag{2}
```

Here $`\|\cdot\|_{\mathbb T}`$ denotes distance to the nearest integer.

To prove this, list $`C`$ as the vector $`\mathbf c`$ and let $`V`$ be the rational span of all vectors $`(v,w)\in\mathbb Z^l\times\mathbb Z^s`$ with sup norm at most $`H`$ satisfying

```math
             v\cdot u+w\cdot\mathbf c=0 .
```

Take a basis of $`V`$ from these vectors. Its $`w`$-parts are independent. Otherwise, a minimal dependent subfamily of $`t\le s+1`$ such parts has an integer dependence with coefficients of size at most $`(t-1)!H^{t-1}`$, by signed maximal minors of a rank-$`(t-1)`$ selection of columns (coefficient 1 when $`t=1`$). Applying that combination to the original basis vectors gives a nonzero relation among the $`u_i`$ alone with coefficients at most $`t!H^t\le L`$, impossible. Thus $`\dim V\le s`$.

Choose at most $`s`$ pivot coordinates on which the projection of $`V`$ onto the $`v`$-space is injectively read, i.e. restriction to these coordinates is injective on $`\{v:(v,w)\in V\}`$. Discard the corresponding $`u_i`$. Any relation of height at most $`H`$ on the surviving $`u_i`$ and the elements of $`C`$ now has zero $`u`$-coefficients, by extending those coefficients by zeros at the discarded positions.

For the interpolation itself use $`P(t)=\cos^{2H}(\pi t)`$, whose Fourier coefficients are nonnegative, supported in $`[-H,H]`$, with constant coefficient $`\binom{2H}{H}/4^H\ge1/(2H+1)`$. In the integral over $`\theta\in\mathbb T`$ of

```math
   \prod_{i\ \mathrm{retained}} P(u_i\theta-y_i)
   \prod_{c\in C} P(c\theta)
```

only relations of height at most $`H`$ survive. They have no nonzero $`u`$-coefficients, hence all surviving terms are nonnegative, regardless of the targets. The integral is therefore at least $`(2H+1)^{-2n}`$. If (2) failed everywhere, the product would be bounded everywhere by $`\exp(-4H\delta^2)`$, since $`\cos^2(\pi t)\le1-4\|t\|_{\mathbb T}^2`$. This contradicts the lower bound for all sufficiently large $`n`$, as $`H\delta^2=n^4`$. Neither a bound on $`\max C`$ nor independence within $`C`$ is needed.

## 2. The test schedule and intended partners

Build a sequence $`a_1<a_2<\cdots`$ of positive integers, starting at $`a_1=2`$, with

```math
              a_{i+1}/a_i\ge \exp(i^3).                                 \tag{3}
```

After fixing $`a_n`$ but before choosing $`a_{n+1}`$, put $`U_n=2a_n`$ and

```math
 S_n=\left\lceil 2(n/r)^{r/(r+1)}\right\rceil .
```

For each $`C\subseteq[0,U_n]\cap\mathbb N_0`$ containing 0 with $`|C|\le S_n`$, assign a distinct dyadic integer $`X`$ with $`X\ge n^6 U_n`$. Choose $`a_{n+1}`$ large enough for (3) and for $`4X<a_{n+1}`$ for all those assignments. This is possible because the list at each stage is finite. There is no overlap between stages. We may start the schedule at any sufficiently large $`n`$.

Distribute the $`a_i`$ cyclically among $`r`$ sets $`A_1,\ldots,A_r`$ and put 0 in every one. Write $`N(x)=|\{i:a_i\le x\}|`$. Then $`A_j(x)=N(x)/r+O(1)`$ and $`N(x)=O(\log x)`$.

## 3. Covering each dyadic interval

For each sufficiently large dyadic $`X`$, let $`n=N(2X)`$. If $`X`$ was assigned in the schedule, this $`n`$ is its stage index, and we use the assigned test $`C`$. Otherwise set $`C=\{0\}`$. Put $`T=\lfloor X/n^4\rfloor`$ and $`W=\max C`$. We have $`W\le X/n^6`$.

Use temporarily only those positive points $`a_i`$ with
$`i>\lfloor\sqrt n\rfloor`$ and $`a_i\le T/r`$. The upper cutoff discards only $`O_r(\log n)`$ of the first $`n`$ terms, since consecutive ratios are at least 2. Each remaining ratio is at least $`\exp(n^{3/2})`$, which exceeds $`nL`$ for large $`n`$. Consequently no relation of the forbidden height $`L`$ is possible: the largest term with nonzero coefficient dominates the sum of all earlier terms weighted by coefficients bounded by $`L`$.

Apply Section 1, discarding at most $`S_n=o(n)`$ more points. The retained count in each color is $`m_j=n/r+o(n)`$, uniformly over test sets. Set

```math
 K=\prod_{j=1}^r m_j\sim(n/r)^r .
```

Number the retained points in color $`j`$ by $`d=0,\ldots,m_j-1`$, assigning them the phase targets

```math
            y_{j,d}=\frac{d\prod_{i<j}m_i}{K}.
```

The sums of one target of each color run through the full grid $`\{0,1/K,\ldots,(K-1)/K\}`$. By (2) the actual $`\theta`$-phases of the corresponding sums differ from these targets by at most $`r\delta`$. Every such sum is at most $`T`$.

Partition the integers in $`[X,2X)`$ into $`n`$ consecutive blocks $`J`$ of lengths differing by at most 1. In each choose a translation $`z\in\mathbb T`$ and let

```math
 D_J=\{b\in[\min J-T,\max J]\cap\mathbb Z:
          \|b\theta-z\|_{\mathbb T}\le1/(2K)+r\delta\}.
```

Every $`y\in J`$ is covered by $`D_J+A_1+\cdots+A_r`$ for every $`z`$: approximate $`y\theta-z`$ by the nearest grid point and subtract the corresponding sum. Furthermore,

```math
 D_J+C\subseteq
 \{t\in[\min J-T,\max J+W]\cap\mathbb Z:
           \|t\theta-z\|_{\mathbb T}\le1/(2K)+(r+1)\delta\}.
```

Averaging the size of the right-hand side over $`z`$, choose a translation separately for each $`J`$ with

```math
 |D_J|\le |D_J+C|
     \le (|J|+T+W)(K^{-1}+2(r+1)\delta)
     \le (1+o(1))\frac{|J|}{(n/r)^r}.                                   \tag{4}
```

Here $`0\in C`$, $`\delta K=o(1)`$ and the padding is $`o(|J|)`$. All error estimates hold uniformly in the assignment. Let $`B_X`$ be the union of the $`D_J`$ for the dyad, and let $`B`$ be their union over all sufficiently large dyads together with a finite initial interval. Thus the first part of (1) holds and

```math
       |B_X+C|\le (1+o(1))X/(n/r)^r.                                   \tag{5}
```

## 4. The counting product at every cutoff

Let $`k=N(x)`$. Dyads $`X<x/k^{r+2}`$ contribute only integers below $`2x/k^{r+2}`$, and $`X\ge2x`$ cannot contribute for large $`x`$. For $`x/k^{r+2}\le X<2x`$, doubling of the $`a_i`$ implies $`n=k+O_r(\log k)`$ uniformly. Only blocks with $`\min J\le x+T`$ contribute, so the combined lengths of these disjoint blocks are at most $`x+O(x/k+1)`$: in this range the longest block is $`O(x/k+1)`$ and the largest padding is $`O(x/k^4)`$. By (4),

```math
        B(x)\le(1+o(1))\,x/(k/r)^r .
```

The reverse asymptotic follows from coverage and $`A_j(x)\sim k/r`$. This proves (1). In particular $`B`$ is infinite and belongs to $`\mathcal A_{r+1}`$.

## 5. Excluding one more infinite partner

Suppose instead that $`B,E_1,\ldots,E_{r+1}`$ satisfy the corresponding exact conditions. All $`E_j`$ contain 0 since 0 is represented. Put $`P(t)=\prod_{j=1}^{r+1}E_j(t)`$. From the asymptotic for $`B`$ and exactness,

```math
        P(t)\sim(N(t)/r)^r.
```

At $`t=U_n`$ choose $`j`$ minimizing $`E_j(U_n)`$, and let $`C=E_j\cap[0,U_n]`$. Then $`|C|\le P(U_n)^{1/(r+1)}\le S_n`$ eventually and $`|C|\to\infty`$, since there are finitely many infinite partners. Take its assigned dyad $`X`$. Throughout $`[U_n,2X]`$ the index count $`N(t)`$ equals $`n`$. Hence with $`K_0=(n/r)^r`$,

```math
        P(U_n)\sim K_0,\qquad P(2X)-P(U_n)=o(K_0).
```

Representations up to $`2X`$ using a partner element larger than $`U_n`$ account for at most
$`B(2X)(P(2X)-P(U_n))=o(X)`$ integers, by counting all ordered partner tuples with such an element.

Now consider integers $`y\in[5X/4,7X/4]`$ represented with all partner elements at most $`U_n`$. Their $`B`$-summand must be in
$`[5X/4-(r+1)U_n,7X/4]`$. Since $`U_n\le X/n^6`$, this interval meets only the tested piece $`B_X`$ of $`B`$: earlier dyads end below $`X`$, and later ones begin at least at $`2X(1-o(1))`$ even after padding. By (5) these representations account for at most

```math
       |B_X+C|\,\frac{P(U_n)}{|C|}
           \le (1+o(1))\,\frac{X}{|C|}=o(X)
```

integers. The two types cannot cover an interval of length $`X/2`$, a contradiction. Thus $`B\notin\mathcal A_{r+2}`$. The proof includes $`r=1`$, separating orders two and three.

## Source and scope

S. Z. Kiss and C. Sándor, [*On a problem of Chen and Fang related to infinite additive complements*](https://doi.org/10.4064/aa201217-2-3), Acta Arith. 200 (2021), 213–220. See the [author manuscript, p. 3](https://real.mtak.hu/129809/1/k%C3%A9zirat1.pdf#page=3), Theorem 1.6 and Problem 1.8, or [arXiv, p. 4](https://arxiv.org/pdf/2012.09675#page=4), Problem 2. The nested inclusions and existence of some exact tuples in all arities are prior. The source uses the infinite-factor convention from its definition of additive complements; allowing a singleton zero factor would make the hierarchy collapse. The claim here is that **each inclusion is strict**. It does not concern ordinary minimal complements, where the order and the notion of minimality are different.
