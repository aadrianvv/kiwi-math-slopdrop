# A cube-root upper bound on the number of sums a matching can erase

**Theorem.** Let $`p`$ be prime and $`A,B\subseteq\mathbf F_p`$ with $`|A|+|B|=p+\delta>p`$. Delete a matching from $`A\times B`$ and let $`k`$ be the number of missing sums. For $`k\ge 8`$,

```math
p\ \ge\ \frac{k\bigl(k(k-1)+2\bigr)}4+(k-1)\delta .
```

In particular $`k\le (4p)^{1/3}+O(1)`$. This gives a power saving over the square-root Sidon bound and answers the upper-bound alternative in [Ouyang, §5](https://arxiv.org/html/2503.09121v3#S5). The logarithmic construction in 02-Ouyang-logarithmic-missing-sums.md answers the other alternative. The order of the true maximum between these bounds is still open. Focused statement and citation searches found no earlier cube-root bound for this problem; this is not an absolute priority claim.

## 1. Missing sums yield many approximate periods with small total boundary

Let $`S`$ be the missing set and exchange $`A,B`$ if necessary so that $`n=|B|\le |A|`$. Put $`C=-B`$, $`U=\mathbf F_p\setminus A`$, and $`e_s=|(C+s)\cap A|`$ for $`s\in S`$. All original representations of a missing sum lie in the deleted matching, hence

```math
e_s\ge\delta,\qquad \sum_{s\in S}e_s\le n.
```

We have $`|U|=n-\delta`$ and

```math
|(C+s)\mathbin\triangle U|=2e_s-\delta.
```

Writing $`\beta(d)=n-|C\cap(C+d)|=\tfrac12|C\mathbin\triangle(C+d)|`$, the symmetric-difference triangle inequality consequently gives $`\beta(s-t)\le e_s+e_t-\delta`$.

By the rectangle argument of [Lev, proof of Theorem 3](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v7i1r4/pdf), $`S`$ is Sidon in its ordered differences. For completeness, on two copies of $`\mathbf F_p`$ join $`x,y`$ when $`x+y\in S`$. The induced graph on $`A,B`$ has max degree one. If the full graph had a rectangle, translating the left vertices by $`u`$ and the right vertices by $`-u`$ gives $`p`$ rectangles, each containing at most two vertices in the induced graph, because any three vertices of a rectangle give degree at least two. Counting these vertices over all translations gives $`2(|A|+|B|)\le 2p`$, impossible. A repeated nonzero ordered difference $`s_1-s_2=s_3-s_4`$ with $`(s_1,s_2)\ne(s_3,s_4)`$ creates a rectangle with left vertices $`s_1,s_2`$ and right vertices $`0,s_3-s_1`$. Thus $`|D|=m=k(k-1)+1`$ for $`D=S-S`$, and summing the boundary estimate yields

```math
\sum_{d\in D}\beta(d)
\le 2(k-1)n-k(k-1)\delta. \qquad (1)
```

## 2. A lower bound on the aggregate boundary

Set $`r(d)=|C\cap(C+d)|`$. For any integer $`0\le u\le\min(n,p-n)`$, use [Pollard's truncated representation inequality](https://doi.org/10.1112/jlms/s2-8.3.460) at threshold $`n-u`$ for the two sets $`C,-C`$:

```math
\sum_d \min(r(d),n-u)\ge(n-u)\min(p,n+u)=n^2-u^2.
```

The case of threshold zero is trivial. Subtract from $`\sum_d r(d)=n^2`$ to obtain $`\sum_d(r(d)-(n-u))_+\le u^2`$. Hence for **any** $`D`$ of size $`m`$,

```math
\sum_{d\in D}\beta(d) \ge um-u^2. \qquad (2)
```

Choose $`u=\min(\lfloor m/2\rfloor,n,p-n)`$. To check feasibility of the unrestricted optimum, $`k\delta\le n`$ and $`2n\le p+\delta`$ imply $`n\le p/(2-1/k)\le 2p/3`$ for $`k\ge2`$. Thus $`\min(n,p-n)\ge n/2`$. If the cap strictly reduces $`\lfloor m/2\rfloor`$, (2) is at least $`nm/4`$. By (1) this would give $`m\le8(k-1)`$, impossible when $`k\ge8`$. So (2) is at least $`\lfloor m^2/4\rfloor=k(k-1)(k(k-1)+2)/4`$. In (1), use $`2n\le p+\delta`$, then divide by $`k-1`$. This gives the displayed theorem.

## Separate shorter power-saving proof without Pollard

For a baseline proof using only Cauchy–Davenport, retain the at least $`k/2`$ sums with $`e_s\le4n/(2k)=2n/k`$, and let $`D_0`$ be their difference set. By Sidon, $`|D_0|-1\ge k(k-2)/4`$, and every member has boundary at most $`4n/k`$. The boundary is subadditive under addition, by the symmetric-difference triangle inequality. If $`k\ge8`$, Cauchy–Davenport puts every residue into $`\ell D_0`$, where $`\ell=\lceil(p-1)/(|D_0|-1)\rceil\le16p/(3k^2)+1`$. But the average boundary over all residues is $`n(1-n/p)\ge n/3`$. Consequently $`1/3\le(4/k)(16p/(3k^2)+1)`$, already giving $`k=O(p^{1/3})`$. This independently obtains the exponent, while the aggregate proof improves the leading constant and exposes the penalty from the excess $`\delta`$.
