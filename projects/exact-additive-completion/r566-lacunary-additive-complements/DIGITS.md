# Exact completion when successive ratios escape to infinity in density

A direct greedy-digit cover gives a stronger qualitative criterion than the logarithmic ratio threshold in the [torus argument](PROOF.md). It uses neither a geometric progression nor divisibility. The two arguments give complementary quantitative rates.

Let $`A=\{a_1<a_2<\dots\}\subseteq\mathbb N`$ consist of positive integers. Write $`r_i=a_{i+1}/a_i`$, $`A(x)=|A\cap[1,x]|`$.

**Theorem.** If for every fixed $`K>1`$,
```math
           |\{i\le n:r_i<K\}|=o(n),                                      \tag{1}
```
then a single set $`B\subseteq\mathbb N`$ exists such that every sufficiently large integer belongs to $`A+B`$ and $`A(x)B(x)\sim x`$.

In particular **arbitrarily slow divergence** $`r_i\to\infty`$ suffices. There is no restriction on the small ratios at a zero-density set of indices. This does not settle the case of arbitrary sequences with ratios bounded away from one.

## 1. A finite interval lemma

Suppose $`0<t_1<\dots<t_m=T`$ are integers and $`t_{i+1}/t_i\ge R`$ for all $`i<m`$, with $`R\ge1024`$. For every interval $`J`$ of $`N`$ consecutive integers, there is a set
```math
    D\subseteq[\min J-T,\max J],\qquad J\subseteq\{t_1,\dots,t_m\}+D
```
with
```math
             |D|\le\frac{(1+32/\sqrt R)N+8T}{m}.                         \tag{2}
```

By translation take $`J=[0,N-1]\cap\mathbb Z`$. We prove (2) by induction on $`m`$. Put $`\ell=\lfloor m/\sqrt R\rfloor`$, $`n=m-\ell`$, reserving the smallest $`\ell`$ shifts. For every $`x\in J`$ determine digits $`d_m(x),\ldots,d_{\ell+1}(x)`$ by greedy division: start with remainder $`x`$ and successively take the quotient by $`t_i`$ and replace the remainder by the residue in $`[0,t_i)`$.

The sets on which the digits from $`m`$ down through $`i`$ are fixed form a partition into intervals. Inside each interval of the previous partition, the remainder before dividing by $`t_i`$ runs consecutively from zero, so an interval of length $`L`$ splits into $`\lceil L/t_i\rceil`$ intervals. Thus the number of intervals after digit $`i`$ is at most
```math
             1+\sum_{j=i}^m N/t_j .
```
At most $`t_i`$ values in each previous interval have $`d_i=0`$. Hence
```math
       |\{x\in J:d_i(x)=0\}|
          \le t_i+\sum_{j>i} Nt_i/t_j \le t_i+N/(R-1).                  \tag{3}
```

Use the residue
```math
       S(x)=\sum_{i=\ell+1}^m(i-\ell-1)d_i(x)\pmod n .
```
Choose $`z`$ uniformly modulo $`n`$ and include all $`y\in J`$ with $`S(y)=z`$ in $`D`$. This costs $`N/n`$ in expectation. At $`x`$ there is a unique $`i\in[\ell+1,m]`$ with $`i-\ell-1\equiv S(x)-z\pmod n`$. If $`d_i(x)>0`$, subtracting $`t_i`$ decreases exactly that digit by one and leaves the others unchanged: every earlier division in the descending procedure retains its quotient, and the remainder immediately after division by $`t_i`$ is unchanged. Thus $`x-t_i\in J`$ and $`S(x-t_i)=z`$, proving coverage. This also works for the zero-weight digit.

Call $`x`$ bad if the designated digit is zero. By (3) and summation of the ratios, the expected number $`V`$ of bad integers satisfies
```math
           \mathbb E V\le \frac{N}{R-1}+\frac{2T}{n}.                     \tag{4}
```
Importantly the bad set is a union of **whole intervals** of the final partition, since the designated digit and its value depend only on these upper digits.

If $`\ell=0`$, cover each bad $`x`$ individually by adding $`x-t_1`$. Then $`n=m<\sqrt R`$ and (4) gives (2) in expectation, including the base case $`m=1`$.

If $`\ell\ge1`$, denote the number of bad intervals by $`Q`$. Deterministically
```math
            t_\ell Q\le t_\ell+\sum_{j>\ell} Nt_\ell/t_j
                          \le T/R+N/(R-1).                             \tag{5}
```
On each bad interval use the induction hypothesis with the first $`\ell`$ shifts. Its resulting centers lie within $`[\min J-T,\max J]`$. Since $`1+32/\sqrt R\le2`$, the additional cost is at most $`(2V+8t_\ell Q)/\ell`$. By (4) and (5) the total expected cost is at most
```math
 \frac{N}{n}+\frac{10N}{\ell(R-1)}
       +\frac{4T}{n\ell}+\frac{8T}{R\ell}.
```
Now $`m/n\le1+2/\sqrt R`$ and $`m/\ell\le2\sqrt R`$. Multiplying the display by $`m`$ bounds the coefficient of $`N`$ by $`1+32/\sqrt R`$ and the coefficient of $`T`$ by $`4(1+2/\sqrt R)+16/\sqrt R\le8`$. Some $`z`$ works, completing the induction.

## 2. Passage to a single complement

Assume (1). By diagonalization choose $`R_n\to\infty`$ with
```math
        E_n=|\{i\le n:r_i<R_n\}|=o(n).
```
For example, increase a positive integer threshold $`j`$ only after a scale beyond which its exceptional fraction is at most $`1/j`$ for all subsequent $`n`$. Since all but $`o(n)`$ of the first $`n`$ ratios are at least two, $`a_n\ge2^{n-1-o(n)}`$ and $`A(x)=O(\log(2x))`$. Also, for $`0<Y<Z`$, the number of terms of index at most $`s`$ in $`(Y,Z]`$ is at most
```math
          1+\log_2(Z/Y)+|\{i\le s:r_i<2\}|.                              \tag{6}
```
Indeed the product of their internal ratios is at most $`Z/Y`$.

For each sufficiently large dyadic $`X`$, put $`n=A(2X)`$ and $`P_X=\lfloor X/n^4\rfloor`$. From $`a_i\le P_X`$ retain those with $`r_i\ge R_n`$. By (6) the number retained is $`m_X=n-O(E_n+\log(2n))\sim n`$. Consecutive retained terms have ratio at least $`R_n`$. Partition $`[X,2X)\cap\mathbb Z`$ into $`n`$ consecutive blocks with lengths differing by at most one. Apply (2) with these retained terms to each block $`J`$, and let $`B`$ be the union of the resulting sets of centers over all blocks and all such $`X`$. They are positive and give the required coverage.

For any large $`x`$ write $`k=A(x)`$. All blocks with $`X<x/k^3`$ together contribute at most $`2x/k^3`$ distinct positive integers. Those with $`X\ge2x`$ contribute nothing up to $`x`$ because $`X-P_X>x`$. Uniformly for $`x/k^3\le X<2x`$, (6) gives $`n\sim k`$ and $`m_X\sim k`$: apply (6) first with $`s=A(4x)`$ to $`(x,4x]`$ to obtain $`s-k\le3+o(s)`$, then to $`(x/k^3,4x]`$. By (2) the contribution of each block in this range is bounded by
```math
                  \frac{(1+o(1))|J|+O(P_X)}{k}
```
uniformly. Only blocks beginning at or before $`x+P_X`$ can contribute. Their combined lengths are at most $`x+O(x/k+1)`$ since the blocks are disjoint and their lengths are $`O(x/k+1)`$. The total padding satisfies $`\sum_X nP_X\ll x/k^3`$ by the dyadic geometric series. Consequently $`B(x)\le(1+o(1))x/k`$. Coverage implies $`kB(x)\ge\lfloor x\rfloor-O(1)`$, as desired.

## 3. A refinement for superlinear powers

Suppose $`r_i\ge c i^\gamma`$ eventually with $`\gamma>1`$ and $`c>0`$. The same proof, using variable gaps in (3), gives
```math
         -O(1)\le A(x)B(x)-x\ll_{A,c,\gamma} x\, A(x)^{-\gamma/(1+\gamma)}.
                                                                            \tag{7}
```

Here are details. In each dyadic interval retain the consecutive terms $`a_{i_0},\ldots,a_{A(P_X)}`$ where $`i_0`$ is a fixed sufficiently large initial index giving ratios at least 1024. Relabel these $`t_1,\ldots,t_m`$, with $`m=n-O(\log(2n))`$, $`T=t_m\le P_X`$. The ratios are at least $`c j^\gamma`$ at relabeled index $`j`$. Take $`\ell=\lceil m^{1/(1+\gamma)}\rceil`$ and reserve the first $`\ell`$ terms, **omitting** just $`t_{\ell+1}`$, so the primary digits are $`j=\ell+2,\ldots,m`$, say $`v=m-\ell-1`$ digits. Use their consecutive weights $`0,\ldots,v-1`$ modulo $`v`$.

The bound before the last inequality of (3) uses $`\sum_{u>j} t_j/t_u\ll j^{-\gamma}`$, by the first ratio and subsequent geometric growth. Hence the expected bad count is
```math
          O\big((T+N\ell^{1-\gamma})/v\big).
```
In (5) the omitted shift gives two full gaps, so $`t_\ell Q\ll T+N\ell^{-2\gamma}`$. Use (2) for the reserved shifts on each bad interval. The resulting expected cost is at most
```math
 \frac Nv+ O\left(\frac{T+N\ell^{1-\gamma}}{\ell v}
                    +\frac{T+N\ell^{-2\gamma}}{\ell}\right)
 \le \frac Nm\big(1+O(m^{-\gamma/(1+\gamma)})\big)+O(T).
```
Indeed $`\ell/m`$, $`\ell^{-\gamma}`$ and $`m\ell^{-1-2\gamma}`$ are of the same order. The weaker total padding error $`O(\sum_X nP_X)=O(x/k^3)`$ remains negligible. In (6) there are now only boundedly many exceptions at threshold 2, so $`m=k+O(\log(2k))`$ throughout the relevant range, which also suffices for (7).

## Prior work and scope

[Ruzsa 2001](https://doi.org/10.1007/s004930100025) gave the general sufficient criterion $`r_i/i\to\infty`$, as recorded in [Kiss–Sándor, manuscript p. 3](https://real.mtak.hu/129809/1/k%C3%A9zirat1.pdf#page=3) and [Chen–Fang, 2026, journal abstract](https://impan.pl/en/publishing-house/journals-and-series/acta-arithmetica/online/116615/on-exact-additive-complements). In their [Corollary 1.3, pp. 3–4](https://impan.pl/shop/en/publication/transaction/download/product/116615#page=4), the explicit threshold involves $`h\inf_{i\ge h}r_i>k^2`$; the corresponding exponent for $`r_i\ge c i^\gamma`$, $`\gamma>1`$, is $`(\gamma-1)/(\gamma+1)`$ rather than $`\gamma/(\gamma+1)`$. Powers of a fixed integer are prior special cases and are not implied by (1). No classification or sharp error is asserted, and the 2001 full text was unavailable in this literature screen.

This greedy argument and a torus argument giving useful rates at smaller exponents concern one underlying completion problem; they should not be counted as independent discoveries.
