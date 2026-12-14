# Large gaps between sums of two squares by matching prime triples

> **Verification campaign (2026-12):** VERIFIED — [report](../../review/reports/r078.md)

**Statement.** Let $`s_1<s_2<\cdots`$ be the positive integers expressible as $`a^2+b^2`$ for $`a,b\in\mathbb Z`$, allowing zero coordinates and counting each value once. Write $`g(X)=\max_{s_{i+1}\le X}(s_{i+1}-s_i)`$. We prove

```math
 \liminf_{X\to\infty}\frac{g(X)}{\log X}\ \ge\ \frac{585}{578}.
```

This is a lower-bound improvement for [Erdős #222](https://www.erdosproblems.com/222), not a determination of the order of the largest gap.

**Subsequent comparison.** The proof of the displayed bound appears in the [12 December 2026 import](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/a0afc4cb6ebf26d65f65ded304534db93a78ae9a/partials/r078-gaps-between-sums-of-two-squares/PROOF.md). On 13 December, [Wenxuan Chen, Theorem 1 and Corollary 2](https://hexagonmath.org/pdf/2612.01536#page=1), posted a proof of the stronger bound $`G(X)\gg\log X\,\log_3X/\sqrt{\log_4X}`$ even for gaps wholly inside $`(X/2,X)`$, with iterated natural logarithms. This would imply $`g(X)/\log X\to\infty`$. The present result is **not the strongest proposed bound**. The later argument is not used or verified here; [its Lean files](https://github.com/mengxing2514/exact-gaps-lean/blob/02a88cd3b0cd4c484ef0343fc79373d97f230c29/README.md) check selected steps, with the superlogarithmic conclusion conditional on `FixedCover`.

## Prior work and what is new

[Erdős (1951), p. 103, (1)–(2)](https://www.renyi.hu/~p_erdos/1951-13.pdf#page=1) records Turán’s lower bound and improves it. Richards obtained the logarithmic scale. [Dietmann, Elsholtz, Kalmynin, Konyagin and Maynard, Theorem 1](https://ora.ox.ac.uk/objects/uuid%3Ae0cf2ee6-0549-45d0-a3e1-90b63b5a54b2/files/ssj139304h#page=2) give $`390/449`$ by combining a modular refinement with a choice of shift avoiding unwanted prime squares. We use both ingredients. Their Remark 2 discusses the difficulty of further gains from large primes in the original sieve.

Here we change the residue classes for a whole range of primes. Instead of using a medium prime to exclude positions with $`4j-1`$ divisible by that prime, we use it as the **difference** of two remaining positions, covering both. A continuous coupling respects all three marginal capacities. Linear equations in primes and hypergraph matching then realize this saving with distinct differences.

## The sieve

Fix a large power of two $`M`$ and let $`Y`$ tend to infinity through integers. We choose a shift $`u`$ divisible by $`M`$. A residue of $`j`$ modulo $`M`$ passes the test if it is not forced to have odd part $`3\bmod 4`$. For each valuation $`v`$ from $`0`$ to $`\log_2 M-2`$ the test rejects the class $`3\cdot2^v\bmod 2^{v+2}`$. The passing fraction is $`1/2+O(1/M)`$. Rejected positions give $`u+j`$ that are not sums of two squares.

Put $`T=Y/\sqrt{\log Y}`$. For each prime $`p\equiv3\bmod4`$ up to $`4Y/13`$ prescribe $`4u\equiv-1\bmod p`$ and for $`p\le T`$ strengthen this to modulus $`p^{1+\lfloor\log_p(4Y)\rfloor}`$. We will ensure by a final choice of the shift that any assigned obstruction prime larger than $`T`$ divides the corresponding $`u+j`$ just once.

For $`1\le j\le Y`$, the number $`4j-1`$ has a prime $`p\equiv3\bmod4`$ of odd multiplicity. If any such prime is at most $`4Y/13`$, it obstructs representation by our prescriptions. Otherwise

```math
 4j-1\in\{p,5p,9p\},\qquad p>4Y/13,
```

since the cofactor is $`1\bmod4`$ and less than 13. Let $`U`$ be all positions in these three families passing the test. Write $`L=Y/\log Y`$. By the prime number theorem in fixed progressions,

```math
 |U|=\left(1+\frac15+\frac19-\frac3{13}+O(1/M)+o(1)\right)L.
```

Indeed, for each $`d\in\{1,5,9\}`$ the family $`4j-1=dp`$ has $`4Y/13<p<4Y/d`$, and in each case the positions are equidistributed modulo $`M`$ because the coefficient of $`p`$ is odd before division by four.

**Pairing claim.** In the first family in $`U`$ there are at least $`(16/65-o(1))L`$ disjoint pairs $`(j,k)`$ with distinct differences $`k-j=\ell`$ prime, $`\ell\equiv3\bmod4`$, $`4Y/13<\ell<4Y/5`$.

Assign each such $`\ell`$ to both positions by $`u\equiv-j\bmod\ell`$. Assign each still uncovered member of $`U`$ a different prime $`3\bmod4`$ from $`(4Y,10Y)`$, prescribing divisibility in the same way. These primes suffice by the prime number theorem. The labels $`4j-1`$ of the first family are only used to recognize the positions. They impose no congruences, even if they also occur among the differences.

Let $`P`$ be the product of the coprime moduli used. Since higher powers cost $`O(\pi(T)\log Y)=o(Y)`$ on the logarithmic scale,

```math
 \log P\le\left(\frac2{13}+1+\frac15+\frac19-\frac3{13}-\frac{16}{65}+O(1/M)+o(1)\right)Y
 =\left(\frac{578}{585}+O(1/M)+o(1)\right)Y.
```

Take the least positive solution $`u_0\le P`$. Among $`u=u_0+aP`$ for $`1\le a\le Y^2`$, each assigned obstruction at a prime $`p>T`$ forbids at most $`Y^2/p+1`$ choices if we require $`p^2\nmid u+j`$. Use one obstruction per position needing it. The sum of $`1/p`$ over these positions is bounded by

```math
 \sum_{T<p\le4Y/13}\frac{Y/p+1}{p}+\frac{13|U|}{4Y}=o(1)
```

by the prime number theorem, since $`Y\sum_{p>T}p^{-2}\ll Y/(T\log T)=o(1)`$ and $`\sum_{T<p\le4Y/13}1/p\ll (1+\log(Y/T))/\log T=o(1)`$ by dyadic subdivision. Thus some $`u`$ works and $`u+1,\ldots,u+Y`$ are all omitted. The next perfect square bounds the right end of the gap by $`O(Y^2 P)`$, and choosing $`M`$ large then $`Y=\lfloor(578/585+\eta)^{-1}\log X\rfloor`$ for arbitrary $`\eta>0`$ proves the result.

## Continuous coupling for the pairing claim

Use three vertex parts consisting respectively of left positions $`j`$, right positions $`k`$ from the first family, and primes $`\ell\equiv3\bmod4`$ as in the claim. Use coordinates

```math
 x=j/Y-1/13,\qquad y=1-k/Y,\qquad z=12/13-\ell/Y.
```

On every edge $`k=j+\ell`$ we have $`x+y=z`$. Let $`h=8/65`$. Restrict attention to $`h<z<5h`$ and the following two types.

* In type I take $`0<x<2h`$, $`0<y<4h`$, with $`j\equiv1\bmod4`$ and $`k`$ in a fixed set of $`M/8`$ passing residues $`0\bmod4`$.
* In type II take $`0<x<4h`$, $`0<y<2h`$, with $`j\equiv2\bmod8`$ and $`k\equiv1\bmod4`$.

Such a choice of passing residues exists by summing the rejected densities with $`v\ge2`$. The left and right vertex sets are disjoint. The only possible common residue modulo four is one. Those left positions satisfy $`j/Y<1/13+2h`$ while those right positions have $`k/Y>1-2h`$. Discard any vertices failing the original range $`4j-1>4Y/13`$ or $`4k-1>4Y/13`$, a boundary effect of $`O(1)`$ vertices. The two types have disjoint position sets and share the difference vertices.

For either type choose position residues $`a,b\bmod M`$ independently uniformly from the indicated sets. Then $`c=b-a`$ is uniform among the $`M/4`$ residues $`3\bmod4`$. Independently choose $`x,y,z`$ with the uniform marginal distributions on the indicated intervals and $`x+y=z`$. Such a joint law exists and has a density in $`(x,y)`$. To construct it, choose nonparallel vectors $`v,w\in\mathbb R^3`$ of lengths equal to the half-widths of the $`x,y`$ intervals, such that $`|v+w|=2h`$. The three lengths are $`h,2h,2h`$ in some order. Take the two coordinates to be their interval midpoints plus the dot products of $`v,w`$ with a uniform unit vector in $`\mathbb R^3`$. Their sum has midpoint $`3h`$ and the required uniform distribution by the spherical zone formula. Projection to a plane has an absolutely continuous law.

Give each type total mass $`h`$. Write $`g_{ab}(x,y)`$ for the resulting density in each residue pair. The total mass is $`2h`$. In each part and each allowed residue, the projected density equals $`2/M`$ throughout its interval. For instance in type I the left density per residue is $`h/((M/4)2h)`$ and the right density is $`h/((M/8)4h)`$. Each type contributes $`h/((M/4)4h)=1/M`$ in a difference residue. These are precisely the available vertex densities when the counting measure is divided by $`L`$, by the prime number theorem in progressions.

## Realizing the coupling on primes

Fix $`\varepsilon>0`$. Approximate these finitely many densities from below by bounded nonnegative step functions $`f_{ab}`$ supported on finitely many interior rectangles with total mass at least $`2h-\varepsilon`$. This is possible since the projected sphere density is continuous inside its open elliptical support, and its boundary has measure zero. For any one of the three vertex roles, write $`F_d(t)`$ for the projected density in residue $`d`$ and coordinate $`t`$ after approximation. Thus $`0\le F_d(t)\le2/M`$ almost everywhere. These functions are piecewise continuous. Values on rectangle boundaries can be taken zero. With open rectangles the coordinate projections are lower semicontinuous and the sum projection is continuous, so the upper bound holds everywhere.

For $`j\equiv a,k\equiv b\bmod M`$ impose primality of

```math
 4j-1,\quad 4k-1,\quad k-j.
```

Put $`C=\prod_{p>2}(1-1/(p-1)^2)`$ over primes. For a fixed polygonal region $`R`$ inside the coordinate ranges the number of such edges in it is

```math
 \left(\frac{8C}{M^2}\mathrm{area}(R)+o(1)\right)
 \frac{Y^2}{(\log Y)^3}. \qquad\text{(1)}
```

This follows from [Green–Tao, Corollary 1.7 with (1.8)](https://arxiv.org/pdf/math/0606088#page=10), substituting the fixed residue classes first. The three forms are pairwise nonparallel and have rank two. At 2 all three are odd. At every odd prime $`p`$ set $`P=4j-1,Q=4k-1`$. We require $`P,Q`$ nonzero and distinct modulo $`p`$, giving the factor $`(p-2)p/(p-1)^2`$. All prime variables are comparable to $`Y`$, and prime powers are negligible.

We also use (1) for two edges sharing a specified vertex role, counting that shared form once. For compatible fixed residues the corresponding factor is $`32C^2/M^3`$ times the three-dimensional volume, on the scale $`Y^3/(\log Y)^5`$. Indeed the five forms are pairwise nonparallel in the three free variables. For a shared left or right vertex use that position and the two differences, and for a shared difference use $`\ell,j,j'`$ with $`k=j+\ell,k'=j'+\ell`$. The five forms have rank three, so the codimension is two and the same unconditional corollary applies. All the changes of coordinates have Jacobian of absolute value one. At any odd prime, conditional on the common form being nonzero, each of the two remaining free variables independently avoids exactly two residue classes. The local factor is therefore the square of the single-edge factor. This argument applies to bounded piecewise continuous weights by approximation, with $`M`$ fixed throughout.

Keep each edge independently with probability $`\theta M^2 f_{ab}(x,y)/(8C)`$, with $`\theta>0`$ fixed sufficiently small, and put $`D=\theta Y/(\log Y)^2`$. Denote the retained degree by $`d_v`$ and put $`m_v=MF_d(t)/2`$ for a vertex in the given role, residue and coordinate. In each part,

```math
 \mathbf E\sum_v(d_v/D-m_v)^2=o(L).
```

Indeed, by (1), $`\mathbf E\sum_v d_vm_v/D`$ divided by $`L`$ tends to $`\sum_d\int F_d(t)^2 M/2\,dt`$, the same limit as $`\sum_v m_v^2/L`$ by the vertex densities. The shared-vertex calculation gives the identical limit for $`\mathbf E\sum_v d_v(d_v-1)/(D^2 L)`$, since the factor after normalization is $`(32C^2/M^3)(M^2/(8C))^2=M/2`$. Diagonal terms are negligible since $`D\to\infty`$.

Select a realization with these mean square errors $`o(L)`$. By Cauchy–Schwarz its edge count is at least $`(2h-\varepsilon-o(1))LD`$. Since $`m_v\le1`$, deleting edges until all degrees are at most $`\lceil D\rceil`$ costs $`o(LD)`$ in total. The codegree is at most one since any two vertex roles determine the third. Apply [Ehard, Glock and Joos, Theorem 1.2](https://arxiv.org/pdf/1907.09946#page=3) with uniformity three, $`\Delta=\lceil D\rceil`$, $`\delta=1/2`$ and sole weight identically one. Its size bounds hold since the edge count is polynomial in $`\Delta`$ and much larger than $`\Delta^{3/2}`$. There is a matching of size at least $`(2h-\varepsilon-o(1))L`$. Letting $`\varepsilon`$ tend to zero proves the claim.

## Scope and checks

The [finite check](check.py) is **SANITY-ONLY**. Run `python3 check.py` from this directory with assertions enabled (standard library only). It tests the two residue families for powers of two from 8 through 1024, the single and shared-edge local factors at each odd prime through 23, and the rational modulus cost. The expected final line is `Dyadic residues, odd local factors, and modulus cost checked: 578/585`. The proof above is analytic and does not depend on the script.

For comparison, [Ding, Li and Zhang, Theorem 1.3](https://arxiv.org/pdf/2612.11137#page=3) give a positive proportion of uncovered positions at each fixed multiple of $`\sqrt{\log X}`$. This is a different statistic. No input from that paper is used.

## References

* I. Richards, [On the gaps between numbers which are sums of two squares](https://doi.org/10.1016/0001-8708%2882%2990051-2), Adv. Math. 46 (1982), 1–2.
* [Dietmann and Elsholtz](https://arxiv.org/abs/1810.03203) and [Kalmynin and Konyagin](https://arxiv.org/abs/1906.09100) give the two sieve ingredients, combined in [the subsequent paper with Maynard](https://doi.org/10.1093/imrn/rnac130), IMRN 2023, 10313–10349. See also [Żmija, introduction](https://arxiv.org/abs/2509.15365) for the published benchmark.
* [Green and Tao, Linear equations in primes](https://arxiv.org/abs/math/0606088). The systems used above have complexity at most one. For the shared form split the four others into corresponding pairs across the two triples. For a nonshared form put its nonshared companion in one class and the entire other triple in the other class. Neither class spans the given form's linear part.
