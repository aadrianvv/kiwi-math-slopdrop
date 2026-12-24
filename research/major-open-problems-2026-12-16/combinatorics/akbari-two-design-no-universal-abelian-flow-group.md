# No universal finite abelian coefficient group for zero-sum flows on simple 2-designs

For a \(2\)-design \((V,\mathcal B)\) and an abelian group \(G\) written additively, a **zero-sum \(G\)-flow** is a map \(f:\mathcal B\to G\) with \(\sum_{C\ni v} f(C)=0\) for every point \(v\); it is nowhere zero if no block maps to zero. The coefficients of these equations are the ordinary unsigned incidences, as in the integral zero-sum flow problem.

**Theorem.** For every integer \(m\ge2\) and every sufficiently large prime \(q\equiv1\pmod{30m}\), there is a simple nonsymmetric \(2\)-\((2q,q,\lambda)\) design with a block \(B\) whose intersection with every other block is divisible by \(m\). The lower threshold on \(q\) can be absolute; the design can be constructed deterministically in time polynomial in \(q\). In particular every zero-sum flow into any abelian group killed by \(m\) is zero on \(B\); every integral zero-sum flow has \(m\mid f(B)\).

Thus there is no finite abelian group that supplies a nowhere-zero zero-sum flow to all nonsymmetric simple \(2\)-designs (take \(m\) to be the exponent of the proposed group). There is also no uniform bound on the integral values: along all sufficiently large primes \(q\equiv1\pmod{30}\), choose \(m=(q-1)/30\); any integral nowhere-zero flow on the resulting design has \(|f(B)|\ge(q-1)/30\), linear in the number of points. The result neither precludes integral flows with design-dependent bounds nor addresses fixed block size or Steiner triple systems.

This is the all-moduli strengthening of the [preceding odd-modulus construction](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/1246066394fbf6c606ac7c61b0a1506fa1737093/research/major-open-problems-2026-12-16/combinatorics/akbari-two-design-unbounded-nowhere-zero-flow.md) and [explicit 62-point disproof](./akbari-two-design-nowhere-zero-five-flow-counterexample.md) of [Akbari–Khosrovshahi–Mofidi, BCC22.1 (2009)](https://webspace.maths.qmul.ac.uk/p.j.cameron/preprints/prob22.pdf#page=2), also [Conjecture 1.2 of the later Steiner-systems paper](https://arxiv.org/pdf/2101.00867#page=2). It uses the same modular witness and disjoint-copy idea, but four affine families suffice, independently of the coefficient group, with no Paley input. The group-coefficient conclusion concerns designs, not the signed vertex equations of Tutte's graph flows. Targeted searches did not locate an earlier obstruction for all finite coefficient groups in simple designs.

## 1. Four affine families

Split the point set into two disjoint \(q\)-sets \(B,W\), both labeled by \(\mathbb F_q\), and put \(L=q-1\) and \(A=(2q-1)L\). Use four pairs \((a,d)\), namely \((1,2),(1,3),(2,5),(2,3)\), and set \(t=aL/d\). Let \(D\) be the union of the first \(a\) consecutive cosets of the order-\(L/d\) subgroup of \(\mathbb F_q^\times\), in a cyclic quotient order, omitting \(0\). Use the orbit of \(D\) under \(\operatorname{AGL}(1,q)\) in each half. This orbit has \(qd\) distinct \(t\)-sets: the multiplier map is injective on the stabilizer since a nonidentity translation acts transitively on the prime field, so the stabilizer is abelian. It contains the scalar subgroup of order \(L/d>1\); anyone commuting with a nonidentity scalar has zero translation part. The proper nonempty consecutive coset interval has a unique entry boundary in the cyclic order, so its scalar stabilizer is exactly that subgroup.

The **cross family** for \((a,d)\) consists of the unions of a first-half orbit block and the complement of a second-half orbit block. It has \(N=q^2d^2\) distinct blocks, each of size \(q\) and with \(t\) points in \(B\). The pair counts in this family are constant on each of the three classes \(BB,BW,WW\), by independent affine 2-transitivity on the halves. Double counting gives
\[
 BB=\frac{Nt(t-1)}{q(q-1)},\quad BW=\frac{Nt(q-t)}{q^2},\quad
 WW=\frac{N(q-t)(q-t-1)}{q(q-1)}.
\]
Thus in coordinates \(x=BB-BW\) and \(z=(BB-WW)/q\), its contribution is the integral vector
\[
 E_{a/d}=(Aa^2-q^2ad,\ 2Lad-qd^2).                                \tag{1}
\]
Our target from cross families is \((-1,0)\). Adding one copy each of the full halves \(B,W\) then increases \(BB\) and \(WW\) by one without changing \(BW\), giving a 2-design.

## 2. Exact balancing by nonnegative counts

The three columns \((a^2,ad,d^2)\) from the first three types in the listed order are \((1,2,4),(1,3,9),(4,10,25)\), with determinant \(-1\). The vector
\[
 (u,v,w)=\bigl(-(1+3q+7q^2),\ qb,\ 2Lb\bigr),\qquad b=15-14q,
\]
maps to \((-1,0)\) under \((u,v,w)\mapsto(Au-q^2v,2Lv-qw)\): simply \(A(1+3q+7q^2)=1-15q^3+14q^4\). Applying the integral inverse of that fixed column matrix gives signed counts on the first three types of size polynomial in \(q\); start the fourth at zero.

To make all counts nonnegative, the slopes \(x/(qz)\) in (1) tend to \(1/3,2/5,3/4,2/3\) for types \(1/3,2/5,1/2,2/3\), respectively. The first two have \(z<0\), the half type has \((x,z)=(-3q+1,-4)\), and the last has \(z>0\) for large \(q\). Consequently for each \(r\in\{1/3,2/5\}\), the triple
\[
 U=E_r,\qquad V=E_{1/2},\qquad W'=E_{2/3}
\]
has all three cyclic determinants \(\det(V,W'),\det(W',U),\det(U,V)\) strictly negative. Indeed \(\det(C,D)=q z_C z_D\,[x_C/(qz_C)-x_D/(qz_D)]\), so these signs follow from the strict order of the limiting slopes and the signs of the \(z\)'s. Their negatives are positive integer coefficients of a zero combination of \(U,V,W'\), by the two-dimensional determinant identity. Add these two dependencies, putting zero in each absent fourth slot, to obtain a positive integral relation on all four types. Its coefficients are polynomially bounded. Adding a polynomial multiple of it to the initial signed counts makes all counts nonnegative without changing their sum of vectors.

## 3. Disjoint copies and the flow obstruction

Realize these polynomially many cross-family copies without any repeated block by independently relabeling the two halves at each step. Under two uniform random relabelings, every new block is uniform over the \(\binom qt^2\) possible cross blocks of its type. If \(K\) blocks are already present, the expected number of collisions is at most \(Kq^2d^2/\binom qt^2<1\) for all sufficiently large \(q\). The denominator grows exponentially, since all four ratios \(t/q\) remain bounded away from \(0,1\); the numerator is polynomial uniformly in \(q\), independent of \(m\). Hence a disjoint relabeling exists at every step. The deterministic implementation reveals each permutation image in turn and chooses a possible image not increasing the conditional expected collision count. For one new/old block pair, a revealed membership mismatch gives zero probability, and otherwise the conditional probability is the product, over the two halves, of \(\binom{u}{r}^{-1}\), with \(u\) the unrevealed domain size and \(r\) the number of its domain points belonging to the new block. This follows from the uniform remaining bijection. Thus all comparisons use exact sums of polynomially many rationals of polynomial bit length; the affine orbit lists and all placement steps also have polynomial size in \(q\).

Add \(B,W\) once. The pair counts agree by the target vector, and some cross family is used, so the index is positive and there are more than \(2q\) blocks. Every cross block meets \(B\) in \(t=a(q-1)/d\) points; \(dm\mid q-1\) for the four allowed \(d\)'s. The block \(W\) misses \(B\). Summing the incidence equations over the points of \(B\) therefore gives \(q f(B)=0\) in any abelian group killed by \(m\), and \(q\equiv1\pmod m\) makes this \(f(B)=0\). Over the integers the same sum gives \(q f(B)\equiv0\pmod m\), so \(m\mid f(B)\). Dirichlet's theorem supplies arbitrarily large primes in the required classes.

The integral lower bound is nonvacuous. For a nonsymmetric \(2\)-design with \(v\) points and \(b>v\) blocks, let \(M\) be the point-block incidence matrix. The identity \(MM^{\mathsf T}=(r-\lambda)I+\lambda J\) and equal block sizes make the diagonal of the row-space projector \(M^{\mathsf T}(MM^{\mathsf T})^{-1}M\) constant, hence equal to its trace divided by \(b\), or \(v/b<1\). (The designs here have \(r>\lambda\).) Each coordinate therefore restricts nontrivially to \(\ker M\). This rational vector space is not the union of finitely many proper coordinate hyperplanes, so there is a nowhere-zero rational flow and hence an integral one after clearing denominators.
