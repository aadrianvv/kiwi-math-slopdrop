# Pure O-sequences for weighted corank-three matroids by triangle packing

Research manuscript. The proof has been independently reviewed; priority remains provisional. Exact new scope below concerns one parallel class of size two in the rank-three dual; unweighted consequences overlap an earlier stronger claimed theorem and must not be presented as new rank coverage.

**Theorem.** Let N be a finite simple rank-three matroid, and let Q be obtained by replacing one point of N by a parallel pair, with all other classes singleton. Give that point weight 2 and all others weight 1, and let n be the total weight. A *long line* is a rank-two flat of N of total weight at least 4. Write its weight as L_i and put a_i=L_i−1 and S=Σ_i a_i. The h-vector of M=Q* is a pure O-sequence if either
(i) S≤n−1; or
(ii) there are at most three long lines.
The theorem is about weighted rank-three duals, hence about corank-three matroids of unbounded rank.

**Priority and attribution.** [Yiming Liu, *Pure O-Sequences for Duals of Simple Rank-Three Matroids*, Zenodo 23569812 v1.0.0, 22 October 2026](https://doi.org/10.5281/zenodo.23569812), Theorem 1.1, claims the entire simple-dual case, using a separate longer numerical packing construction; Lemma 2.1 gives the unweighted version of the coefficient formula below. Liu explicitly excludes parallel expansions. [Aditya Reddy Pullagurla, *Suho Oh fibre systems and pure O-sequences for corank-3 matroids*, Zenodo 24908685 v1, 6 December 2026](https://doi.org/10.5281/zenodo.24908685) treats the cosimple case with line size at most 3, and with size at most 4 and the stated dead-node rank lower bound; its weighted cases include at most seven simple classes, uniform simplification, disjoint-line configurations, and geometries consisting of two intersecting lines. We do not rely on either recent proof. The theorem here permits intersecting nontrivial lines with arbitrary outside geometry (within the numerical conditions), on arbitrarily many simple classes. For example in the real plane take two long lines meeting at a displayed ordinary point, with arbitrarily many ordinary points on each, and at least two generic points outside their union, one doubled. The weighted long lines intersect, do not cover the geometry, and have no bound on their sizes. Neither cited weighted scope describes this general arrangement. Priority outside these precise comparisons remains provisional. Small instances on at most nine physical elements can use [De Loera–Kemper–Klee, §5](https://arxiv.org/abs/1106.2576); numerical packing suffices except the few cases explicitly indicated below.

## 1. Weighted coefficient reduction and pair budget

Let r=n−3, U_j=binom(j+2,2) for j≥0 and U_j=0 otherwise. Choose each physical element of Q independently with probability 1−z, as a polynomial device. The probability of a spanning set divided by (1−z)^3 is H_{Q*}(z): taking complements gives its independent sets, with z for each chosen complement and 1−z for each other element. The event of occupying only classes in a line of weight L has probability z^(n−L). Any occupied set of classes of rank 2 lies on one unique line. Overcounting the empty or rank-one occupied sets contributes only terms of degree at least n−2: for an individual class of weight b≤2 its alone-occupied event has polynomial z^(n−b)(1−z^b). Hence for 0≤j≤r,
h_j(M)=U_j−Σ_{lines L} U_{j−n+L}.                                        (1)
Lines of weight 2 contribute nothing in this range. Each weighted 3-line subtracts one monomial in degree r only. Each long line can be modeled by a principal monomial exclusion with generator degree n−L_i.

Let q be the number of long lines, g the number of them containing the doubled point, and S_H=Σ_{long lines through doubled point}a_i. Let T be the number of weighted 3-lines and T21 the number of those consisting of the doubled point and one ordinary point. Put
P=binom(n,2)−Σ_i binom(L_i,2),   A=binom(n−1,2)−Σ_i binom(L_i−1,2),   w=n−1−S.
Then P−A=w. In the pair count always use pairs between DISTINCT underlying classes, counted with their product weights. The total is binom(n,2)−1; line i uses binom(L_i,2) minus one if it contains the doubled point. Weighted 3-lines use three pairs if of type 111 and two if of type 21. Each pair belongs to exactly one line, so
3T ≤ P−1+g+T21.                                                        (2)
The ordinary neighbors in long lines through the doubled point are all distinct across those lines. On line i there are L_i−2=a_i−1 such neighbors. Removing them from n−2 total ordinary points gives
T21 ≤ n−2−S_H+g,     T21+g−1 ≤ (S−S_H)+w+2g−2.                        (3)
For arithmetic use
A=Σ_{i<j}a_i a_j+wS+binom(w,2),                                        (4)
where the last binomial is w(w−1)/2 even if w is negative.

## 2. Sparse long-line packing (w≥0), purity and parity holes

On degree r consider the triangular grid of exponent triples (x,y,z) with sum r. For each long line place a principal forbidden triangle with anchor (alpha,beta,0), alpha+beta=n−L_i. Its bottom row z=0 occupies x from alpha through alpha+(L_i−3), a total of L_i−2=a_i−1 sites. Lay these intervals in succession in that row, with at least one unused site between them. This fits because the used sites plus the q−1 separators total S−1≤n−2=r+1; omit the construction entirely when q=0. Explicitly, for endpoints alpha_i,E_i take beta_i=r−E_i; all exponents are nonnegative. For earlier interval i and later interval j, the least common multiple of the anchors has degree alpha_j+beta_i≥r+2. Thus the principal exclusions do not overlap through degree r, and their least common multiples are one degree past even the joint support of two distinct degree-r successors of a degree-(r−1) monomial.

There remain exactly A allowed top monomials. Before additional removals, every allowed monomial below r−1 can reach degree r−1 by increasing its z exponent, since all anchors have z exponent zero. An allowed degree-(r−1) monomial has at most one successor prohibited by the original anchors: one anchor cannot forbid two successors without forbidding their gcd, and two different anchors cannot divide two successors by the least-common-multiple bound. Also its z-successor is always allowed.

Select T further removed top monomials from the more populated parity class of z-rows, provided T≤ceil(A/2). All lower counts are unchanged. Purity persists: if the current z-row is the removal parity, use the z-successor in the other row; otherwise the x- and y-successors remain in the current row, and at least one was not forbidden. This proves (1) in every degree and purity.

For q≥2 and w≥0, (2)–(3) show that A≥2(S−S_H)+4w+4g−4 suffices even without rounding. In (4), wS+binom(w,2)≥4w. If q=2 and the values are a,b≥3, the required pair-product inequality ab≥2(S−S_H)+4g−4 is respectively ab≥2(a+b)−4 for g=0, ab≥2b (or 2a) for g=1, ab≥4 for g=2. Each holds directly. If q≥3, Σ pairs a_i a_j≥(3/2)(q−1)S≥3S. Then 3S≥2(S−S_H)+4g−4 because S≥3q and S_H≥3g. This proves all such cases.

If q=0, A=binom(n−1,2), w=n−1. Use (2) and T21≤n−2; it suffices A≥4n−8, true for n≥9. The smaller cases belong to the cited small-matroid theorem.

If q=1 write a=L−1≥3, so A=aw+binom(w,2).
- If the doubled point lies on the long line, g=1 and T21≤w, so A≥4w suffices. This holds when a≥4 or w≥3; the remaining instances have n≤6.
- If it lies off that line, g=0 and w≥2. If w=2 then the doubled class is the only class outside the line, every other weighted 3-line is a type-21 line meeting that class, and T=a+1=ceil(A/2). If w≥3 use T21≤n−2 in (2). The sufficient inequality is A≥2a+4w−4, which holds for w≥4 and a≥3 since (w−2)a+binom(w,2)−4w+4≥binom(w,2)−w−2≥0. At w=3 it holds for a≥5, and the two smaller cases have n≤8.

## 3. Exceptional two or three lines, where w<0

For two long lines their weighted intersection is at most 2, so n≥S. If w<0 then n=S, their intersection is the doubled point, and the two lines cover the geometry. Thus w=−1, g=2, T21=0. Use principal exclusions x^(n−L_1), y^(n−L_2). Their least common multiple has degree r+1, so they are disjoint through degree r. Increasing z still extends lower monomials freely. At degree r−1 there is only one possible allowed monomial whose x and y successors are both forbidden: its x,y exponents are exactly the two caps minus one, with sum r−1 and z=0. Keep its z-successor protected. The rest of the parity-row argument of §2 works, now discarding from the removal pool this at most one protected monomial. Here A=(a_1−1)(a_2−1)≥4 and 3T≤P+1=A. Since ceil(A/2)−1≥floor(A/3) for every integer A≥4, this suffices. This two-lines-cover case itself overlaps Pullagurla.

For three long lines, pair intersections are either all a common point, or pairwise distinct whenever present. The weighted overlap excess of the three sets is at most 4: in the common-point case twice its weight; otherwise at most one of the at most three intersections has weight 2. Thus n≥Σ_i L_i−4=S−1, or w≥−2. If w=−2 at least two of the lines contain the doubled point. If w=−1 at least one does, since otherwise their union already weighs at least S and the doubled point would add two more.

Use three pure-power anchors x^(n−L_1), y^(n−L_2), z^(n−L_3), choosing L_3−1=c=min_i a_i; denote the other two a_i by a,b. Pairwise least common multiple degrees are at least r+2. Indeed when the pair intersection has weight at most one, L_i+L_j≤n+1. If the pair meets at the doubled point, the third line contributes at least two weight outside their union: its only intersection with either is either the common doubled point or at most two ordinary points, and its weight is ≥4. Therefore in that case L_i+L_j≤n. As before, any monomial of degree at most r−1 that is allowed by the caps has at most one forbidden immediate successor, and therefore extends up to the top absent the further removal. Prefer one parity of z-rows for the extra holes, but remove the entire last allowed z-row from the pool (keep those monomials). At z=n−L_3−1, there are exactly c degree-r monomials, because x+y=L_3−2 and neither other cap can yet bind. For an allowed degree-(r−1) monomial in that last z-row, at least one x/y-successor is originally allowed and both stay on the untouched row; for every earlier row use the original parity argument. This provides capacity at least (A−c)/2 and preserves purity. By (2) it suffices to have
A ≥ 3c + 2w + 2T21 + 2g − 2.                                           (5)

When w=−1, use (3); the sufficient RHS is 3c+2(S−S_H)+4g−8. Explicitly:
- g=1, with heavy line size a_i=u and other sizes a,b: subtracting the RHS from A gives ab−3(a+b)+(a+b−1)u−3c+5 ≥2c²−4c−4≥0, since ab−3(a+b)≥−9 and u,a,b≥c.
- g=2, with u the size a_i of the one line not containing the double and a,b the other sizes: the difference is ab−a−b+(a+b−3)u−3c+1 ≥2c²−6c+4≥0.
- g=3, with any labeling a,b,u: the difference ab−a−b+(a+b−1)u−3c−3≥2c²−4c≥0.
Here c≥3 and ab−a−b≥3.

When w=−2 the three lines cover the geometry and g is 2 or 3. If g=3 then T21=0 (every other point lies on a long line through the double). The RHS of (5) is 3c; the difference is ab−2a−2b+(a+b−2)u−3c+3. At fixed c this is increasing in each of a,b,u≥c, so its minimum at a=b=u=c is 3c²−9c+3≥3. If g=2, with u the size a_i of the lone line not containing the double, (3) gives T21≤u−1. Then the sufficient RHS is 3c+2u−4, and the difference ab−2a−2b+(a+b−4)u−3c+7≥2c²−7c+4≥0 using ab−2a−2b≥−3 and a,b,u≥c.

Thus all stated cases have enough allowable top holes and the theorem follows. No conclusion for arbitrary weighted cores or further doubled points.