# Nondegenerate limits for Euclidean lattice balls

Supporting proof for [the fixed-dimensional Davenport limits](PROOF.md).

Let $`B_M^{(d)}=\{v\in\mathbb Z^d:\|v\|_2\le M\}`$. A word over a set of vectors is a nonempty finite sequence with repetitions allowed. It is minimal zero-sum if it sums to zero but no nonempty proper subset of occurrences does. Write $`\mathsf D`$ for the largest length of such a word, and $`\mathsf D^{(k)}`$ for the corresponding maximum with exactly $`k`$ distinct vectors.

Write

```math
\Delta_d=\sqrt{(d+1)^{d+1}/d^d}.
```

**Nondegenerate limit theorem.** Fix $`d\ge2`$. Suppose $`M\to\infty`$ and minimal zero-sum words over $`B_M^{(d)}`$ have lengths $`N\ge(\Delta_d-o(1))M^d`$. If the empirical probability measures of their vectors divided by $`M`$ converge to a measure not supported on any proper linear subspace, then eventually each word has $`d+1`$ distinguished vectors forming a positive circuit. The primitive word on those vectors has length at least $`N`$ plus the number of occurrences outside them. The scaled distinguished vectors approach a regular simplex on the unit sphere up to orthogonal transformations, and each occurs $`(1/(d+1)+o(1))N`$ times. In particular, if the words are longest possible they have no other vectors.

We prove the nondegenerate theorem here; the [weighted bound](WEIGHTED.md) handles degenerate limits separately. All arguments below allow passages to subsequences: to establish any asserted eventual property it suffices to find a further subsequence with the property from every infinite countersequence.

## 1. Diffuse tags and the prefix lattice

In this section one can replace the Euclidean unit ball by any compact body $`K\subset\mathbb R^d`$ containing zero. Write

```math
L(K)=\max_{x_1,\ldots,x_d\in K}|\det(x_1,\ldots,x_d)|.
```

Suppose the words have letters in $`MK\cap\mathbb Z^d`$, lengths $`N\asymp M^d`$ and full-dimensional weak limit $`\mu`$ as above. Its mean is zero. List actual distinct letters in order of decreasing relative frequencies, breaking ties arbitrarily, and pass to a subsequence so each fixed rank $`i`$ has limiting frequency $`p_i`$ and limiting scaled location $`z_i`$ (pad by zeros). The measure

```math
\nu=\mu-\sum_i p_i\delta_{z_i}
```

is nonnegative by convergence for each fixed truncation. We claim that

```math
\nu\ne0 \quad\Longrightarrow\quad \limsup N/M^d\le L(K). \qquad(1)
```

In particular this excludes even a diffuse part concentrated at the origin for the nondegenerate limit theorem, since $`L(B_1)=1<\Delta_d`$ for the real unit ball.

Suppose $`\nu\ne0`$. Removing the first $`r_M`$ actual types with $`r_M\to\infty`$ sufficiently slowly, the remaining empirical measure, with denominator still $`N`$, converges to $`\nu`$ by diagonal selection. No actual letter has multiplicity above $`N/(r_M+1)`$ there. Choose $`u\in\mathrm{supp}\nu`$. If $`u\ne0`$, complete $`u`$ to a basis with $`v_1,\ldots,v_{d-1}`$ from $`\mathrm{supp}\mu`$. If $`u=0`$, take a basis $`v_1,\ldots,v_d`$ from $`\mathrm{supp}\mu`$. Consider disjoint small neighborhoods of radius at most $`\delta`$ around these points, with boundaries of zero mass. For sufficiently small fixed $`\rho>0`$ choose $`d`$ disjoint tag lists of $`\lfloor\rho N\rfloor`$ occurrences each from the remainder near $`u`$, and one list of this size from the whole word near each $`v_i`$.

Pair each $`v_i`$-list bijectively with its own tag list. Sum each pair into one letter; the remaining tag list, if any, stays unpaired. This preserves minimality, since any proper zero subword expands to one originally. Choose the pairings so each resulting list has maximum letter multiplicity $`o(N)`$. Indeed, with uniform random bijections any two distinct positions in one paired list agree with probability $`o(1)`$: after exposing one tag, at most $`o(N)`$ choices of the other give the required difference. The expected total number of equal pairs within the lists is $`o(N^2)`$, which suffices.

These $`d`$ resulting lists are blocks $`1,\ldots,d`$. The unselected occurrences form block $`0`$. Denote their sizes by $`n_j`$, total vectors by $`V_j`$, scaled means by $`b_j=V_j/(Mn_j)`$ and total new length by $`N'=\sum n_j\ge(1-d\rho)N`$. For fixed small parameters all block sizes are comparable to $`N`$. The vectors $`b_1,\ldots,b_d`$ are within $`2\delta`$ of the independent reference vectors

```math
(u+v_1,\ldots,u+v_{d-1},u)\quad\text{or}\quad(v_1,\ldots,v_d),
```

whose determinant has absolute value at most $`L(K)`$ by column subtraction. We have $`b_0=O(\rho)`$ since $`\sum V_j=0`$. Hence

```math
|\det(b_1-b_0,\ldots,b_d-b_0)|\le L(K)+O(\delta+\rho).
```

Order each block independently and uniformly at random. Extend periodically in both directions and let $`P_j(t)`$ be the prefix sums, so $`P_j(0)=0`$ and $`P_j(t+n_j)=P_j(t)+V_j`$. Consider

```math
(t_0,\ldots,t_d)\longmapsto\sum_{j=0}^d P_j(t_j)
    \pmod{\mathbb ZV_1+\cdots+\mathbb ZV_d},\qquad 0\le t_j<n_j. \qquad(2)
```

The expected fraction of inputs colliding with any other input tends to zero, as follows.

Fix an input. Given a collision, add integral periods to the other input until the prefix sums agree in $`\mathbb Z^d`$. Let $`h_j`$ be the resulting differences of indices from the fixed input. Subtract the largest of the floors $`\lfloor h_j/n_j\rfloor`$ in periods from every block; the signed increments still sum to zero. If all floors had been equal, the remaining differences are in $`[0,n_j)`$, impossible by minimality and distinctness. Otherwise the differences include a negative and a nonnegative entry. Uniformly for large $`M`$,

```math
\Big\|\sum h_j b_j\Big\|\ge c\max |h_j|
\qquad\text{when }\min h_j\le0\le\max h_j
```

for some $`c>0`$ depending on the fixed parameters. Indeed, normalize $`\max|h_j|=1`$ and use compactness: every limiting matrix has rank $`d`$ with a strictly positive kernel relation unique up to scaling.

For fixed small $`\epsilon>0`$, except with probability $`O_\epsilon(e^{-c_\epsilon T})`$, all signed increments from these positions with lengths $`T\le l\le n_j`$ differ after scaling by $`1/M`$ from the signed means by at most $`\epsilon l`$. This is the [sampling-without-replacement Hoeffding bound](https://arxiv.org/pdf/1309.4029#page=2) in each coordinate and direction, summed over lengths. Longer increments split into whole periods with no error and a remainder. Every signed increment therefore has error at most $`\epsilon |h_j|+O(T)`$. Choosing $`\epsilon<c/(2(d+1))`$ forces $`\max|h_j|=O(T)`$.

For fixed $`T`$ any nonzero relation of these bounded lengths must use at least one of the tagged blocks: a nonempty increment from block $`0`$ alone cannot be zero by minimality. For each of the finitely many candidate difference vectors, expose all letters of the increments but one in a tagged block. Its required value is determined, and its conditional probability is $`o(1)`$ by that block's maximum multiplicity and sampling without replacement. Letting $`M\to\infty`$ and then $`T\to\infty`$ proves the collision assertion uniformly in the initial input.

Consequently for some orders

```math
(1-o(1))\prod_{j=0}^d n_j\le |\det(V_1,\ldots,V_d)|.
```

Since $`b_0=-\sum_{j=1}^d(n_j/n_0)b_j`$, this is equivalent to

```math
(1-o(1))N'/M^d\le|\det(b_1-b_0,\ldots,b_d-b_0)|.
```

Taking $`\delta,\rho`$ arbitrarily small in that order proves (1).

## 2. Saturation of the circuit bound

Return to the Euclidean ball with the hypotheses of the nondegenerate limit theorem. We have $`N=O_d(M^d)`$ by the box bound of [Plagne and Tringali, Theorem 5](https://www.impan.pl/shop/en/publication/transaction/download/product/91022#page=6), or directly by the Steinitz lemma and distinct partial sums. By (1), $`\sum p_i=1`$.

A positive circuit is a minimal-support nonzero nonnegative real relation among columns. Its kernel on this support is one-dimensional (otherwise perturb and drop a coordinate); for integral columns we take the primitive integral generator $`c`$. Write $`|c|_1`$ for its length. Every nonnegative relation decomposes as a nonnegative real linear combination of these circuits, by successive subtraction until a coordinate vanishes. For columns in $`B_M^{(d)}`$,

```math
|c|_1\le\Delta_d M^d \qquad(3)
```

for large $`M`$. Indeed, a circuit of rank $`k<d`$ has length $`O_d(M^k)`$ by selecting $`k`$ independent coordinate rows and taking signed maximal minors. In full rank the $`d+1`$ signed minors all have the same strict sign. The primitive length is their absolute sum divided by their gcd, hence at most the augmented determinant in absolute value, with last row all ones. For scaled columns $`u_i`$ append $`1/\sqrt d`$ instead of $`1`$ to each column and apply Hadamard's inequality. This gives the bound $`\Delta_d`$ for the scaled augmented determinant, with equality only if $`\|u_i\|=1`$ and $`u_i\cdot u_j=-1/d`$ for distinct $`i,j`$.

There is a fixed finite set $`I`$ of positive-frequency ranks whose limit locations positively span $`\mathbb R^d`$: no closed halfspace through zero contains all the $`z_i`$ of positive frequency by full rank and zero mean, so use compactness of the unit sphere. Their actual columns also positively span for all sufficiently large $`M`$. We may enlarge $`I`$ to any fixed finite set of positive-frequency ranks. Write $`a_i`$ for the actual vector and $`m_i`$ for its multiplicity.

For any $`\epsilon>0`$ there is a fixed finite list $`F\supset I`$ of positive-frequency ranks on which the matrix $`A_M=(a_i)_{i\in F}`$ has a real relation $`q`$ with

```math
q_i,\ m_i-q_i\gg N\quad(i\in F),\qquad q_i\ge m_i/2\quad(i\in I),\qquad
\sum_{i\in F} q_i>(\Delta_d-\epsilon)M^d. \qquad(4)
```

Indeed first shrink all counts by a fixed factor $`1-\gamma`$ close to one. Truncate at a sufficiently large fixed rank, retaining $`I`$. If there are only finitely many positive frequencies, use them all. Correct the residual sum on $`d`$ fixed columns of $`I`$ with independent limits. Their inverse has norm $`O(1/M)`$, so the count adjustments are $`O(N)`$ times the omitted mass. Choose this mass small compared to $`\gamma`$, the fixed anchor frequencies and $`\epsilon`$, using $`N=O_d(M^d)`$. This proves (4), with constants possibly depending on the finite list.

### 2.1. Integral relations on a fixed list

Pass to a further subsequence where for each fixed $`a\in\mathbb Z^F`$ the assertion $`A_M a=0`$ is eventually constant. The subgroup of eventual relations is saturated, and all its elements are relations simultaneously for large $`M`$ by finite generation. In a basis of the free quotient we have

```math
A_M=T_M B,\qquad B:\mathbb Z^F\twoheadrightarrow\mathbb Z^t,\quad
T_M:\mathbb Z^t\longrightarrow\mathbb Z^d.
```

Here $`B`$ is fixed, $`T_M`$ has entries $`O(M)`$ by a fixed integral right inverse for $`B`$, and $`\ker_{\mathbb Z}T_M`$ has no nonzero vector of bounded size for large $`M`$. There is no nonzero nonnegative vector in $`\ker_{\mathbb R} B`$: by rationality this would give a fixed nonnegative integral relation, a forbidden proper zero subword as all multiplicities in $`F`$ tend to infinity. Thus (4) gives $`t\ge d+1`$.

The lattice $`\ker_{\mathbb Z} T_M`$ has covolume $`O(M^d)`$ in its span. Indeed, its covolume equals that of the saturated row lattice of $`T_M`$, at most the product of the row lengths. For the equality, take the exterior product of a basis of the saturated row lattice and its orthogonal complementary product; the latter is, up to sign, the exterior product of a basis of the integral kernel. Both are primitive by saturation and have equal norm.

If $`t-d\ge2`$, [Minkowski's second theorem](https://arxiv.org/pdf/math/0204158#page=2) gives product of successive minima $`O(M^d)`$. The first tends to infinity, so the last is $`o(M^d)`$. Thus the covering radius in the kernel span is $`o(N)`$ by rounding in a sublattice generated by independent short vectors. Approximate $`Bq`$ by an integral kernel vector within $`o(N)`$. This lifts to an integral vector within $`o(N)`$ of $`q`$: correct its image by a fixed real right inverse of $`B`$, then round inside a translate of the fixed lattice $`\ker_{\mathbb Z}B`$, possible by surjectivity. By (4) we obtain a forbidden nonempty proper zero subword.

Hence $`t=d+1`$, and $`\ker_{\mathbb Z}T_M=\mathbb Zg_M`$ with $`\|g_M\|\asymp N`$; any subsequence with $`\|g_M\|=o(N)`$ gives the same rounding contradiction. All nonzero nonnegative relations of $`A_M`$ have $`B`$-images on one open ray by the property of $`\ker B`$. Orient $`g_M`$ that way. Every primitive positive circuit $`c`$ on $`F`$ satisfies $`Bc=k(c)g_M`$ for a positive integer $`k(c)`$, and

```math
Bq=\tau_M g_M,\qquad \tau_M=O(1),\qquad \limsup\tau_M\le1. \qquad(5)
```

Indeed, if $`\tau_M\ge1+\delta`$ on a subsequence for some fixed $`\delta>0`$, round $`q/\tau_M`$ within the integral fiber of $`B`$ over $`g_M`$ at bounded cost. This again produces a forbidden proper zero subword by (4).

### 2.2. Reserving a circuit

For each fixed $`I`$ as above, **every** primitive positive circuit on $`I`$ has length $`(\Delta_d+o(1))M^d`$, uniformly over the choices. Moreover on a sufficiently large fixed list and an extracted subsequence, all their images are $`g_M`$ itself.

To see this, choose a fixed $`0<\kappa<1`$ so small that $`\kappa\Delta_d M^d\le m_i/2`$ for every $`i\in I`$ for all large $`M`$. This uses only $`I`$ and the lower bound on $`N`$, not $`\epsilon`$ or the enlarged list. Form (4) and the quotient above. For **any** primitive positive circuit $`c`$ on $`I`$, the real vector $`q-\kappa c`$ is a nonnegative relation by (3) and (4). Decompose it into positive circuits. Each circuit has image at least one unit of $`g_M`$ and length at most $`\Delta_d M^d`$, so

```math
\tau_M\ \ge\ \kappa k(c)+\frac{\sum q_i-\kappa |c|_1}{\Delta_d M^d}
\ >\ 1-\frac{\epsilon}{\Delta_d}
      +\kappa\left(k(c)-\frac{|c|_1}{\Delta_d M^d}\right). \qquad(6)
```

This reservation and decomposition take place only in the real cone: no partial integral circuit is being selected from the word. The only prohibited subword required by the argument is the integral rounding of the full scaled relation in (5), which lies strictly within the available multiplicities.

For $`\epsilon<\kappa\Delta_d/2`$, (5)–(6) force $`k(c)=1`$ simultaneously for all these circuits for large $`M`$ on the extracted subsequence. If along any subsequence some such circuit had length at most $`(\Delta_d-\delta)M^d`$ with $`\delta>0`$ fixed, first choose $`\epsilon<\kappa\delta/2`$, then extract the quotient on that subsequence. This again contradicts (5)–(6), proving the length assertion independently of the quotient chosen.

### 2.3. Identifying the frequent vectors

Take a circuit on the fixed spanning list $`I`$, passing to a subsequence with fixed support. By (3) and the length assertion, it uses $`d+1`$ columns, say $`a_0,\ldots,a_d`$, whose scaled limits $`u_0,\ldots,u_d`$ are a unit regular simplex. Its signed maximal minors have gcd one for all large $`M`$, since otherwise its length is at most $`\Delta_d M^d/2`$. Consequently these columns generate $`\mathbb Z^d`$ by Smith normal form. Its primitive relation $`c`$ has

```math
c_i/M^d\longrightarrow \Delta_d/(d+1)
```

on the support by symmetry of the limiting simplex and convergence of the cofactors.

There cannot be another positive-frequency rank $`j`$. Add it to $`I`$. For every large $`M`$, $`-a_j`$ is in the positive cone of at most $`d`$ of the simplex columns (subtract a multiple of their positive relation until some coefficient vanishes, and use independence of proper subsets). This gives a second positive circuit containing $`a_j`$. Pass to a subsequence with fixed support. By the length assertion, this circuit replaces exactly one column $`a_i`$ and again has the same limiting coefficients after scaling. Choose the simultaneous quotient in §2.2 for this enlarged $`I`$. Both circuits have image $`g_M`$. Subtract their images, divide by $`M^d`$ and take limits: the $`i`$ and $`j`$ columns of the fixed $`B`$ coincide. Thus $`a_i=a_j`$ for large $`M`$, impossible for distinct actual types.

We have therefore identified all the positive frequencies. Their sum is one and their barycenter is zero, so each is $`1/(d+1)`$. In particular the remaining number of occurrences is $`o(N)`$.

## 3. Rare tails cannot improve the simplex circuit

Let $`A=(a_0,\ldots,a_d)`$, and let $`m`$ be its vector of actual multiplicities. We have $`N=(\Delta_d+o(1))M^d`$: otherwise along a subsequence all $`m_i`$ strictly exceed $`c_i`$, giving a proper zero subword. Thus $`m=c+o(N)`$ coordinatewise. Write $`w_1,\ldots,w_s`$ for the remaining letters, with $`s=o(N)`$.

For each tail letter choose an integral lift $`Az_j=-w_j`$, possible because the simplex columns generate $`\mathbb Z^d`$. Adjust by integer multiples of $`c`$ to write

```math
z_j=\alpha_j c+e_j,\qquad -1/2\le\alpha_j<1/2,\qquad e_j\perp c,\qquad
\|e_j\|=O(1).
```

The last estimate is uniform: the nonzero singular values of $`A`$ are comparable to $`M`$, since the scaled columns approach a full-rank simplex.

Every subset sum of the $`\alpha_j`$ is at distance $`o(1)`$ from an integer, uniformly in the subset. Otherwise a fractional part lies in $`[\delta,1-\delta]`$ for fixed $`\delta>0`$ along a subsequence. Adjust the sum of those lifts by an integer multiple of $`c`$. The resulting integral vector equals the fractional part times $`c`$ plus $`O(s)=o(N)`$ in each coordinate, hence lies strictly between $`0`$ and $`m`$ in every coordinate. Together with the selected tail letters it gives a forbidden proper zero subword. Consequently $`\sum_j|\alpha_j|=o(1)`$: the single phases tend to zero uniformly, and if either their positive or negative parts had total bounded below, successive addition of just that sign would cross a small fixed threshold in vanishing steps, contradicting the subset assertion.

It follows that $`\sum_j z_j=o(N)`$. Since $`A(m-\sum_j z_j)=0`$ and the primitive kernel generator is $`c`$, necessarily

```math
m=c+\sum_{j=1}^s z_j . \qquad(7)
```

In addition every $`z_j`$ has a negative coordinate. Indeed $`\|z_j\|=o(N)`$ uniformly, so a nonnegative lift would give a proper zero subword with that one tail letter.

We claim $`\sum_{i=0}^d(z_j)_i\le-2`$ for every $`j`$ for all large $`M`$. Suppose instead that offending lifts exist along a subsequence. Since $`z_j=\alpha_j c+O(1)`$ with all $`c_i\asymp N`$, the negative coordinate and the lower bound $`-1`$ on the coordinate sum force $`\alpha_j N=O(1)`$ in absolute value. Pass to a constant integral lift $`z`$. The limiting simplex satisfies

```math
1\ge\Big\|\sum_i z_i u_i\Big\|^2
  =\frac1d\sum_{i<k}(z_i-z_k)^2.
```

The largest and smallest entries therefore differ by at most one: a difference of at least two contributes at least four, and each other entry contributes at least two from its two differences with these extremes. As some entry is negative, all entries are nonpositive. Their sum is at least $`-1`$, so $`z`$ is a negative unit coordinate, making that tail letter equal to an anchor. This contradicts its definition.

Summing (7) now gives

```math
N=|c|_1+\sum_{j=1}^s\left(1+\sum_{i=0}^d(z_j)_i\right)\le |c|_1-s .
```

The primitive positive circuit is itself minimal zero-sum. This proves the nondegenerate limit theorem, including the assertion for all extremizers rather than just existence.
