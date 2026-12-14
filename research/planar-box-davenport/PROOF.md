# The unrestricted planar box Davenport constant is asymptotic to four times the squared radius

Research draft. Proposed proof, pending specialist review.

**Prior-work distinction.** In [Girard–Plagne, arXiv:2610.16562 p. 3](https://arxiv.org/pdf/2610.16562#page=3), Theorem 1 determines the exact maximum only over sequences with exactly three support points. Corollary 2 gives an unrestricted *lower bound*. The unrestricted exact formula and equality characterization are their Conjecture 1, not an already proved result. This draft proves an unrestricted *upper bound at leading order*, with no bound on support size; it does not claim their conjectured exact finite value or extremizer characterization. The [AFTD five-support note](https://rainwangphy.github.io/aftd-platform/blog/2026-12-09-op-197-3/) likewise treats bounded support and is not an input here.

Let $Q_M=[-M,M]^2\cap\mathbb Z^2$. A word is a finite sequence with repetitions allowed; it is minimal zero-sum if it sums to zero but no nonempty proper subword does. Write $\mathsf D(Q_M)$ for the largest length of such a word over $Q_M$.

**Theorem.** Without any restriction on the number of distinct terms,
$$
\lim_{M\to\infty}\frac{\mathsf D(Q_M)}{M^2}=4.
$$

This answers the planar case of the fixed-dimensional limit question in [Plagne and Tringali, *The Davenport constant of a box*, p. 202, after Theorem 5](https://www.impan.pl/shop/en/publication/transaction/download/product/91022#page=6). Their Theorem 5(ii) already gives the lower bound $(2M-1)^2$. [Girard and Plagne](https://arxiv.org/pdf/2610.16562#page=2) give sharper lower bounds and solve the prescribed three-point-support problem. Our result does not determine the exact lower-order deficit or classify finite extremizers.

The upper bound uses two kinds of prefix counting. For full-dimensional limiting distributions we separate frequent *individual lattice vectors* from the rest. Long prefix collisions are excluded by concentration, short ones by small atoms. When all mass lies in frequent vectors, a quotient by persistent integer relations has rank at most three. For degenerate limits we instead count prefix pairs in narrow strips, including when nearly every scaled vector tends to zero.

Suppose to the contrary that for some fixed $\eta>0$ we have minimal zero-sum words of lengths $N\ge(4+\eta)M^2$ along a sequence $M\to\infty$. We can take subsequences freely. By the upper bound in Plagne and Tringali, Theorem 5(ii), $N=O(M^2)$. No term is zero. Let $\mu$ be a weak limit of the empirical probability measures of the terms divided by $M$. It has mean zero and support in $[-1,1]^2$.

## 1. Three blocks when a diffuse part is available

First suppose $\mu$ is not supported on a line. List the distinct actual lattice vectors in order of decreasing relative frequencies, breaking ties arbitrarily. By diagonal extraction assume that for each fixed rank $\ell$ its frequency tends to $p_\ell$ and its vector divided by $M$ tends to $z_\ell$, padding with zeros if necessary. Thus $\sum_\ell p_\ell\delta_{z_\ell}\le\mu$; write $\nu$ for the remaining measure. This separation is by actual vectors, not by limit locations.

Suppose $\nu$ is not supported on $\{0\}$. Remove the first $r_M$ types temporarily, where $r_M\to\infty$ sufficiently slowly that the residual measure, with denominator $N$, tends to $\nu$. Such a diagonal choice follows from convergence for every fixed truncation. No actual vector occurs more than $N/(r_M+1)$ times in this remainder. Take a small ball about a nonzero support point of $\nu$, with boundary of $\nu$-measure zero and closure away from the origin. Choose block $A$ from the remainder inside this ball so that its limiting measure is half the restricted measure. For example, take every other occurrence in each spatial cell in grids with mesh tending slowly to zero and $o(N)$ cells. Thus $|A|\asymp N$, the normalized sum $V_A/(MN)$ of its vectors has a nonzero limit, and the remaining limiting measure dominates $\mu/2$.

Divide all remaining occurrences, including the temporarily removed ones, into blocks $B,C$ by the two open sides of a line through zero parallel to the limiting sum direction of $A$. Perturb that line by a vanishing amount so no actual nonzero vector lies on it. Passing to further subsequences, all block sizes divided by $N$ and sums divided by $MN$ converge. The latter limits for $B,C$ have strictly positive and strictly negative transverse projections, respectively: the remaining measure dominates $\mu/2$, and the positive and negative parts of the transverse projection are continuous. Therefore all three sizes $n_j$ are comparable to $N$, and the limiting block means $b_j=\lim V_j/(Mn_j)$ span the plane. Their only linear relation up to multiples has all coefficients positive.

Give each block an independent uniform random ordering. Extend each ordering periodically in both directions, and write $P_j(t)$ for its prefix sums, with $P_j(0)=0$ and $P_j(t+n_j)=P_j(t)+V_j$. Consider
$$
(t_A,t_B,t_C)\longmapsto
P_A(t_A)+P_B(t_B)+P_C(t_C)
       \pmod{\mathbb Z V_A+\mathbb Z V_B},
\qquad 0\le t_j<n_j. \tag{1}
$$
We claim the expected fraction of inputs colliding with any other input tends to zero.

Fix an input. Given a collision, add integral periods to the other input until the prefix sums agree in $\mathbb Z^2$. As the three block totals sum to zero, we can shift all three period counts together further. Let $d_j$ be the resulting differences of indices from the fixed input. Subtract the largest of the three floors $\lfloor d_j/n_j\rfloor$ in periods from every block. If the floors were all equal, we now have $0\le d_j<n_j$, which is impossible by minimality and distinctness. Otherwise the differences include a negative and a nonnegative entry. The three signed increments from the fixed input still sum to zero.

There is $c>0$ such that, for all large $M$ and every real triple $d$ with $\min d_j\le0\le\max d_j$,
$$
\left\|\sum_j d_j V_j/(M n_j)\right\|\ge c\max_j |d_j|.
$$
Indeed, normalize the maximum absolute value to one and use compactness and the strict sign of the kernel relation. Fix $0<\epsilon<c/10$. Except with probability $O_\epsilon(e^{-c_\epsilon K})$, all signed increments of lengths $K\le l\le n_j$ starting at this input, after division by $M$, differ from their signed means by at most $\epsilon l$. This is the bounded sampling-without-replacement Hoeffding bound applied to each coordinate in each direction and summed over lengths. The bound is uniform in the input. Longer increments split into whole periods, with zero error, and a remainder. Thus every increment has error at most $\epsilon |d_j|+4K$. The displayed lower bound forces $\max |d_j|\le C_c K$.

For fixed $K$ these are bounded lengths. The increment in $A$ cannot be zero in length: the separating functional on $B,C$ would force any nontrivial relation between their increments to use the same sign on both blocks, contradicting minimality. For each of the finitely many candidate triples of differences, expose all terms in the increments except one in $A$. Its required vector is determined exactly, and its conditional probability is $o(1)$ by the maximum frequency bound in $A$ and sampling without replacement. First letting $M\to\infty$, then $K\to\infty$, proves the claim.

For some orderings the number of noncolliding inputs is therefore $(1-o(1))n_A n_B n_C$. The codomain of (1) has order $|\det(V_A,V_B)|$. With $\bar v_j=V_j/n_j$ and using $\sum V_j=0$, this gives
$$
(1-o(1))N\le
\left|\det(\bar v_B-\bar v_A,\bar v_C-\bar v_A)\right|
\le4M^2. \tag{2}
$$
The last inequality is the double-area bound for a triangle in the square, immediate by maximizing separately over each vertex. This is a contradiction.

## 2. Full-dimensional limits with only frequent vectors away from zero

We now assume $\mu$ spans the plane and $\nu$ is supported on $\{0\}$. There is a fixed finite set of positive-frequency ranks whose limit locations positively span $\mathbb R^2$. Indeed, a closed half-plane through zero cannot contain all these locations by full rank and mean zero. Compactness of the circle gives a finite set. Enlarge this list as needed and denote its actual vectors by the columns of $A_M\in\mathbb Z^{2\times f}$, their multiplicities by $m_i$. Each $m_i\asymp N$. There are positive coefficients on the finite list with sum vector zero in the limit, and also for all sufficiently large $M$, with coefficients bounded above and bounded away from zero. This follows by perturbing two independent columns' coefficients to correct the residual.

We record the lattice structure of any such fixed list, after further extraction. By diagonalization over $\mathbb Z^f$, for each fixed $a$ the assertion $A_M a=0$ is eventually constant. Let $K$ be the subgroup of eventual relations. It is saturated, and all its elements are relations simultaneously for large $M$, by finite generation. In a basis of the free quotient we have
$$
A_M=T_M B,\qquad
B:\mathbb Z^f\twoheadrightarrow\mathbb Z^t,\qquad T_M:\mathbb Z^t\to\mathbb Z^2 .
$$
Here $B$ is fixed, $T_M$ has entries $O(M)$ by a fixed integral right inverse for $B$, and its two nonzero singular values are $\asymp M$ by the independent limiting columns. No bounded nonzero vector belongs to $\ker_{\mathbb Z} T_M$ for large $M$. Also $\ker_{\mathbb R} B$ contains no nonzero nonnegative vector: rationality would give a fixed nonnegative integer relation, contradicting minimality since each listed multiplicity tends to infinity. Thus $t\ge3$ by the positive dependence on the columns of $A_M$.

In fact $t=3$. The lattice $\ker_{\mathbb Z}T_M$ has determinant $O(M^2)$ in its real span. Indeed its determinant is the square root of the sum of squares of the two-row minors, divided by their gcd. This follows by taking the exterior product of a basis for the saturated row lattice, whose coordinates are the maximal minors divided by their gcd, and using the orthogonal complementary exterior product for the kernel; both products are primitive since both lattices are saturated. The gcd is also the image index, by Smith normal form.

If $t-2\ge2$, the Euclidean successive minima have product $O(M^2)$ by Minkowski's second theorem in fixed dimension. The first minimum tends to infinity, so the last is $o(M^2)$. The covering radius in the kernel span is then $o(N)$ by rounding in the sublattice spanned by independent short vectors. Take a positive real relation $q$ of $A_M$, scaled so that $q_i$ and $m_i-q_i$ are all $\gg N$. Approximate $Bq$ by an integral kernel vector within $o(N)$. This lifts to an integral vector within $o(N)$ of $q$: first use a fixed real right inverse of $B$ to correct the image and then round within a translate of the fixed lattice $\ker_{\mathbb Z} B$, possible by surjectivity. This gives a forbidden proper zero subword.

For $t=3$ write $\ker_{\mathbb Z}T_M=\mathbb Z g_M$. We have
$$
\|g_M\|\asymp N,\qquad [\mathbb Z^2:T_M\mathbb Z^3]=O(1). \tag{3}
$$
Indeed, a subsequence with $\|g_M\|=o(N)$ gives exactly the same covering-radius contradiction. The remaining assertions follow from the determinant formula. Orient $g_M$ so the images under $B$ of all nonzero nonnegative relations of $A_M$ are positive multiples of it. Opposite orientations or a zero image would contradict the property of $\ker B$ above.

### 2.1. Ruling out diffuse mass at the origin

If $\nu(\{0\})>0$, there are $\gg N$ terms of uniformly $o(M)$ norm outside the fixed list, with maximum individual-vector frequency $o(N)$, by the slow truncation of §1 and weak convergence to a mass at zero. By (3), take $\gg N$ of them in one coset modulo $T_M\mathbb Z^3$. Group into disjoint bundles of size the order of this coset, discarding a bounded remainder. Their sums $w_j$ lie in $T_M\mathbb Z^3$ and have norm $o(M)$.

We can and do choose the bundles with maximum sum multiplicity $o(N)$. Indeed a uniform random grouping gives probability $o(1)$ for any two specified bundles to have equal sums, by exposing all but one term. Thus some grouping has $o(N^2)$ equal pairs.

Take integral lifts $z_j$ of $-w_j$ under $T_M$, adjusting by multiples of $g_M$ to write
$$
z_j=\alpha_j g_M+e_j,\qquad
0\le\alpha_j<1,\quad e_j\perp g_M,\quad \|e_j\|=o(1).
$$
The last estimate is uniform by the singular-value bound. All subset sums of the $\alpha_j$ modulo one must avoid some fixed interval $[c,2c]$ with $0<c<1/4$. To see this, take the relation $q$ used above, with $Bq=\tau_M g_M$. Then $\tau_M\asymp1$: on nonnegative unit vectors the norm of the image under $B$ has a positive minimum. Choose $2c<\inf \tau_M/2$. If a subset has fractional phase $\alpha\in[c,2c]$, its summed lift adjusted by an integral multiple of $g_M$ is within $o(N)$ of $B((\alpha/\tau_M)q)$. Lift and round as before. The resulting integer counts are strictly between zero and the available counts on the fixed list, and cancel the selected bundles. This contradicts minimality.

But $\gg N$ phases lie in a common interval of length $<c/2$, by a fixed finite partition. Discard one if needed, sort them, and pair the bottom half with the top half in order. If the differences in the pairs sum to at least one, pick the lower phase in each pair and switch successively to the higher one. The sums traverse at least a full turn in steps $<c/2$, necessarily hitting $[c,2c]$ modulo one. Otherwise the sum of distances to a median is less than one, so $\gg N$ phases are within $O(1/N)$ of that median. Their integer lifts then differ from one another by bounded vectors by (3). There are only boundedly many possibilities for these differences, contradicting the maximum sum multiplicity $o(N)$. Thus $\nu=0$.

### 2.2. Using the rank-three quotient to bound the length

Since $\sum p_\ell=1$, choose the finite list above sufficiently large that $A_M$ has a real relation $q$ with
$$
q_i,\ m_i-q_i\gg N\quad(1\le i\le f),\qquad \sum q_i>(4+\eta/2)M^2.
$$
Here are details. First shrink the multiplicities by a fixed factor $1-\epsilon$ close enough to one, and truncate at a large fixed rank. The omitted total mass can be made arbitrarily small compared with $\epsilon$ and the two fixed positive frequencies of a pair of linearly independent limiting columns. Correct the residual sum on that pair; their two-column inverse has norm $O(1/M)$, so the count adjustments are $O(1)$ times the omitted mass times $N$. The choice of $\epsilon$ and then of the truncation gives the displayed bounds. Use the quotient construction for this enlarged fixed list, extracting again if needed.

Every such nonnegative relation is a nonnegative real combination of primitive positive circuits. This follows by successively subtracting a minimal-support positive relation until some coordinate vanishes. Each circuit has length at most $4M^2$: on a noncollinear triple it is the same-sign cofactor relation divided by a positive integer, and the sum of the absolute cofactors is the double area of the triangle. On a collinear pair the bound $2M$ follows by looking at a nonzero coordinate. Every primitive circuit has $B$-image a *positive integer* multiple of $g_M$. Thus $Bq=\tau_M g_M$ with
$$
\tau_M\ge\frac{\sum q_i}{4M^2}>1+\eta/8,\qquad \tau_M=O(1)
$$
by (3). Round $q/\tau_M$ within the integral fiber of $B$ over $g_M$ at bounded cost. Again this yields a forbidden proper zero subword, finishing the full-dimensional case.

## 3. Two-block counting for degenerate limits

Work in integer coordinates $(x,y)$ obtained by permuting axes or changing their signs. Split a minimal zero word into two blocks $A,B$ strictly separated by a linear functional through zero, positive on $A$, negative on $B$. Suppose $V=\sum_A v=(X,Y)$ with $X>0$, set $s=Y/X$, and define $z(v)=y-sx$.

For arbitrary orders the map
$$
(t,u)\longmapsto P_A(t)+P_B(u)\pmod{\mathbb Z V},
\quad 0\le t<|A|,\quad 0\le u<|B|
\tag{4}
$$
is injective. For a collision, add a period multiple on one side to obtain a relation of signed increments. Strict separation forces both differences to have the same strict sign unless both vanish. Reverse the comparison if needed. If one positive length is at least a full period, subtract both periods simultaneously; separation forbids mixed signs or just one zero difference. Repeating leaves both lengths positive and shorter than their periods, impossible by minimality, or both zero, which identifies the inputs.

If $a,b$ chosen prefix positions in the two blocks have $z$-coordinates lying in intervals of lengths $R_A,R_B$, respectively, (4) gives
$$
ab\le X(R_A+R_B)+\gcd(X,|Y|)\le X(R_A+R_B+1). \tag{5}
$$
Indeed, the determinant with $V$ is $Xz$ and takes values in multiples of the gcd, with exactly that many cosets modulo $\mathbb Z V$ at each possible value. One may bundle any disjoint subwords into single terms before applying this observation: a proper zero subword of the bundled word would expand to one of the original.

We use the following elementary ordering observations for real increments of sum zero. Prefix positions are counted once around the word, not counting the terminal repetition of the initial position.

* If the increments are in $[-H,H]$, choose signs against the running sum to keep the prefixes in that interval.
* If only $o(N)$ increments have magnitude above $\epsilon_M M$, where $\epsilon_M\to0$, then all but $o(N)$ prefixes can be placed in an interval of length $H+o(M)$ for $H=O(M)$ an upper bound on the absolute increments. Indeed, among the exceptional increments repeatedly merge opposite signs into their sum, never increasing the absolute bound. Afterward the merged exceptional increments have one sign. Order them and the small increments against the running sum; one side has maximum step at most $\epsilon_M M$. Expand the merged terms again, losing at most the number of exceptions in prefix positions.

### 3.1. A nonzero line limit

Suppose $\mu$ is supported on $y=s_0x$ with $|s_0|\le1$ and is not concentrated at the origin, permuting axes if necessary. Except for $o(N)$ terms we have $|y-s_0x|=o(M)$ uniformly. Call these the regular terms. There are $\gg N$ regular terms on each side with $|x|\ge c_0 M$ for some $c_0>0$, by zero mean. Bundle each exceptional term with a bounded number of unused regular terms of $x\ge c_0M$ to make its bundle strictly positive in $x$. Assign each remaining regular term with $x=0$ to the positive or negative side by the lexicographic sign of $(x,y)$, without merging. Assign all other terms by the sign of $x$. A sufficiently small tilt gives strict separation. All exceptional bundles are now in $A$, and $\gg N$ terms remain on each side.

The new slope satisfies $s=s_0+o(1)$ because $X\gg MN$ and the exceptional bundles contribute only $o(MN)$. Thus in $B$ all deviations $z$ are $o(M)$; in $A$ this holds except for the $o(N)$ bundles, each of deviation at most $(1+|s_0|+o(1))M\le (2+o(1))M$. The ordering observations and (5) yield
$$
(|A|-o(N))|B|\le (2+o(1))M X .
$$
Here $X\le M|B|$ and $X\le M(|A|+o(N))$, accounting for the original terms in bundles. It follows that both block sizes are at most $(2+o(1))M^2$, contradicting $|A|+|B|=N-o(N)$.

### 3.2. A one-dimensional ordering lemma

The following asymmetric estimate handles the case of mass concentrated at the origin.

**Lemma.** Let $0\le s\le1$ and $0\le u_j\le1$ for $1\le j\le b$. Suppose real increments $z_j$ sum to zero and
$$
-1+s u_j\le z_j\le 1+s u_j.
$$
There is an ordering with at least $\sum_j u_j-2$ prefix positions in some interval of length two.

**Proof.** If all positive steps are at most one, the usual greedy order suffices. Otherwise take all positive steps $p_i>1$ and write $P=\sum p_i$. List the magnitudes of the negative steps in any order. Take the longest initial segment of negatives with sum of magnitudes at most $P$. If necessary finish the sum to $P$ by a dummy magnitude $d>0$, strictly smaller than the next unused negative magnitude. All negative magnitudes, including the dummy if present, are at most one.

On a circle of circumference $P$, put one partition into intervals of lengths $p_i$ and a second partition into intervals of the selected negative magnitudes $q_j$, including the dummy. Choose an independent uniform relative rotation, ignoring ties of probability zero. Traverse the starts of all intervals in circular order, adding $p_i$ at a positive start and subtracting $q_j$ at a negative start. A consistent choice of state just after each step is
$$
\text{distance forward to the next positive start}
-\text{distance forward to the next negative start}.
$$
Indeed the corresponding next-start location advances by the step length on each side. All states are at most $1+s$, and those just after a positive step are nonnegative. At a negative step of magnitude $q_j$, the state is $D-q_j$ where $D$ is the remaining distance in a positive interval. It falls below $-1+s$ with probability at most
$$
\frac{\#\{i:p_i>1\}}{P}\,(q_j-1+s)_+\le (q_j-1+s)_+ .
$$
This follows by measuring the final part of each positive interval. For an actual negative step the last quantity is at most $s(1-u_j)\le1-u_j$. Charge at most one for the dummy. Some rotation therefore has at most $1+\sum_j(1-u_j)$ states outside the band $[-1+s,1+s]$.

It remains to put back the unused steps of magnitude at most one. A list of such steps between any two prescribed states in the band, with the correct total, can be ordered entirely in the band. Choose a step toward the midpoint whenever available; once only one sign is left the path is monotone. With no dummy, insert the unused zero-total list at any good state.

With a dummy, let $b_0$ be its endpoint. If $b_0$ is in the band then so is its starting point, and the unused real steps can replace it within the band. Otherwise take the consecutive run of out-of-band states ending at $b_0$, back to the last preceding good state $a_0$. Every step in this run is negative. Remove the run, including the dummy. To join $a_0$ to $b_0$ we have the removed real negatives and all unused real steps. The removed real negatives together with the first unused negative have total magnitude at least $a_0-b_0$, since that first unused magnitude exceeds $d$. Starting backwards from $b_0$, use as many of these as needed to enter the band, possible without jumping over it. This backwards piece uses at most the old run length in steps. Order all remaining steps between the two good endpoints inside the band. This does not increase the number of bad states. Rotating and translating the states gives the required ordinary prefix order; the stated two units of slack suffice. $\square$

### 3.3. All mass at zero

Suppose $\mu=\delta_0$. Choose $x$ to maximize the total absolute coordinate sum over the two axes. Split the word by its lexicographic sign, which gives strict linear separation. Interchange the two blocks and negate coordinates if necessary so $A$ is the larger block, and choose the transverse sign so $Y\ge0$, retaining the split. Then
$$
N/4\le X=\tfrac12\sum |x|=o(MN),\qquad 0\le s=Y/X\le1.
$$
The first inequality uses nonzero integer terms and the choice of axis, and $2Y\le\sum|y|\le\sum|x|$. Both blocks have all deviations bounded by $2M$. Applying the ordinary greedy order on each side in (5) shows $|A||B|\le(8M+1)X=o(N^2)$, so $|A|=N-o(N)$.

In $A$ all but $o(N)$ deviations are uniformly $o(M)$, so all but $o(N)$ prefix positions fit in width $2M+o(M)$ by the second ordering observation. In $B$ apply the lemma to deviations divided by $M$, with $u_j=-x_j/M$. At least $X/M-2$ prefix positions fit in width $2M$. Hence
$$
(N-o(N))(X/M-2)\le X(4M+o(M)+1).
$$
Since $X/M\to\infty$ this contradicts the assumed length. The cases exhaust all weak limits, proving the theorem. $\square$

