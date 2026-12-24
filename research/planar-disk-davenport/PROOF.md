# Eventual three-point extremality of the planar disk Davenport constant

Let $B_M^{(d)}=\{v\in\mathbb Z^d:\|v\|_2\le M\}$. A word over a set of vectors is a finite sequence with repetitions allowed. It is minimal zero-sum if it sums to zero but no nonempty proper subword does. Write $\mathsf D$ for the largest length of such a word, and $\mathsf D^{(k)}$ for the corresponding maximum with exactly $k$ distinct vectors.

**Theorem.** There is $M_0$ such that for every integer $M\ge M_0$, every longest minimal zero-sum word over $B_M^{(2)}$ has exactly three distinct vectors. In particular
$$
\mathsf D(B_M^{(2)})=\mathsf D^{(3)}(B_M^{(2)})\sim\frac{3\sqrt3}{2}M^2.
$$
After scaling by $1/M$ the three vectors approach a regular triangle on the unit circle, up to rotation, and their multiplicities are asymptotically equal.

This draft proves the eventual equality and the unrestricted asymptotic in dimension two of Girard and Plagne, *The Davenport constant of balls and boxes*, [Conjecture 2 in the 2025 preprint, p. 7](https://arxiv.org/pdf/2510.20412v1#page=7), [Conjecture 1 in the revised paper, p. 5](https://arxiv.org/pdf/2510.20412v2#page=5). It does not settle their assertion for every radius $M\ge\sqrt2$. Their [Theorems 1 and 2, pp. 3–4](https://arxiv.org/pdf/2510.20412v2#page=3) give the sharp three-point asymptotic and the unrestricted upper coefficient $5\pi/4$. We use their lower bound. Their separate [low-dimensional boxes paper](https://arxiv.org/abs/2610.16562) treats prescribed support in boxes. The [high-dimensional results of Kuhlmann, Oertel and Wengiel](https://arxiv.org/abs/2611.14140) concern a different growth regime.

The proof gives a higher-dimensional reduction. Write
$$
\Delta_d=\sqrt{(d+1)^{d+1}/d^d}.
$$

**Nondegenerate limit theorem.** Fix $d\ge2$. Suppose $M\to\infty$ and minimal zero-sum words over $B_M^{(d)}$ have lengths $N\ge(\Delta_d-o(1))M^d$. If the empirical probability measures of their vectors divided by $M$ converge to a measure not supported on any proper linear subspace, then eventually each word has $d+1$ distinguished vectors forming a positive circuit. The primitive word on those vectors has length at least $N$ plus the number of occurrences outside them. The scaled distinguished vectors approach a regular simplex on the unit sphere up to orthogonal transformations, and each occurs $(1/(d+1)+o(1))N$ times. In particular, if the words are longest possible they have no other vectors.

We will prove this reduction first, then exclude all degenerate limits for $d=2$. All arguments below allow passages to subsequences: to establish any asserted eventual property it suffices to find a further subsequence with the property from every infinite countersequence.

## 1. Diffuse tags and the prefix lattice

In this section one can replace the Euclidean unit ball by any compact body $K\subset\mathbb R^d$ containing zero. Write
$$
L(K)=\max_{x_1,\ldots,x_d\in K}|\det(x_1,\ldots,x_d)|.
$$
Suppose the words have letters in $MK\cap\mathbb Z^d$, lengths $N\asymp M^d$ and full-dimensional weak limit $\mu$ as above. Its mean is zero. List actual distinct letters in order of decreasing relative frequencies, breaking ties arbitrarily, and pass to a subsequence so each fixed rank $i$ has limiting frequency $p_i$ and limiting scaled location $z_i$ (pad by zeros). The measure
$$
\nu=\mu-\sum_i p_i\delta_{z_i}
$$
is nonnegative by convergence for each fixed truncation. We claim that
$$
\nu\ne0 \quad\Longrightarrow\quad \limsup N/M^d\le L(K). \tag{1}
$$
In particular this excludes even a diffuse part concentrated at the origin for the nondegenerate limit theorem, since $L(B_1)=1<\Delta_d$ for the real unit ball.

Suppose $\nu\ne0$. Removing the first $r_M$ actual types with $r_M\to\infty$ sufficiently slowly, the remaining empirical measure, with denominator still $N$, converges to $\nu$ by diagonal selection. No actual letter has multiplicity above $N/(r_M+1)$ there. Choose $u\in\operatorname{supp}\nu$. If $u\ne0$, complete $u$ to a basis with $v_1,\ldots,v_{d-1}$ from $\operatorname{supp}\mu$. If $u=0$, take a basis $v_1,\ldots,v_d$ from $\operatorname{supp}\mu$. Consider disjoint small neighborhoods of radius at most $\delta$ around these points, with boundaries of zero mass. For sufficiently small fixed $\rho>0$ choose $d$ disjoint tag lists of $\lfloor\rho N\rfloor$ occurrences each from the remainder near $u$, and one list of this size from the whole word near each $v_i$.

Pair each $v_i$-list bijectively with its own tag list. Sum each pair into one letter; the remaining tag list, if any, stays unpaired. This preserves minimality, since any proper zero subword expands to one originally. Choose the pairings so each resulting list has maximum letter multiplicity $o(N)$. Indeed, with uniform random bijections any two distinct positions in one paired list agree with probability $o(1)$: after exposing one tag, at most $o(N)$ choices of the other give the required difference. The expected total number of equal pairs within the lists is $o(N^2)$, which suffices.

These $d$ resulting lists are blocks $1,\ldots,d$. The unselected occurrences form block $0$. Denote their sizes by $n_j$, total vectors by $V_j$, scaled means by $b_j=V_j/(Mn_j)$ and total new length by $N'=\sum n_j\ge(1-d\rho)N$. For fixed small parameters all block sizes are comparable to $N$. The vectors $b_1,\ldots,b_d$ are within $2\delta$ of the independent reference vectors
$$
(u+v_1,\ldots,u+v_{d-1},u)\quad\text{or}\quad(v_1,\ldots,v_d),
$$
whose determinant has absolute value at most $L(K)$ by column subtraction. We have $b_0=O(\rho)$ since $\sum V_j=0$. Hence
$$
|\det(b_1-b_0,\ldots,b_d-b_0)|\le L(K)+O(\delta+\rho).
$$

Order each block independently and uniformly at random. Extend periodically in both directions and let $P_j(t)$ be the prefix sums, so $P_j(0)=0$ and $P_j(t+n_j)=P_j(t)+V_j$. Consider
$$
(t_0,\ldots,t_d)\longmapsto\sum_{j=0}^d P_j(t_j)
    \pmod{\mathbb ZV_1+\cdots+\mathbb ZV_d},\qquad 0\le t_j<n_j. \tag{2}
$$
The expected fraction of inputs colliding with any other input tends to zero, as follows.

Fix an input. Given a collision, add integral periods to the other input until the prefix sums agree in $\mathbb Z^d$. Let $h_j$ be the resulting differences of indices from the fixed input. Subtract the largest of the floors $\lfloor h_j/n_j\rfloor$ in periods from every block; the signed increments still sum to zero. If all floors had been equal, the remaining differences are in $[0,n_j)$, impossible by minimality and distinctness. Otherwise the differences include a negative and a nonnegative entry. Uniformly for large $M$,
$$
\Big\|\sum h_j b_j\Big\|\ge c\max |h_j|
\qquad\text{when }\min h_j\le0\le\max h_j
$$
for some $c>0$ depending on the fixed parameters. Indeed, normalize $\max|h_j|=1$ and use compactness: every limiting matrix has rank $d$ with a strictly positive kernel relation unique up to scaling.

For fixed small $\epsilon>0$, except with probability $O_\epsilon(e^{-c_\epsilon T})$, all signed increments from these positions with lengths $T\le l\le n_j$ differ after scaling by $1/M$ from the signed means by at most $\epsilon l$. This is the bounded sampling-without-replacement Hoeffding inequality in each coordinate and direction, summed over lengths. Longer increments split into whole periods with no error and a remainder. Every signed increment therefore has error at most $\epsilon |h_j|+O(T)$. Choosing $\epsilon<c/(2(d+1))$ forces $\max|h_j|=O(T)$.

For fixed $T$ any nonzero relation of these bounded lengths must use at least one of the tagged blocks: a nonempty increment from block $0$ alone cannot be zero by minimality. For each of the finitely many candidate difference vectors, expose all letters of the increments but one in a tagged block. Its required value is determined, and its conditional probability is $o(1)$ by that block's maximum multiplicity and sampling without replacement. Letting $M\to\infty$ and then $T\to\infty$ proves the collision assertion uniformly in the initial input.

Consequently for some orders
$$
(1-o(1))\prod_{j=0}^d n_j\le |\det(V_1,\ldots,V_d)|.
$$
Since $b_0=-\sum_{j=1}^d(n_j/n_0)b_j$, this is equivalent to
$$
(1-o(1))N'/M^d\le|\det(b_1-b_0,\ldots,b_d-b_0)|.
$$
Taking $\delta,\rho$ arbitrarily small in that order proves (1).

## 2. Saturation of the circuit bound

Return to the Euclidean ball with the hypotheses of the nondegenerate limit theorem. We have $N=O_d(M^d)$ by the box bound of [Plagne and Tringali, Theorem 5](https://www.impan.pl/shop/en/publication/transaction/download/product/91022#page=6), or directly by the Steinitz lemma and distinct partial sums. By (1), $\sum p_i=1$.

A positive circuit is a minimal-support nonzero nonnegative real relation among columns. Its kernel on this support is one-dimensional (otherwise perturb and drop a coordinate); for integral columns we take the primitive integral generator $c$. Write $|c|_1$ for its length. Every nonnegative relation decomposes as a nonnegative real linear combination of these circuits, by successive subtraction until a coordinate vanishes. For columns in $B_M^{(d)}$,
$$
|c|_1\le\Delta_d M^d \tag{3}
$$
for large $M$. Indeed, a circuit of rank $k<d$ has length $O_d(M^k)$ by selecting $k$ independent coordinate rows and taking signed maximal minors. In full rank the $d+1$ signed minors all have the same strict sign. The primitive length is their absolute sum divided by their gcd, hence at most the augmented determinant in absolute value, with last row all ones. For scaled columns $u_i$ append $1/\sqrt d$ instead of $1$ to each column and apply Hadamard's inequality. This gives the bound $\Delta_d$ for the scaled augmented determinant, with equality only if $\|u_i\|=1$ and $u_i\cdot u_j=-1/d$ for distinct $i,j$.

There is a fixed finite set $I$ of positive-frequency ranks whose limit locations positively span $\mathbb R^d$: no closed halfspace through zero contains all the $z_i$ of positive frequency by full rank and zero mean, so use compactness of the unit sphere. Their actual columns also positively span for all sufficiently large $M$. We may enlarge $I$ to any fixed finite set of positive-frequency ranks. Write $a_i$ for the actual vector and $m_i$ for its multiplicity.

For any $\epsilon>0$ there is a fixed finite list $F\supset I$ of positive-frequency ranks on which the matrix $A_M=(a_i)_{i\in F}$ has a real relation $q$ with
$$
q_i,\ m_i-q_i\gg N\quad(i\in F),\qquad q_i\ge m_i/2\quad(i\in I),\qquad
\sum_{i\in F} q_i>(\Delta_d-\epsilon)M^d. \tag{4}
$$
Indeed first shrink all counts by a fixed factor $1-\gamma$ close to one. Truncate at a sufficiently large fixed rank, retaining $I$. If there are only finitely many positive frequencies, use them all. Correct the residual sum on $d$ fixed columns of $I$ with independent limits. Their inverse has norm $O(1/M)$, so the count adjustments are $O(N)$ times the omitted mass. Choose this mass small compared to $\gamma$, the fixed anchor frequencies and $\epsilon$, using $N=O_d(M^d)$. This proves (4), with constants possibly depending on the finite list.

### 2.1. Integral relations on a fixed list

Pass to a further subsequence where for each fixed $a\in\mathbb Z^F$ the assertion $A_M a=0$ is eventually constant. The subgroup of eventual relations is saturated, and all its elements are relations simultaneously for large $M$ by finite generation. In a basis of the free quotient we have
$$
A_M=T_M B,\qquad B:\mathbb Z^F\twoheadrightarrow\mathbb Z^t,\quad
T_M:\mathbb Z^t\longrightarrow\mathbb Z^d.
$$
Here $B$ is fixed, $T_M$ has entries $O(M)$ by a fixed integral right inverse for $B$, and $\ker_{\mathbb Z}T_M$ has no nonzero vector of bounded size for large $M$. There is no nonzero nonnegative vector in $\ker_{\mathbb R} B$: by rationality this would give a fixed nonnegative integral relation, a forbidden proper zero subword as all multiplicities in $F$ tend to infinity. Thus (4) gives $t\ge d+1$.

The lattice $\ker_{\mathbb Z} T_M$ has covolume $O(M^d)$ in its span. Indeed, its covolume equals that of the saturated row lattice of $T_M$, at most the product of the row lengths. For the equality, take the exterior product of a basis of the saturated row lattice and its orthogonal complementary product; the latter is, up to sign, the exterior product of a basis of the integral kernel. Both are primitive by saturation and have equal norm.

If $t-d\ge2$, Minkowski's second theorem gives product of successive minima $O(M^d)$. The first tends to infinity, so the last is $o(M^d)$. Thus the covering radius in the kernel span is $o(N)$ by rounding in a sublattice generated by independent short vectors. Approximate $Bq$ by an integral kernel vector within $o(N)$. This lifts to an integral vector within $o(N)$ of $q$: correct its image by a fixed real right inverse of $B$, then round inside a translate of the fixed lattice $\ker_{\mathbb Z}B$, possible by surjectivity. By (4) we obtain a forbidden nonempty proper zero subword.

Hence $t=d+1$, and $\ker_{\mathbb Z}T_M=\mathbb Zg_M$ with $\|g_M\|\asymp N$; any subsequence with $\|g_M\|=o(N)$ gives the same rounding contradiction. All nonzero nonnegative relations of $A_M$ have $B$-images on one open ray by the property of $\ker B$. Orient $g_M$ that way. Every primitive positive circuit $c$ on $F$ satisfies $Bc=k(c)g_M$ for a positive integer $k(c)$, and
$$
Bq=\tau_M g_M,\qquad \tau_M=O(1),\qquad \limsup\tau_M\le1. \tag{5}
$$
Indeed, if $\tau_M\ge1+\delta$ on a subsequence for some fixed $\delta>0$, round $q/\tau_M$ within the integral fiber of $B$ over $g_M$ at bounded cost. This again produces a forbidden proper zero subword by (4).

### 2.2. Reserving a circuit

For each fixed $I$ as above, **every** primitive positive circuit on $I$ has length $(\Delta_d+o(1))M^d$, uniformly over the choices. Moreover on a sufficiently large fixed list and an extracted subsequence, all their images are $g_M$ itself.

To see this, choose a fixed $0<\kappa<1$ so small that $\kappa\Delta_d M^d\le m_i/2$ for every $i\in I$ for all large $M$. This uses only $I$ and the lower bound on $N$, not $\epsilon$ or the enlarged list. Form (4) and the quotient above. For **any** primitive positive circuit $c$ on $I$, the real vector $q-\kappa c$ is a nonnegative relation by (3) and (4). Decompose it into positive circuits. Each circuit has image at least one unit of $g_M$ and length at most $\Delta_d M^d$, so
$$
\tau_M\ \ge\ \kappa k(c)+\frac{\sum q_i-\kappa |c|_1}{\Delta_d M^d}
\ >\ 1-\frac{\epsilon}{\Delta_d}
      +\kappa\left(k(c)-\frac{|c|_1}{\Delta_d M^d}\right). \tag{6}
$$
This reservation and decomposition take place only in the real cone: no partial integral circuit is being selected from the word. The only prohibited subword required by the argument is the integral rounding of the full scaled relation in (5), which lies strictly within the available multiplicities.

For $\epsilon<\kappa\Delta_d/2$, (5)–(6) force $k(c)=1$ simultaneously for all these circuits for large $M$ on the extracted subsequence. If along any subsequence some such circuit had length at most $(\Delta_d-\delta)M^d$ with $\delta>0$ fixed, first choose $\epsilon<\kappa\delta/2$, then extract the quotient on that subsequence. This again contradicts (5)–(6), proving the length assertion independently of the quotient chosen.

### 2.3. Identifying the frequent vectors

Take a circuit on the fixed spanning list $I$, passing to a subsequence with fixed support. By (3) and the length assertion, it uses $d+1$ columns, say $a_0,\ldots,a_d$, whose scaled limits $u_0,\ldots,u_d$ are a unit regular simplex. Its signed maximal minors have gcd one for all large $M$, since otherwise its length is at most $\Delta_d M^d/2$. Consequently these columns generate $\mathbb Z^d$ by Smith normal form. Its primitive relation $c$ has
$$
c_i/M^d\longrightarrow \Delta_d/(d+1)
$$
on the support by symmetry of the limiting simplex and convergence of the cofactors.

There cannot be another positive-frequency rank $j$. Add it to $I$. For every large $M$, $-a_j$ is in the positive cone of at most $d$ of the simplex columns (subtract a multiple of their positive relation until some coefficient vanishes, and use independence of proper subsets). This gives a second positive circuit containing $a_j$. Pass to a subsequence with fixed support. By the length assertion, this circuit replaces exactly one column $a_i$ and again has the same limiting coefficients after scaling. Choose the simultaneous quotient in §2.2 for this enlarged $I$. Both circuits have image $g_M$. Subtract their images, divide by $M^d$ and take limits: the $i$ and $j$ columns of the fixed $B$ coincide. Thus $a_i=a_j$ for large $M$, impossible for distinct actual types.

We have therefore identified all the positive frequencies. Their sum is one and their barycenter is zero, so each is $1/(d+1)$. In particular the remaining number of occurrences is $o(N)$.

## 3. Rare tails cannot improve the simplex circuit

Let $A=(a_0,\ldots,a_d)$, and let $m$ be its vector of actual multiplicities. We have $N=(\Delta_d+o(1))M^d$: otherwise along a subsequence all $m_i$ strictly exceed $c_i$, giving a proper zero subword. Thus $m=c+o(N)$ coordinatewise. Write $w_1,\ldots,w_s$ for the remaining letters, with $s=o(N)$.

For each tail letter choose an integral lift $Az_j=-w_j$, possible because the simplex columns generate $\mathbb Z^d$. Adjust by integer multiples of $c$ to write
$$
z_j=\alpha_j c+e_j,\qquad -1/2\le\alpha_j<1/2,\qquad e_j\perp c,\qquad
\|e_j\|=O(1).
$$
The last estimate is uniform: the nonzero singular values of $A$ are comparable to $M$, since the scaled columns approach a full-rank simplex.

Every subset sum of the $\alpha_j$ is at distance $o(1)$ from an integer, uniformly in the subset. Otherwise a fractional part lies in $[\delta,1-\delta]$ for fixed $\delta>0$ along a subsequence. Adjust the sum of those lifts by an integer multiple of $c$. The resulting integral vector equals the fractional part times $c$ plus $O(s)=o(N)$ in each coordinate, hence lies strictly between $0$ and $m$ in every coordinate. Together with the selected tail letters it gives a forbidden proper zero subword. Consequently $\sum_j|\alpha_j|=o(1)$: the single phases tend to zero uniformly, and if either their positive or negative parts had total bounded below, successive addition of just that sign would cross a small fixed threshold in vanishing steps, contradicting the subset assertion.

It follows that $\sum_j z_j=o(N)$. Since $A(m-\sum_j z_j)=0$ and the primitive kernel generator is $c$, necessarily
$$
m=c+\sum_{j=1}^s z_j . \tag{7}
$$
In addition every $z_j$ has a negative coordinate. Indeed $\|z_j\|=o(N)$ uniformly, so a nonnegative lift would give a proper zero subword with that one tail letter.

We claim $\sum_{i=0}^d(z_j)_i\le-2$ for every $j$ for all large $M$. Suppose instead that offending lifts exist along a subsequence. Since $z_j=\alpha_j c+O(1)$ with all $c_i\asymp N$, the negative coordinate and the lower bound $-1$ on the coordinate sum force $\alpha_j N=O(1)$ in absolute value. Pass to a constant integral lift $z$. The limiting simplex satisfies
$$
1\ge\Big\|\sum_i z_i u_i\Big\|^2
  =\frac1d\sum_{i<k}(z_i-z_k)^2.
$$
The largest and smallest entries therefore differ by at most one: a difference of at least two contributes at least four, and each other entry contributes at least two from its two differences with these extremes. As some entry is negative, all entries are nonpositive. Their sum is at least $-1$, so $z$ is a negative unit coordinate, making that tail letter equal to an anchor. This contradicts its definition.

Summing (7) now gives
$$
N=|c|_1+\sum_{j=1}^s\left(1+\sum_{i=0}^d(z_j)_i\right)\le |c|_1-s .
$$
The primitive positive circuit is itself minimal zero-sum. This proves the nondegenerate limit theorem, including the assertion for all extremizers rather than just existence.

## 4. Prefix pairs in dimension two

For the rest of the proof $d=2$. Take any sequence of longest words. It has $N\asymp M^2$ with $\liminf N/M^2\ge 3\sqrt3/2$ by Girard and Plagne. No letter is zero. Pass to a weak limit $\mu$ of the scaled empirical measures. It remains to rule out limits supported on a line.

If two nonempty blocks $A,B$ are strictly separated by a linear functional through zero, positive on $A$ and negative on $B$, write $V=\sum_A v=-\sum_B v$, $X=\|V\|>0$ and $z(v)=\det(V,v)/X$. For arbitrary orders, the prefix map
$$
(t,u)\longmapsto P_A(t)+P_B(u)\pmod{\mathbb ZV},\qquad 0\le t<|A|,\quad 0\le u<|B|
$$
is injective. For a collision, add a period multiple on one side to get a relation of signed increments. Strict separation forces both differences to have the same strict sign unless both vanish. Reverse the comparison if necessary. Subtract common periods until at least one difference is shorter than one period and both are nonnegative. If either is still a full period or more, subtract both periods once more, contradicting separation. The remaining positive shorter increments would give a nonempty proper zero subword, and zero differences identify the inputs.

If $a,b$ chosen prefix positions have respective $z$-coordinates in intervals of lengths $R_A,R_B$, then
$$
ab\le X(R_A+R_B)+\gcd(|V_1|,|V_2|)\le X(R_A+R_B+1). \tag{8}
$$
Indeed, the determinant with $V$ is $Xz$ and takes values in multiples of the gcd, with exactly that many cosets modulo $\mathbb ZV$ at each possible value. One may bundle any disjoint subwords into single letters before applying this observation, since minimality is preserved.

We use two observations for real increments with sum zero, counting prefix positions once around the word. If all increments are in $[-H,H]$, choose signs against the running sum to keep the prefixes in that interval. If all but $o(N)$ increments have magnitude uniformly $o(M)$ and $H=O(M)$, then all but $o(N)$ prefixes can be placed in an interval of length $H+o(M)$. Indeed, among the exceptional increments repeatedly merge opposite signs into their sum, never increasing the absolute bound. Afterward the merged exceptional increments have one sign. Order them and the small increments against the running sum; one side has maximum step $o(M)$. Expand the merged terms again, losing at most the number of exceptions in prefix positions.

If $\mu$ is supported on a line and is not concentrated at the origin, take a unit coordinate $x$ along this line. All but $o(N)$ letters are uniformly within $o(M)$ of the line; call those letters regular. There are $\gg N$ regular letters on each side with $|x|\ge c_0 M$ for some $c_0>0$, by zero mean. Bundle each exceptional letter with a bounded number of unused regular letters of $x\ge c_0 M$ to make its bundle strictly positive in $x$. Assign by the sign of $x$, breaking zero ties by a sufficiently small tilt to give strict separation. All exceptional bundles are now in $A$, and $\gg N$ letters remain on each side.

Since $X\gg MN$ and the total transverse error is $o(MN)$, the direction of $V$ differs by $o(1)$ from the positive line direction. Thus in $B$ all deviations $z$ are $o(M)$; in $A$ this holds except for the $o(N)$ bundles, each of deviation at most $(1+o(1))M$. By (8) and the observations,
$$
(|A|-o(N))|B|\le (1+o(1))MX.
$$
Here $X\le M|B|$ and $X\le M(|A|+o(N))$, accounting for the original letters in bundles. It follows that both block sizes are at most $(1+o(1))M^2$, contradicting the lower bound on $N=|A|+|B|+o(N)$.

## 5. A weighted circle ordering

**Lemma.** Let $u_j\ge0$, $u_j^2+z_j^2\le1$ and $\sum_{j=1}^b z_j=0$. Some ordering of the $z_j$ has at least $\sum_j u_j-4$ prefix positions in an interval of length $1.58$.

**Proof.** Put $h=0.79$, $c=2h-1=0.58$ and $J=[-h,h]$. Steps of magnitude greater than $c$ are large. We use repeatedly the following elementary fact: if positive steps are at most $c$ and negative magnitudes at most one, a list can be ordered between any two prescribed states in $J$ with the correct total, staying in $J$. At a state at most $h-c=1-h$ choose a positive step; above this threshold choose a negative step. Once only one sign is left the path is monotone. Zero steps can be inserted freely.

Negate the increments if necessary so the total $P$ of the large positives is at most the sum of magnitudes of the large negatives. If $P=0$, the elementary fact suffices. Otherwise take all the large positives, denoted $p_i$, and an initial segment of the large negative magnitudes, in any list order, up to a total at most $P$. If necessary finish the total to $P$ by a dummy magnitude $d_0>0$, strictly smaller than the next unused large negative magnitude $q_*$. Denote the selected negative magnitudes including any dummy by $q_j$.

On a circle of circumference $P$, put one partition into intervals of lengths $p_i$ and another into intervals of lengths $q_j$. Rotate the latter uniformly at random relative to the former; ties have probability zero. Traverse the starts of all intervals in circular order, adding $p_i$ at a positive start and subtracting $q_j$ at a negative start. A consistent choice of state just after each step is
$$
\text{distance forward to the next positive start}
-\text{distance forward to the next negative start}.
$$
Indeed, the next-start location on the corresponding side advances by that step length. Interpreting distances cyclically includes the case of only one interval of a given sign.

After an actual positive step $p$ the state is $p-D_q$, where $D_q$ is the remaining distance in a negative interval. This state is at least $c-1>-h$, and the probability it exceeds $h$ is at most
$$
\frac{\#\{q_j\}}{P}(p-h)_+
\le (1/c+1/P)(p-h)_+ .
$$
This follows by measuring the final part of each negative interval, allowing for one short dummy. After a real negative step of magnitude $q$ the state is $D_p-q\le 1-c<h$, with probability at most $(q-h)_+/c$ of lying below $-h$. For each actual step of magnitude $t$ with corresponding weight $u$,
$$
(t-h)_+/c\le1-u,
$$
because for $t>h$ the left side is at most $0.21/0.58<1-\sqrt{1-0.79^2}$. The extra terms from $1/P$ sum to at most one, since $\sum p_i=P$. Charging one more for the dummy, some rotation has at most $2+\sum_{j=1}^b(1-u_j)$ states outside $J$.

With no dummy, insert the unused zero-total list by the elementary fact at any good state. Such a state exists: after positive steps states cannot be below $J$, after negative steps they cannot be above it, and no step of magnitude at most one can jump across $J$.

With a dummy, let $a$ be its starting state and $b_0=a-d_0$ its endpoint. The distance formula gives $0\le a\le1$. All unselected positives are at most $c$. The following repairs insert the real unused steps in place of the dummy at a cost of at most one additional bad state.

* If $a,b_0\in J$, use the elementary fact directly.
* If $a>h$ and $b_0\in J$, first use $-q_*$ to reach a state in $J$ (since $c<q_*\le1$), then use the elementary fact to end at $b_0$.
* If $b_0>h$, then $a>h$ and the next circular step is a real negative $-q$: the distance to the next negative start is shorter, and the same dummy cannot recur before a positive start. The state $b_0-q$ is in $J$. Replace the dummy and that next step jointly: first use $-q_*$ from $a$, then order all remaining unused steps together with $-q$ by the elementary fact to end at $b_0-q$.
* If $b_0<-h$, then $0\le a<1-h$ and the next step is a large positive $p$. The state $b_0+p$ is in $J$. Replace the dummy and this step jointly: first use $-q_*$ and then $p$. The intermediate state may be bad, but $a-q_*+p$ lies in $J$ since $c<p,q_*\le1$ and $0\le a<0.21$. Order the remaining unused steps by the elementary fact to end at $b_0+p$.

In every repair the total matches by the zero-sum identity. Rotating and translating the states gives ordinary prefix positions in a translate of $J$, with the stated slack. $\square$

## 6. The limit concentrated at the origin

Suppose $\mu=\delta_0$. Among all subsets of occurrences take one with sum $V$ of maximum Euclidean norm $X$. Call it $A$, with complement $B$; replace it by the complement and negate $V$ if needed so $|A|\ge |B|$. Maximality on removing or adding a letter shows strict separation by $x(v)=V\cdot v/X$: for example removal from $A$ gives $2V\cdot v\ge\|v\|^2>0$. Moreover
$$
N/4\le X=o(MN).
$$
Indeed one of the two integer coordinates has total absolute value at least $N/2$ since no letter is zero. Its positive side has sum at least $N/4$. The upper estimate follows from the limiting point mass.

Both blocks have $|z|\le M$, where $z(v)=\det(V,v)/X$. Applying the ordinary greedy order on each side in (8) shows $|A||B|\le(4M+1)X=o(N^2)$, so $|A|=N-o(N)$. In $A$ all but $o(N)$ deviations are uniformly $o(M)$ and therefore all but $o(N)$ prefixes fit in width $M+o(M)$ by §4. In $B$ apply §5 to deviations divided by $M$, with $u_j=-x(v_j)/M$. These data satisfy the unit disk constraint because the two coordinates are orthonormal, and $\sum_B u_j=X/M$. Thus at least $X/M-4$ prefixes fit in width $1.58M$. From (8),
$$
(N-o(N))(X/M-4)\le X(2.58M+o(M)+1).
$$
Since $X/M\to\infty$, this gives $\limsup N/M^2\le2.58<3\sqrt3/2$, a contradiction.

All degenerate limits have now been excluded in the plane, completing the proof. In dimensions $d\ge3$, §§1–3 still apply without change, but this argument does **not** exclude degenerate limits there. $\square$
