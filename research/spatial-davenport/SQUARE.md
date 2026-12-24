# Eventual exactness and uniqueness for the planar square Davenport constant

Research draft; not externally reviewed.

Let $Q_M=[-M,M]^2\cap\mathbb Z^2$, and write $q(M)$ for the smallest prime not dividing $M$. A word is minimal zero-sum if it sums to zero but no nonempty proper subword does. Occurrences may repeat.

**Theorem.** For all sufficiently large integers $M$, the maximum length of a minimal zero-sum word over $Q_M$ is
$$
\mathsf D(Q_M)=4M^2-q(M).
$$
Up to signed coordinate permutations and reordering of occurrences there is just one maximizing word. Its letters and multiplicities are
$$
\begin{array}{c|c}
(M,M)&q(M)(M-1)+M\\
(-M,M-1)&2M^2-Mq(M)\\
(M-q(M),-M)&2M^2-M .
\end{array}
$$

This is the eventual form of [Girard and Plagne, 2025, Conjecture 1, pp. 5–6](https://arxiv.org/pdf/2510.20412v1#page=5), restated in [*The Davenport constant of low-dimensional boxes*, Conjecture 1, p. 3](https://arxiv.org/pdf/2610.16562#page=3). It gives neither an effective threshold nor the assertion for every $M\ge2$. The answer and uniqueness **with exactly three distinct letters** are already their [2025 Theorem 3](https://arxiv.org/pdf/2510.20412v1#page=5), [later Theorem 1](https://arxiv.org/pdf/2610.16562#page=3); we use that result and $q(M)=O(\log M)$. The point of this note is to remove the support restriction. Related special cases include AFTD's reports for [four](https://rainwangphy.github.io/aftd-platform/blog/2026-12-08-op-197/) and [five](https://rainwangphy.github.io/aftd-platform/blog/2026-12-09-op-197-3/) distinct vectors.

The companion results used below are the [fixed-dimensional Davenport limit](FIXED-DIMENSION.md), the [weighted determinant theorem](WEIGHTED.md) with its degenerate refinement, the [subset-sum reservoir reduction](RESERVOIR.md), and the fixed-list circuit argument of the [planar disk paper](../planar-disk-davenport/PROOF.md). We specify the inputs as they occur.

## 1. Possible limits

Take longest words with $M\to\infty$ and lengths $N$. By the fixed-dimensional limit theorem for the square and the known lower bound,
$$
4M^2-O(\log M)\le N=(4+o(1))M^2.
$$
No letter is zero. We can pass to subsequences throughout: an infinite countersequence would admit the same extractions. Let $\mu$ be a weak limit of the empirical distributions after scaling by $1/M$.

Apply the weighted theorem to $[-1,1]^2\times\{1\}$ with weights $M$. If $\mu=\delta_0$, the inside determinant of (2) there is one and the outside determinant is two, impossible. If the limit spans a line, that line must be a diagonal: the inside determinant is the length of the central chord and the outside determinant is the maximum absolute transverse projection, bounded by $2\sqrt2$ and $\sqrt2$, respectively. Both bounds must be attained. We first rule out a limit spanning the plane.

## 2. A spanning limit would cost a linear deficit

For a spanning limit the diffuse case of §2 of the weighted proof gives $N/M^2\le2+o(1)$, impossible. Thus, ranking the actual letters by multiplicity and taking diagonal limits, the positive limiting frequencies sum to one. Fix any finite list $I$ of positive-frequency ranks whose limit locations positively span; it exists by compactness, zero mean and full rank. Write $a_i$ for the letters in this list.

### 2.1. Exact affine coordinates of frequent letters

We record precisely the input from §§2.1–2.2 of *Eventual three-point extremality of the planar disk Davenport constant*, with the square coefficient four replacing the disk coefficient there. Every primitive positive circuit on $I$ has length $(4+o(1))M^2$. After extraction the columns satisfy $a_i=T_M b_i$ with $b_i\in\mathbb Z^3$ fixed and $T_M$ an integral rank-two matrix. Moreover every such circuit $c$ has the **same** image $\sum c_i b_i=g_M$, a primitive generator of $\ker_{\mathbb Z}T_M$.

For clarity, these inputs require only that the maximal circuit bound is $4M^2$, which follows by the augmented determinant in the square (and $O(M)$ for smaller rank). Enlarge $I$ to a fixed finite list on which a positive real relation $q$ of length at least $(4-\epsilon)M^2$ has count margins $\gg N$ and $q_i\ge m_i/2$ on $I$, by shrinking, truncating and correcting on two independent anchors. The fixed quotient by persistent relations has rank three by the cited kernel-lattice argument, and the image of $q$ is $\tau_M g_M$ with $\limsup\tau_M\le1$ by integral-fiber rounding. Choose $\kappa>0$ depending only on $I$ with $\kappa4M^2\le m_i/2$ on $I$. If $c$ has image $k(c)g_M$ then decomposition of $q-\kappa c$ into positive circuits gives
$$
\tau_M\ge1-\epsilon/4+\kappa\left(k(c)-|c|_1/(4M^2)\right).
$$
The positive integers $k(c)$ thus all equal one on a common extracted quotient for small fixed $\epsilon$, and taking $\epsilon$ arbitrarily small proves the length assertion for every circuit on $I$.

Choose a circuit, passing to fixed support. It uses three letters, its minor gcd is one, and its limit triangle has double area four. The $3\times3$ matrix $B_*$ of the three corresponding $b_i$ is unimodular. Indeed the three actual letters generate $\mathbb Z^2$ by the minor gcd, so $T_M$ is surjective and its signed cofactor vector is $\pm g_M$. For any $2\times3$ matrix $T$ and $3\times3$ matrix $B$, the signed cofactor vector of $TB$ is $\operatorname{adj}(B)$ times that of $T$, by minors. Consequently $B_* c=\pm\det(B_*)g_M$ on the circuit, forcing $|\det(B_*)|=1$.

Every fixed relation $\sum_{i\in I}k_i b_i=0$ has $\sum k_i=0$. To see this, there is a positive actual real relation on $I$ of total one with all entries bounded below by a fixed positive number, by perturbing a strictly positive limiting relation on two independent anchors. Add a sufficiently small fixed multiple of $k$ so both relations remain positive. They have the same image, so their decompositions into circuits on $I$ have equal sums of multipliers, by the common-image property. Their lengths therefore have ratio tending to one by the uniform circuit length assertion. This gives $\sum k_i=0$.

Thus in the basis $B_*$ every $b_i$ has fixed **integer affine** coordinates (coordinates summing to one). Different ranks have different coordinates since equal ones would give equal actual letters. Every maximal triangle in the unit square $[-1,1]^2$ consists of two adjacent corners and a point of the opposite side. Indeed the vertices are on the boundary by linear maximization. If some vertex lies inside a side then the opposite edge must be parallel to that side by maximization along it, so both edge length and altitude must be two. If all vertices are corners the assertion is immediate.

In these coordinates the only integer affine combinations of a maximal triangle that remain in the square are its three vertices and, only for a corner triangle, the fourth corner. In fact the coefficient of the opposite-side vertex is zero or one by the vertical coordinate, and shifts along the base are in units of two. This proves $|I|\le4$; enlarging $I$ proves it for the entire positive-frequency support. Take this entire list. If it has three letters the opposite-side vertex is strictly inside the side in the limit, since zero has strictly positive barycentric coordinates. If it has four, the integer affine identity gives an **exact parallelogram** for the actual letters.

### 2.2. The remaining occurrences cannot increase the circuit length

Use the three circuit letters as a matrix $A$, with primitive circuit $c$ and length $F=|c|_1=(4+o(1))M^2$. Let $B$ be the matrix of the three or four fixed affine coordinate columns just obtained, including the three unit vectors. Write $m$ for the frequent letter counts and $w_j$ for the $o(N)$ other occurrences. Then $Bm=c+o(N)$: the coordinate sums differ by $o(N)$ and $A Bm=-\sum_j w_j=o(MN)$, while the limiting triangle is affinely independent.

Lift each $w_j$ integrally as $Az_j=w_j$, possible by the gcd, adjusting by multiples of $c$ to have
$$
z_j=\alpha_j c+e_j,\qquad -1/2\le\alpha_j<1/2,\quad e_j\perp c,\quad \|e_j\|=O(1).
$$
The norm bound follows from the limiting full rank of $A/M$. Every subset sum of phases is uniformly $o(1)$ from an integer. Otherwise for some subset the **negative** summed lift, adjusted by a multiple of $c$, is $\theta c+o(N)$ with $\theta$ bounded inside $(0,1)$. This equals $B(\theta m)+o(N)$. Round $\theta m$ and correct its image on the three unit columns by $o(N)$, obtaining actual counts strictly inside the available ones that cancel the subset. This contradicts minimality. By adding phases of each sign separately and ruling out crossing any fixed small threshold in vanishing steps, $\sum|\alpha_j|=o(1)$. Hence
$$
Bm+\sum z_j=c
$$
by the primitive kernel relation. Let $l_j$ denote the coordinate sum of $z_j$.

Every $l_j\ge1$. Suppose $l_j\le0$ along a subsequence. If $l_j\to-\infty$, then $-z_j=(-l_j)c/F+O(1)$ since $z_j=\alpha_j c+O(1)$. This equals $B((-l_j)m/N)+o(|l_j|)$. Rounding and correcting on the unit columns gives a nonnegative integral representation of $-z_j$ using $o(N)$ frequent letters, a forbidden cancellation with $w_j$.

Otherwise take $z_j=z$ constant after extraction, since the bounded coordinate sum bounds the lift. In the triangle case the barycentric coordinates of the limit of $w_j/M$ are $z_i+(1-l_j)\lambda_i$, where $\lambda_i>0$ are those of zero. Each coordinate is at most one by the maximal triangle area. Thus $z_i\le0$ throughout, a forbidden cancellation. In the parallelogram case use integer affine coordinates corresponding to the four corners $(0,0),(1,0),(0,1),(1,1)$ of a unit parameter square. The same unimodular change of homogeneous coordinates sends $z$ to $(l_j,p,q)$ with integral $p,q$. Since the limiting physical square has corners $(\pm1,\pm1)$, the limiting letter has coordinates $(2p-l_j,2q-l_j)$ up to square symmetries. Consequently $l_j\le p,q\le0$ for $l_j\le0$ by integrality. Now $(-l_j,-p,-q)$ is the sum of $-l_j$ homogeneous corner columns: choose $-p$ of these slots for the first bit and $-q$ for the second independently. This again represents $-z$ with available frequent letters. A zero lift would itself be a forbidden zero letter. This proves the assertion and gives $N\le F$.

### 2.3. The deficit contradiction

For a limiting triangle with base the two bottom corners and third vertex in the relative interior of the top side, the five constrained coordinates (both base vertices and the vertical coordinate of the top) must be exactly at their boundary values. Indeed each unit of inward motion from these values costs at least $c_0 M$ in double area for some fixed $c_0>0$ and all large $M$, since the relevant partial derivatives divided by $M$ converge to nonzero values with the correct signs throughout these $o(M)$ ranges. Explicitly their absolute values are the opposite edge's vertical or horizontal spans, bounded below by a fixed multiple of $M$ because the top limit is not a corner. The allowed deficit is only $O(\log M)$. But then all vertical coordinates are $\pm M$, contradicting minor gcd one.

For a parallelogram take adjacent edge vectors $U,V$ approaching $(2M,0),(0,2M)$ up to $o(M)$. Put $a=2M-U_x$, $b=2M-V_y$. Widths in the two coordinates give $|V_x|\le a$, $|U_y|\le b$. Thus $F\le4M^2-2M(a+b)+2ab$. As $a,b=o(M)$ are nonnegative integers, the logarithmic deficit forces $a=b=0$, likewise impossible. This excludes every spanning limit.

## 3. A diagonal limit forces two actual bulk letters

We are left with a limit spanning one diagonal. Apply §4 of *Bounded subset-sum reservoirs and a codimension reduction* with $s=2$, $k=1$, $G=\mathbb Z^2$. By a diagonal subsequence use tolerances tending to zero: at tolerance $1/j$ take a sufficiently late member so that the discarded fraction, the scaled distance of regular letters from the line, the minimum-direction angular error, and the parameter $P/N$ are all at most $1/j$. Thus a list $R$ of $N-o(N)$ letters generates a rank-two lattice $L$ of index $D$, and there is a nearly normal unit direction $h$ with
$$
W=\sum_{v\in R}|h\cdot v|\le (1+o(1))\sqrt2 M D.
$$
Indeed, the outside blocks in $\mathbb Z^2/L$ have at most $D$ letters each, so have at most this height without the $1+o(1)$ factor. Here $D=o(M^2)$ since all determinants within the list are $o(M^2)$. We may perturb $h$ by an arbitrarily small amount preserving the bound so there are no vanishing longitudinal coordinates, written $u_i$ in the perpendicular unit direction. Write $y_i=h\cdot v_i$.

The total longitudinal sum is $o(MN)$, and each sign has absolute sum $\gg MN$ by the spanning line limit and zero mean. Scale down the larger sign class by a factor $1-o(1)$ so that coefficients $a_i=1-o(1)$, $0<a_i\le1$, satisfy
$$
\sum_{u_i>0} a_i u_i=\sum_{u_j<0}a_j |u_j|=T\asymp MN .
$$
Pair each positive occurrence $i$ with each negative occurrence $j$ in a real decomposition of this balance: assign coefficients $a_i a_j |u_j|/T$ and $a_i a_j u_i/T$ to the two letters. The pair mass is
$$
\rho_{ij}=a_i a_j(u_i+|u_j|)/T,
$$
and the marginal coefficients sum to $a_i$ on each letter. Pairs with determinant zero together have mass $o(N)$: their aggregate is a real zero relation with coefficients in $[0,1]$, so use (2) of the reservoir lemma and $P=o(N)$. For every other pair,
$$
\frac{|u_j||y_i|+u_i|y_j|}{u_i+|u_j|}
\ \ge\ \frac{|\det(v_i,v_j)|}{u_i+|u_j|}
\ \ge\ \frac{D}{2\sqrt2 M}.
$$
Summing against $\rho_{ij}$ gives at least $(1-o(1))ND/(2\sqrt2 M)$ and at most $W$, so equality is asymptotically forced throughout. The pair mass with $|\det|\ne D$ is $o(N)$ by integrality in units of $D$. Also all but $o(N)$ pair mass has $u_i+|u_j|=(2\sqrt2-o(1))M$, by the same comparison with any fixed smaller denominator. Hence all but $o(N)$ occurrences lie within $o(M)$ of the two opposite corners in their respective sign classes. Each class contains $(1/2+o(1))N$ occurrences by balance. On these near-corner pairs $\rho_{ij}\asymp1/N$, so all but $o(N^2)$ such pairs have determinant of magnitude $D$.

Fix a negative-side occurrence with all but $o(N)$ incident pairs good. For each of the two determinant signs at most one positive-side **actual letter** near the opposite corner is possible: a good pair is a basis of $L$, and two choices with the same signed determinant differ by an integral multiple of the fixed negative-side letter, which cannot have norm $o(M)$ unless zero. Thus some positive letter $B$ has multiplicity $\gg N$. All but $o(N)$ negative-side occurrences are good against this same $B$. Two negative-side types $C,C'$ giving opposite determinant signs would satisfy $C+C'=-2B$: the sum is an integral multiple of $B$ and the coefficient tends to $-2$. This contradicts minimality since $B$ has at least two copies. Hence there is a single negative-side bulk letter $C$. Interchanging sides gives uniqueness of $B$ as well.

We have proved that two actual letters $B,C$ form a basis of $L$, have multiplicities $m_B,m_C=(1/2+o(1))N$ each, and tend after scaling to opposite corners. Call the other $o(N)$ occurrences tails.

## 4. A nearly full quotient block

For a vector $w$ define real coordinates and a linear functional by
$$
-w=a(w)B+b(w)C,\qquad \ell(w)=a(w)+b(w).
$$
Set $H=\max_{Q_M}|\ell|$. The coefficient row of $\ell$ is, up to sign, a quarter-turn of $B-C$ divided by $D$. Thus
$$
H=(4+o(1))M^2/D\to\infty,\qquad
\sum_{\rm tails}\ell=m_B+m_C=(1+o(1))DH.
$$
The positive maximizing corner $A_0$ is one of the two remaining corners, and any $w$ with $\ell(w)/H\to1$ lies within $o(M)$ of it, since the two normalized linear coefficients have asymptotically equal nonzero absolute values. Uniformly for $w\in Q_M$ there is $\theta_M=1/2+o(1)$ with
$$
a(w)=\theta_M\ell(w)+O(1),\qquad
b(w)=(1-\theta_M)\ell(w)+O(1). \tag{1}
$$
This follows by taking the scalar coordinate along the limiting diagonal of $B,C$, where their coordinates are opposite and of magnitude $(\sqrt2+o(1))M$.

For a subset $S$ of tail occurrences put $\ell(S)=\sum_{w\in S}\ell(w)$. The following interval exclusion will be used repeatedly:
$$
\sum_{w\in S}w\in L
\quad\Longrightarrow\quad
\ell(S)/(DH)\notin[\delta,1-\delta] \tag{2}
$$
for each fixed $0<\delta<1/2$ and all sufficiently large $M$, uniformly in $S$. Indeed the coordinates of the negative sum on $B,C$ are integers, and (1) with $|S|=o(N)$ would put both strictly between zero and the respective available counts.

The quotient $G=\mathbb Z^2/L$ has order $D$. Decompose the tails, which have total zero in $G$, into minimal zero-sum blocks, each of size at most $D$. In any order of the blocks, consider the first partial sum of heights reaching $DH/2$. By (2) this crossing jumps from at most $o(DH)$ to at least $(1-o(1))DH$, and a single block has height at most $DH$. Thus a block $S_0$ has size $(1-o(1))D$ and height $(1-o(1))DH$.

In this block all but $o(D)$ terms have a common residue $g$ of order $D$. Here is an elementary argument. A minimal zero-sum word of length $n$ in a group of order $D$ has $n$ distinct prefix states before its steps. Arrange disjoint pairs of unequal letters consecutively. Swapping any one pair changes just its intermediate state, which cannot equal any old state by minimality for the new order. The new states for different pairs are distinct by swapping both pairs at once. Thus at most $D-n$ disjoint unequal pairs exist; removing a maximal collection leaves one common residue. Its order must be $D$ since it occurs more than $D/2$ times for large $D$, and an order smaller than $D$ would give a proper zero subword. For bounded $D$, eventually $n=D$ and all letters coincide, giving the same conclusion, including the trivial group.

Consequently there is a marked set of $(1-o(1))D$ tail occurrences all of residue $g$ with $\ell(w)/H=1-o(1)$ uniformly: discard the $o(D)$ exceptions of either kind from $S_0$. We may pass to subsequences so $D\to\infty$ or $D$ is a fixed integer.

## 5. Choosing signed residue representatives

Represent each tail letter by an integer $r(w)$ with residue $r(w)g$ in $G$. We will arrange:
1. Every negative representative is $-1$, with $\ell(w)/H=-1+o(1)$ uniformly.
2. The sum of representatives $\ge2$ is $o(D)$.
3. All but $o(D)$ of the occurrences with representative $1$ are **good ones**, having $\ell(w)/H=1-o(1)$ uniformly. The marked set consists of good ones.
4. For $D=1$ the letters represented by zero have $|\ell(w)|=o(H)$ uniformly.

First take $D\ge3$ and the unique representatives in $(-D/2,D/2]$. If $r=-j\le-2$, add $j$ marked letters to $w$. The sum lies in $L$, and its height is between $(j-1-o(j))H$ and $(j+1)H$. By (1) both integral coordinates canceling it are strictly positive and below the respective $m_B,m_C$: the error is $O(j+1)=o(jH)$, and $(j+1)/D$ is bounded away from one in this range. This contradicts minimality. Similarly when $r=-1$, adding one marked letter rules out $\ell(w)/H\ge-1+\delta$ for every fixed $\delta>0$, since the combined height lies between $(\delta-o(1))H$ and $2H$ and $D\ge3$.

If $D$ is fixed, any $2\le r\le D/2$ is impossible by adding $D-r$ marked letters and using (2): the height in units of $H$ is between $D-r-1-o(1)$ and $D-r+1$, strictly inside $(0,D)$ with a fixed margin. For an unmarked $r=1$, adding $D-1$ marked letters likewise forces $\ell(w)/H\to1$ uniformly.

If $D\to\infty$ and the sum of representatives $\ge2$ is not $o(D)$, choose small fixed $0<\delta<1/12$ and take a subset of these until their representative sum $R$ first reaches $\delta D$. Thus $R\le(\delta+1/2)D$, and at most $R/2$ letters have been taken. Add $D-R$ marked ones, available since the marked count is $(1-o(1))D$. The resulting height in units of $H$ is between $D-3R/2-o(D)$ and $D-R/2$, contradicting (2). Finally, if for some fixed $\eta>0$ at least $\delta D$ unmarked ones have $\ell(w)/H\le1-\eta$, take $\lfloor\delta D\rfloor$ of them for small fixed $\delta>0$ and fill up to $D$ with marked ones. The height is between $(1-2\delta-o(1))DH$ and $(1-\eta\delta+o(1))DH$, again impossible. This proves property 3 by a slowly vanishing tolerance.

For $D=2$, the marked pair has height $(2-o(1))H$. Pairing any other occurrence of its residue with a marked letter and applying (2) forces $\ell(w)/H$ to approach $1$ or $-1$. Use the corresponding signs as representatives, with zero for the other residue. For $D=1$ a single tail and, when needed, that tail together with a marked one exclude every limiting height ratio in $(-1,0)\cup(0,1)$ by (2). Use representatives $-1,0,1$ according to the nearest limiting value. This proves all four properties, with every assertion about $o(D)$ occurrences meaning none eventually if $D$ is bounded.

## 6. Winding and cost

Let $A$ be a representative-one letter maximizing $\ell(A)$ among such letters. It is good, and $A=A_0+o(M)$. Write each tail letter uniquely, given its representative, as
$$
w=rA+pB+qC,\qquad p,q\in\mathbb Z.
$$
This is possible since $B,C$ form a basis of $L$. Define its cost $c(w)=r+p+q$. We claim
$$
c(w)\ge1. \tag{3}
$$
In fact,
$$
p+q=r\ell(A)-\ell(w).
$$
For $r\ge2$ the right side is strictly positive for large $M$. For $r=1$ it is nonnegative by choice of $A$, and equality requires $w=A$: a nonzero multiple of $B-C$ added to a point within $o(M)$ of the corner $A_0$ leaves the square, since its two coordinates point in opposite directions from that corner and both have magnitude $(2+o(1))M$ before multiplication.

For $r=0$, $w=pB+qC$ cannot have $p,q$ of opposite strict signs, since their longitudinal projections would add to at least $(2\sqrt2-o(1))M$ in magnitude. If both are nonpositive then the letter itself can be canceled with available bulk counts, impossible. Indeed (1) bounds the required nonnegative counts by $(1/2+o(1))H+O(1)$ each, whereas $m_B,m_C\sim DH/2$; for $D=1$ use $|\ell(w)|=o(H)$. Thus $c(w)\ge1$, with equality impossible because $w$ is not a bulk letter.

For $r=-1$, $w+A=pB+qC=o(M)$ in norm since $w$ approaches the opposite corner after scaling. Hence $p,q$ are either both strictly positive, both strictly negative or both zero, by longitudinal projection. The latter two alternatives give a forbidden cancellation with available counts: the required coefficients are $o(H)+O(1)$ by (1). Thus $p,q\ge1$ and (3) follows. In particular every negative representative paired with **any** good one has negative total height, since $\ell(w)+\ell(A)=-p-q\le-2$ and $\ell(A)$ is maximal.

Write $R_*=\sum_{\rm tails}r(w)$, a multiple of $D$. Summing the cost identity and using $\sum_{\rm tails}\ell=m_B+m_C$ gives
$$
N=R_*(1+\ell(A))-\sum_{\rm tails}(c(w)-1). \tag{4}
$$
Thus $R_*\ge D$. We claim it is exactly $D$.

Suppose $R_*\ge2D$. If there are $n_-$ negative representatives, the number of good ones is at least $2D+n_--o(D)$ by §5. Reserve $D$ good ones; pair each negative representative with a distinct other good one, leaving at least $D-o(D)$ further good ones. Each such pair and each representative-zero singleton is a packet summing to zero modulo $L$, of strictly negative height. Their individual height magnitudes are at most $(1/2+o(1))DH$: a pair has height $o(H)$ by goodness and property 1, and a singleton has magnitude at most $H$ with property 4 handling $D=1$.

The total magnitude of these negative packets must be $o(DH)$. Otherwise take them until reaching a small fixed fraction $\delta DH$ along a subsequence, $0<\delta<1/4$. The overshoot is at most $(1/2+o(1))DH$. Adding the reserved $D$ good ones gives a zero-modulo-$L$ subset with height bounded strictly inside $(0,DH)$ on that scale, violating (2). But now the total height of **all** tails is at least $(2-o(1))DH$: the reserved and remaining good ones supply that much, the packets cost $o(DH)$, and the remaining non-good ones and representatives $\ge2$ number only $o(D)$ by §5. This contradicts the total $(1+o(1))DH$ and proves $R_*=D$.

## 7. Returning to the known three-letter problem

Since $A$ has generating residue in $\mathbb Z^2/L$, the three letters $A,B,C$ generate $\mathbb Z^2$. The relation
$$
D A+D a(A)B+D b(A)C=0
$$
is integral and primitive by the order of the residue and independence of $B,C$. It is strictly positive by (1) and $\ell(A)\sim H\to\infty$. It therefore gives a minimal zero-sum word of length $D(1+\ell(A))$. By (3)–(4) and the known three-letter theorem,
$$
4M^2-q(M)\le N\le D(1+\ell(A))\le4M^2-q(M).
$$
All costs must equal one and the three-letter word is the displayed Girard–Plagne word up to symmetry. The rare coefficient $D=o(M^2)$ identifies $A$ with its $(M,M)$ letter. In those coordinates $B,C$ are the other two displayed letters. The functional $\ell$ takes its maximum over the entire square at $A$: its two coefficients are positive by solving $\ell(B)=\ell(C)=-1$. Thus $\ell(w)+\ell(A)\ge0$ for every $w\in Q_M$ by central symmetry, excluding every negative representative by §6. The cost-one cases in §6 leave only copies of $A$ among the tails. This proves eventual uniqueness as well as equality. $\square$
