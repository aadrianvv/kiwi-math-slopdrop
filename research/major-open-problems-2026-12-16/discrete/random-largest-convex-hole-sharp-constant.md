# The sharp size of the largest random convex hole in every fixed dimension

Research manuscript. The full proof passed independent adversarial audits of the upper and lower bounds. Literature priority remains provisional. This concerns the maximum **vertex count** of an empty convex polytope, not its volume or the typical count of holes of a fixed size.

Let \(K\subset\mathbb R^d\), \(d\ge2\), be a convex body, and \(X_1,\dots,X_n\) independent uniform points in \(K\). A \(k\)-hole is a \(d\)-dimensional polytope with \(k\) of the sample points as vertices and no sample point in its interior. Let \(H_n\) be the largest vertex count, or zero if there is no such hole. Set \(\alpha=2/(d-1)\) and let \(r_n>1\) solve \(\alpha r_n\log r_n=d\log n\).

**Theorem.** Uniformly in the convex body \(K\) of fixed dimension, for some positive constants \(C_d,c_d\) and all sufficiently large \(n\),
\[
 \Pr\{|H_n-r_n|>C_d r_n/\log r_n\}\le e^{-c_d r_n},
 \qquad
 \mathbb E|H_n-r_n|=O_d(r_n/\log r_n).                            \tag{1}
\]
In particular, with high probability and in \(L^1\),
\[
 H_n=\frac{d(d-1)}2\frac{\log n}{\log\log n}
     +\frac{d(d-1)}2\frac{\log n\,\log\log\log n}{(\log\log n)^2}
     +O\!\left(\frac{\log n}{(\log\log n)^2}\right).               \tag{2}
\]
Here the \(L^1\) assertion in (2) means that the expected absolute remainder has the displayed order. The planar leading coefficient is **1**. The second coefficient in (2) follows from the same size window, not a separate fluctuation theorem.

## 1. Normalization and convex-position input

The statistic is unchanged by invertible affine maps, so John normalization and then a scalar rescaling let us assume \(|K|=1\) and \(B(0,b_d)\subset K\subset B(0,B_d)\) for fixed positive dimensional constants. Almost surely the sample is in general position and has no repeated point. Then any choice of \(k\ge d+1\) vertices of a larger hole is again a \(k\)-hole: the convex hull of a subset of extreme vertices excludes every omitted extreme vertex, and every nonsubset sample point outside the original hull interior cannot lie inside the smaller hull. Thus the event \(H_n\ge k\) is the existence of a \(k\)-hole.

Let \(p_k\) be the probability that \(k\) independent uniform points in the unit \(d\)-cube are all in convex position. This is the same in every nondegenerate rectangular box by affine invariance. [Bárány, *A note on Sylvester's four-point problem* (2001), Theorem (2)](https://www.renyi.hu/~barany/cikkek/83.pdf) gives, for fixed \(d\),
\[
                 \log p_k=-\alpha k\log k+O_d(k).               \tag{3}
\]
Set \(p_0=p_1=1\) and take all finite initial terms into the constants. In the plane the stronger exact [Valtr 1995 formula](https://www.inf.fu-berlin.de/inst/pubs/tr-b-94-01.abstract.html) is \(p_k=\big[\binom{2k-2}{k-1}/k!\big]^2\) for \(k\ge1\). The proof below needs only (3).

## 2. A volume-scale net for oriented containing boxes

For each dyadic \(a=2^{-j}\le1\), there is a deterministic family \(\mathcal Q_a\) of at most
\[
             C_d a^{-d}(1+\log(1/a))^d                         \tag{4}
\]
rectangular boxes of volume at most \(C_da\), such that every convex \(C\subset K\) with \(a/2<|C|\le a\) lies in at least one of them. The boxes need not be contained in \(K\).

To prove the assertion, apply John to \(C\) itself, obtaining an inscribed ellipsoid \(E\) whose concentric \(d\)-dilate contains \(C\). In the frame of that ellipsoid, its containing rectangle has half side lengths \(\ell_1\ge\cdots\ge\ell_d\), each bounded above by a dimensional constant because \(E\subset K\), and \(\prod_i\ell_i\asymp_d a\): the box contains \(C\), and its volume is a fixed dimensional multiple of \(|E|\le|C|\). Round each half length upward to a dyadic value \(L_i\) within a factor two. Now \(\prod_i L_i\asymp_d a\), all \(L_i\) are bounded above, and \(L_i\ge c_d a\) by the product lower bound. There are at most \(C_d(1+\log(1/a))^d\) such size vectors.

For a fixed size vector put \(D=\operatorname{diag}(L_1,\dots,L_d)\). In \(SO(d)\), let \(\mathcal U\) be the exponential image of the small skew-matrix box
\[
                 |S_{ij}|<c_d L_j/L_i\qquad (i<j).
\]
Its Haar measure is at least \(c'_d\prod_{i<j}(L_j/L_i)\), because the exponential chart has Jacobian bounded below on a fixed neighborhood of zero containing this box. The operator norm of \(D^{-1}SD\) is bounded by a fixed small dimensional constant, hence \(D^{-1}RD\) and its inverse are uniformly bounded for \(R\in\mathcal U\). Choose a maximal set of disjoint left translates \(R_i\mathcal U\); it is finite and has cardinality at most \(C_d\prod_{i<j}(L_i/L_j)\). Any given \(R\mathcal U\) must meet some \(R_i\mathcal U\), so \(R_i^{-1}R\in\mathcal U\mathcal U^{-1}\). The same scaled operator norm bound (with another dimensional constant) shows that the box with frame \(R\) and this size is contained in the box with frame \(R_i\) and all half lengths multiplied by a fixed dimensional factor, with the same center.

Snap the center to the lattice \(R_iD\mathbb Z^d\). In scaled coordinates the displacement is at most \(1/2\) in each coordinate, so another bounded enlargement covers. The centers to consider lie in a bounded ball, hence there are at most \(C_d\prod_i L_i^{-1}\) choices. The orientation-translation product is bounded by
\[
        C_d\prod_{i<j}(L_i/L_j)\prod_i L_i^{-1}
           = C_d\prod_i L_i^{\,d-2i}
           \le C'_d(\prod_i L_i)^{-d}\le C''_d a^{-d};
\]
the middle inequality follows from the upper bounds on \(L_i\) since the remaining exponents \(2d-2i\) are nonnegative. This proves (4).

**Independent planar cover.** If the diameter \(\ell\) of \(C\) is at most \(\sqrt a\), a square of side \(O(\sqrt a)\) centered on a \(\sqrt a\)-grid contains it, with \(O(a^{-1})\) choices. Otherwise take a dyadic length \(L\) with \(\ell\le L<2\ell\). Relative to a diameter pair every perpendicular distance is at most \(2a/\ell\), since that pair and any other point of \(C\) form a triangle of area at most \(a\); every point has distance at most \(\ell\) from the midpoint. Snap its angle to spacing \(O(a/L^2)\), changing the perpendicular extent by \(O(a/L)\). Snap the midpoint on a rotated \((L,a/L)\)-grid. The containing rounded rectangle has area \(O(a)\), with \(O(L^2/a)\) angles and \(O(1/a)\) center choices. Summing the \(L^2\)'s over dyadic \(L\le4B_2\) gives \(O(a^{-2})\) choices. This alternative bypasses the rotation-group argument when \(d=2\).

## 3. Upper bound with the actual hull volume retained

For \(d+1\le k\le n/2\), fix \(a\) and \(\mathcal Q_a\) as in §2. For each box and each \(k\)-tuple, bound the chance that its points lie in the box in convex position with hull volume in \((a/2,a]\) and the remaining points avoid its hull interior. Integrating point positions over the whole box instead of the box intersected with \(K\) gives a factor at most \((C_da)^k p_k\); no assertion is made that the conditional law in the truncated box is uniform on the full box. Conditional on the original positions in \(K\), their convex hull is in \(K\) and, on this scale, the other points avoid its interior with probability at most \((1-a/2)^{n-k}\le e^{-na/4}\). Summing over all boxes, tuples and scales shows
\[
 \Pr(H_n\ge k)
   \le \frac{C_d^k p_k n^k}{k!}\!
       \sum_{a=2^{-j}\le1} a^{k-d}(1+\log(1/a))^d e^{-na/4}.      \tag{5}
\]
Writing \(x=na\), factor out \(n^{d-k}\). For \(x\le1\) the remaining dyadic sum is \(O_d((1+\log n)^d)\): put \(x\) on the successive subunit scales and use \(k-d\ge1\). For \(x\ge1\), \(1+\log(n/x)\le 1+\log n\); compare each term \(x^{k-d}e^{-x/4}\) to the integral of \(t^{k-d}e^{-t/4}\,dt/t\) over \(x/2\le t\le x\), losing at most \(2^{k-d}/\log2\). The intervals are disjoint, and the full integral is \(4^{k-d}\Gamma(k-d)\). In particular (5) yields
\[
        \Pr(H_n\ge k)\le
          C_d(1+\log n)^d n^d\,e^{C_d k} k^{-\alpha k}.           \tag{6}
\]
Keeping the emptiness factor at the true volume scale is what avoids a loss at the \(\log\log\log n\) term.

## 4. Lower bound from almost independent thin boxes

Work first with a Poisson process of intensity \(n\) on \(K\). In the range of interest \(k\asymp r_n\), choose a fixed \(L=L_d>0\) small enough that the following boxes are contained in the inner ball. For a unit normal \(u\) and an offset \(b\in[-L/2,L/2]\), take a box of thickness \(w=k/(n L^{d-1})\) in normal direction \(u\), centered at \(b u\), with side length \(L\) in each orthogonal tangent direction. Choose one tangent frame for each normal. Then all boxes have volume \(k/n\), and a sufficiently small fixed \(L_d\) places them inside \(B(0,b_d)\) for \(n\) large.

Take normals in a fixed small spherical patch, pairwise separated by angle \(\delta=w e^{D_d k}\), with \(D_d\) a sufficiently large dimensional constant. Here \(\delta\to0\) since \(k=o(\log n)\). A maximal packing in a fixed patch gives at least \(c_d\delta^{-(d-1)}\) normals (cap-volume counting). At each normal use offsets separated by \(2w\), taking at least \(c_d/w\) offsets, which makes the boxes for a single normal disjoint. Thus the number of tested boxes satisfies
\[
              N\ge c_d\,n^d k^{-d}e^{-D_d(d-1)k}.               \tag{7}
\]
Two boxes of different normals with angle \(\theta\) have intersection volume at most \(C_dw^2/\sin\theta\). Indeed, their two normal-coordinate tests give strips of widths \(w\) in independent directions; integrate over the common two-dimensional normal span with Jacobian \(\sin\theta\), and bound the perpendicular fiber volumes by the fixed containing ball. The patch can be chosen so \(\sin\theta\ge c_d\delta\). Consequently the overlap intensity \(\mu\) of any two different boxes is zero or at most \(C_d k e^{-D_d k}\).

A test succeeds when its box has exactly \(k\) points and those points are all extreme in their convex hull. Every success gives a genuine hole, because the whole convex hull is contained in the tested box with no further points. Write
\[
             \pi_k=e^{-k}\frac{k^k}{k!}\,p_k
                              =\exp(-\alpha k\log k+O_d(k)).
\]
For a pair of different boxes, condition on there being \(s\) shared points and \(k-s\) exclusive points in each. Necessarily each set of exclusive points is convex, by deletion. Conditional on the counts, the exclusive positions are independent uniform on the two disjoint exclusive regions. To bound their probabilities, enlarge each integration region to the entire corresponding box; relative to the conditional uniform law this costs at most \((k/(k-\mu))^{k-s}\), times the unrestricted convex-position probability \(p_{k-s}\), and cancels the exclusive region powers in the Poisson count factor. Dropping every other restriction on the shared positions, the exact upper ratio is
\[
 \frac{\Pr(\text{both tests succeed})}{\pi_k^2}
       \le e^\mu\sum_{s=0}^k\frac{\mu^s}{s!}
           \left[\frac{(k)_s}{k^s}\frac{p_{k-s}}{p_k}\right]^2.   \tag{8}
\]
This covers \(s=k\) using \(p_0=1\); disjoint boxes are independent. In dimension two Valtr's exact formula gives \(p_{k-s}/p_k\le k^{2s}\). In every dimension, (3) and \(k\log k-(k-s)\log(k-s)\le s(\log k+1)\), with \(0\log0=0\), give for \(s\ge1\)
\[
      p_{k-s}/p_k\le e^{2C_d k}(e k)^{\alpha s}
                       \le [e^{2C_d k}(e k)^\alpha]^s .
\]
This holds also for the finite small-index cases after increasing \(C_d\). Choose \(D_d>4C_d+3\). Then (8) is at most \(1+O_d(e^{-c_d k})\) uniformly over all different boxes, by bounding its series by an exponential and using \((k)_s\le k^s\).

Return to the **fixed sample size \(n\)**, not by monotonicity of the hole statistic. For any one or two tests, their union decomposes into finitely many disjoint regions of total volume \(u/n\le2k/n\). Conditional on region counts, inside positions have the same independent uniform laws in the Poisson and fixed-size models. If the total count in these regions is \(r\le2k\), the fixed-size count-probability divided by its Poisson counterpart is exactly
\[
       \frac{(n)_r}{n^r}(1-u/n)^{n-r}e^u
                         =1+O(k^2/n),                            \tag{9}
\]
uniformly, by logarithmic expansion. Regions of zero volume can be omitted. All success terms in (8) and the single-test event have counts in this range. Thus each fixed-size success has probability \((1+O(k^2/n))\pi_k\) and each distinct pair has joint probability at most \(\pi_k^2(1+O_d(e^{-c_d k}+k^2/n))\). The second moment for the number of successes \(Z\) gives
\[
       \Pr(Z=0)\le O_d\big((N\pi_k)^{-1}
                            +e^{-c_d k}+k^2/n\big).              \tag{10}
\]

## 5. The sharp window and the mean

By (7) and (3), \(\log(N\pi_k)\ge d\log n-\alpha k\log k-O_d(k+\log k)\) for \(k\asymp r_n\). At \(k_-=\lfloor r_n-C_d r_n/\log r_n\rfloor\), a sufficiently large choice of \(C_d\) gives \(N\pi_{k_-}\ge e^{c_d r_n}\), since the derivative of \(\alpha r\log r\) is \(\alpha(1+\log r)\). Then (10) gives the lower tail in (1) after enlarging the displayed window constant to absorb rounding. At \(k_+=\lceil r_n+C_d r_n/\log r_n\rceil\), (6) gives the upper tail \(e^{-c_d r_n}\) for a sufficiently large \(C_d\), again allowing a unit for rounding in the final window. The term \(k^2/n\) in (10) is smaller than such an exponential since \(r_n=o(\log n)\). All constants are uniform after the affine normalization.

For the expected excess above \(k_+\), sum (6) through \(\lfloor n/2\rfloor\): successive bounding terms have ratio at most \(e^{C_d}(k+1)^{-\alpha}\), so the sum is \(O_d(e^{-c_d r_n})\). The rest of the tail contributes at most \(n\) times the bound at \(\lfloor n/2\rfloor\), which is negligible. The expected shortfall below \(k_-\) is at most \(r_n\) times the lower-tail probability. This proves the \(L^1\) width. Finally \(r_n=\frac{d}{\alpha}\log n/W((d/\alpha)\log n)\), with \(W\) the positive Lambert function; its elementary expansion gives (2).

## Prior and scope

[Balogh–González-Aguilar–Salazar, *Large convex holes in random point sets* (2013)](https://arxiv.org/abs/1206.0805) proved the planar \(\Theta(\log n/\log\log n)\) scale in probability and expectation. Their §5 explicitly gives constants \(1/2\) and \(160\) in the square, and informally suggests \(1/2\) might be the exact constant; it is not stated as a formal conjecture. The same authors' [2013 higher-dimensional conference contribution, pp. 93–96](https://congreso.us.es/ecgeometry/proceedingsECG2013.pdf#page=93) gives the all-dimensional order of magnitude, also using Bárány's convex-position bound. The present matching leading coefficient and logloglog term concern an extremal random empty hull, not the [fixed-k expectation](https://arxiv.org/abs/2111.12533) or [largest area of a hole](https://arxiv.org/abs/1506.04307). Targeted searches did not locate the matching coefficients or near-independence construction above; final priority remains provisional. No claim is made for singular sampling laws, a limiting distribution at a narrower scale, or deterministic Erdős–Szekeres hole problems.
