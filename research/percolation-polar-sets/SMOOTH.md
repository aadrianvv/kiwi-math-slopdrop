# Smoothness through the percolation threshold

Research companion to [NEAR-CRITICAL](NEAR-CRITICAL.md). Write $q_p(n)=\mathbb P_p(V=n)$ in triangular site percolation and retain
$$
      a=5/48,\qquad d=91/48,\qquad \zeta=5/91,\qquad \sigma=36/91.
$$

**Theorem.** The scaling profiles $F_i$ from NEAR-CRITICAL are Schwartz functions, in particular $C^\infty$ **across zero**. For all fixed integers $i,j\ge0$,
$$
 n^{1+\zeta+i-j\sigma}\partial_p^j\Delta_n^i q_p(n)
                    = F_i^{(j)}((p-p_c)n^\sigma)+o(1),             \tag{1}
$$
with error uniform on $0\le p\le1$, also after multiplication by any fixed power of $1+|p-p_c|n^\sigma$. Here the differences keep $p$ fixed. Recall $F_0=F$; in particular (1) applies to $n$ times the per-site cluster numbers.

[Stauffer, *Scaling theory of percolation clusters* (1979), (15) and the paragraph at the foot of p.21](https://courses.physics.ucsd.edu/2019/Spring/physics235/Stauffer.pdf#page=21) considers the scaling function with normalization $F/F(0)$, with (15) there attributed to his 1975 paper [67]. **Analyticity**, assumed there even at zero, is not a consequence of this argument.

## 1. Method

The marking expansion for derivatives in $p$ is potentially very expensive: the number of trials in a region of diameter $R$ is of order $R^2$, but each derivative should cost only $R^{3/4}$. We first work with smooth compactly supported tests of volume, not single lattice masses. A marked subset must transmit an influence through an annulus containing no other marks, or affect only a local volume. The former requires four arms (three near a cutoff), while the latter can be charged to the volume of that local piece. The charge has exponent $d>5/4$ and telescopes along a hierarchy. We then need arbitrary-order estimates only with uncontrolled order-dependent constants. The passage to exact lattice masses uses smoothness in volume from FISHER and NEAR-CRITICAL.

Use Euclidean norm except where a lattice box is specified. Let $A_D$ mean open connection from zero to distance at least $D$, including the starting site. Write $\mathcal C$ for the open cluster of zero and put $p_c=1/2$,
$$
        S=\min(R, |p-p_c|^{-4/3}),\qquad D=KR,\quad K\ge1.
$$
Use $S=R$ at criticality. We first prove, for fixed $k\ge0$ and $S$ sufficiently large, the estimate
$$
 \left|\partial_p^k\mathbb E_p[g(V/R^d);\ \neg A_D]\right|
      \le C_k \|g\|_{C^k}(D/S)^{2k+2} S^{3k/4-a}.                 \tag{2}
$$
Take $g$ smooth supported in $[1/2,2]$, with the supremum norms up to order $k$ included. The derivatives in (2) are evaluated at $p$, with $R,K,g$ held fixed. In particular $S$ is just a scale used in the estimate. Constants never need to be uniform in $k$.

We use §2 of NEAR-CRITICAL, on scales up to a fixed multiple of $S$. The one-arm and alternating four-arm bounds from scales $u$ to $v$ are $C(u/v)^a$ and $C(u/v)^{5/4}$, respectively. For three polychromatic arms use $C(u/v)^\gamma$ with
$$
                    \gamma=7/12,\qquad 5/4-\gamma=2/3.
$$
This follows in the same way as the weaker $1/2$ used there, since $7/12<2/3$, the three-arm exponent. All annular estimates allow fixed changes in radii and fixed changes between Euclidean and graph norms, and can be used as trivial bounds at bounded scale ratios.

## 2. Marks and transmission

Let $f$ be the test in (2), interpreted as zero on $A_D$. Only sites at distance at most $D+1$ are used. Expanding the product law, the derivative of order $k$ is the sum over ordered $k$-tuples of **distinct** marked sites $X$ of the expected mixed difference $\nabla_X f$. Each factor takes the value with that mark open minus the value with it closed. We estimate the absolute value of the mixed difference **after** taking the difference on a fixed assignment of the unmarked bits. For convenience sample independent bits everywhere, ignoring the sampled bits on $X$.

Form a binary tree with leaves $X\cup\{0\}$, counting zero just once even if marked. Repeatedly merge the two current clusters with smallest minimum interpoint distance, ties broken deterministically. The height $h_U$ of a resulting cluster $U$ is that distance; give singletons height one. Heights are nondecreasing toward the root. Write $P(U)$ for the parent and assign a formal parent of the root height infinity. Then
$$
   \operatorname{diam}(U)\le k h_U,\qquad
     \operatorname{dist}(U,(X\cup\{0\})\setminus U)\ge h_{P(U)} .
$$
Choose as center $c_U$ the first leaf in $U$ under one fixed order with zero first. Fix $M=1000(k+1)$ and set
$$
                 r_U=Mh_U,\qquad b_U=M^{-1}\min(S,h_{P(U)}).
$$
A cluster is active if $b_U>4r_U$. The annuli of radii $r_U,b_U$ at the active centers are disjoint and avoid all leaves. In fact balls of outer radii of incomparable clusters are disjoint by separation, while a descendant's outer ball is inside the ancestor's inner ball. An inactive cluster makes no test. Clusters containing zero will be used solely for a source one-arm test.

Fix an active $U$ not containing zero. Permit arbitrary assignments on the other marks, always comparing two configurations which agree off $U$. Define $s_U$ by the following rule.

* If $A_D$ can change, set $s_U=b_U$.
* Otherwise take the supremum of the distances from $c_U$ to sites whose membership in the **whole-plane** cluster of zero can change. Take zero for the empty set. Round up from this distance to the levels $r_U,2r_U,4r_U,\ldots$, using $r_U$ as a floor and capping at $b_U$ (adjoin $b_U$ itself).

Call $U$ failed if $s_U<b_U$. On failure varying $U$ has no effect on the cutoff and changes membership only in the ball of radius $s_U$. We use only existence of assignments in these definitions, not a choice of random witnesses for conditioning.

Put $\delta_U=\max(1,||c_U|-D|)$ and for $r=r_U\le t\le b_U$ define
$$
          B_U(t)= (r/t)^{5/4}
                       \left(\frac{t}{\min(t,\max(r,\delta_U))}\right)^{2/3}.
                                                                    \tag{3}
$$
The record $s_U=t$ requires arm events in this annulus with product cost at most $C B_U(t)$. More precisely, up to fixed-factor buffers it requires alternating four arms from $r$ to $\min(t,\delta_U)$ and three polychromatic arms from $\max(r,\delta_U)$ to $t$, omitting empty ranges.

Here are details. For a membership change at distance $\ge t/2$ compare the all-open and all-closed assignments on $U$ with suitable fixed other marks, by monotonicity. In the former assignment a path from zero to the changed site uses $U$. Its parts before first encounter and after last encounter give two open arms across the annulus up to a fixed fraction of $t$. They are disconnected there in the latter assignment, since otherwise the path could bypass $U$. Two such disconnected open arms imply alternating four arms. Indeed in the annulus between two graph-distance cycles at slightly buffered radii take simple open crossings meeting the cycles only at their endpoints. In each of the two resulting quadrilaterals the absence of an open connection between the open sides implies a closed connection between the other two sides by site duality for a triangulated disk. The two closed arms are disjoint since the common sides are open. This justifies the assertion including any annular subranges.

For a change of $A_D$ take the same extremal assignments. The successful path first visits $U$ from zero, and there is a closed circuit of failed-cluster neighbors surrounding zero that must meet $U$, by the outward-ray argument of NEAR-CRITICAL §2 (all possible changes are on $U$). Thus an open arm toward zero and two closed arms from the circuit cross out to a fixed fraction of $b_U$, since zero is far outside this ball. The successful path up to the cutoff uses a site of $U$, so $|c_U|\le D+1+\operatorname{diam}U$. If $\delta_U$ is large relative to $r_U$, then $c_U$ is inside the cutoff by that distance and the path's terminal site is outside the corresponding smaller annulus. The same two-disconnected-arms argument gives four arms up to scale $\delta_U$ capped at $b_U$. This proves the requirements. For $t=O(r_U)$ the bound just costs a constant. All these arms can be tested in unmarked annular regions.

Importantly, (3) still bounds the product cost up to $C_k$ if one punches out a bounded (in $k$) number of fixed-ratio radial bands inside the annulus and requires the arms only on the remaining pieces. Each removed band and each buffer at a cut loses just a constant factor in the powers. The same holds for a one-arm test. We will use this to place additional disjoint tests, not to condition on complete annular colorings.

## 3. Local charges and their summation over scales

For a given record of the $s_U$ let $\mathcal A$ be the inclusion-minimal failed clusters. They are pairwise incomparable. Let $\mathcal C^*$ be the open cluster of zero with every mark forced open, and put
$$
 V^*=|\mathcal C^*\cap\{|y|<D\}|,\qquad
 Z_U=|\mathcal C^*\cap\{|z-c_U|\le s_U\}|,\quad U\in\mathcal A .
$$
There is a deterministic bound
$$
      |\nabla_X f|\le C_k\|g\|_{C^k}\,
                         \frac{V^*}{R^d}\prod_{U\in\mathcal A}
                                              \frac{Z_U}{R^d}.     \tag{4}
$$
If the difference is nonzero then some assignment has $V\ge R^d/2$ without hitting the cutoff, hence $V^*/R^d\ge1/2$. To see the remaining factors, designate one mark from each $U\in\mathcal A$. Fix arbitrary assignments on all other marks. The cutoff does not depend on any designated mark. In the nontrivial case of no hit, the volume as a function of the designated marks is a constant plus a sum of single-bit increments, of sizes at most $Z_U$. Indeed membership at each site is affected by at most the designated mark in its own one of the disjoint balls, regardless of the other assignments. Take these differences by integrating the derivative of $g$ of order $|\mathcal A|$, then sum over the undifferenced assignments with their signs. This proves (4).

For each fixed record,
$$
 \mathbb E_p\left[\mathbf1_{\rm record}
          \frac{V^*}{R^d}\prod_{U\in\mathcal A}\frac{Z_U}{R^d}\right]
   \le C_k (D/S)^2 S^{-a}
         \prod_{U\in\mathcal A}(s_U/S)^d
         \prod_{U\ {\rm active},\,0\notin U}B_U(s_U).              \tag{5}
$$
The constant loss in this estimate, rather than an exponent loss by Hölder, is useful. Expand the counts into a site $y$ of norm $<D$ and sites $z_U$ in the indicated balls. Use the following necessary tests:

1. The annular requirements of §2. Also in all active annuli of clusters containing zero require an open arm from inner to outer radius, truncated at $|y|$ (omit if this is at most the inner radius). A connection from zero to $y$ implies this, and the annuli contain no marked sites. Their product cost is $\lesssim_k(1+\min(S,|y|))^{-a}$. Indeed those clusters form one chain at center zero; their scale intervals cover from one to $S$ up to bounded-ratio gaps, at most $O(k+1)$ in number, by the definitions with factor $M$.
2. At each $z_U$ require a one arm to a small fixed fraction of
$$
         d_U=\max(1,\min(s_U,\operatorname{dist}(z_U,X\cup\{0\}))).
$$
This costs $\lesssim d_U^{-a}$, with a trivial test for bounded $d_U$. In fact zero is outside the much larger ball by separation, so connection to it implies the test. The small balls are disjoint and avoid all marks.
3. At $y$ similarly require a one arm to a small fixed fraction of
$$
    d_y=\max(1,\min(S,\operatorname{dist}(y,X\cup\{0\}\cup
                                                \{z_U:U\in\mathcal A\}))).
$$
The cost is $\lesssim d_y^{-a}$.

To make the full list disjoint, punch radial bands in tests 1 at the distances of each $z_U$ and $y$ from the corresponding centers, and in tests 2 at the distances of $y$ from their centers. Indeed each new ball has radius at most a small fixed fraction of that distance, since every center in test 1 is a leaf, and the $y$ test avoids the $z_U$. Omit trivial bounded-radius tests rather than making a cut at zero. Removing, for instance, factors from $1/4$ to $4$ of the distance with fixed buffers suffices. The remaining necessary tests are on disjoint bits and still have the stated product bound up to $C_k$ by §2. This argument applies for every deterministic choice of the summation sites, including coincidences.

For fixed $z_U$, sum the two $y$ weights by Cauchy–Schwarz, obtaining at most $C_k(D/S)^2 S^{2-2a}$. Indeed for either weight the sum of its squares is bounded by that quantity by integrating within distance $S$ of each of boundedly many centers and bounding by $S^{-2a}$ elsewhere. The sum of the $z_U$ weight over its ball is at most $C_k s_U^{2-a}$. Dividing by the powers of $R^d$ as in (4), and using $S\le R$, proves (5).

Now (3) gives $B_U(s_U)\le B_U(b_U)(b_U/s_U)^{5/4}$. Assign each failed cluster to one member $W$ of $\mathcal A$ contained in it. Clusters assigned to $W$ form a chain, the intervals $[s_U,b_U]$ being disjoint in scale along this chain up to endpoints, all within $[s_W,S]$. Thus
$$
              \prod_{U\ {\rm assigned\ to}\ W}(s_U/b_U)\ge s_W/S .
$$
Pay all the losses in (5) with the corresponding volume terms: the resulting factor for each failure is at most $(s_U/b_U)^{d-5/4}$. Since $d>5/4$, summing over all allowed dyadic levels and the capped level costs a constant per cluster. This proves
$$
 \mathbb E_p|\nabla_X f|
     \le C_k\|g\|_{C^k}(D/S)^2 S^{-a}
                       \prod_{U\ {\rm active},\,0\notin U}B_U(b_U).
                                                                    \tag{6}
$$

## 4. Summing the positions, including marks near the cutoff

Write $\widehat h_U=\min(S,h_U)$, including the formal parent height $S$ after truncation. In (6) bound every factor for $0\notin U$, counting inactive factors as one, by
$$
 C_k\left(\frac{\widehat h_U}{\widehat h_{P(U)}}\right)^{5/4}
        \max\left(1,\frac{\widehat h_{P(U)}}{\max(\widehat h_U,\delta_U)}
                                                   \right)^{2/3}.   \tag{7}
$$
This follows from (3), since on inactive intervals the height ratio is bounded below by a constant depending only on $k$. At each binary merger a center loses to the other center, which survives. Link the losing center $x$ to the winner $w(x)$; these links form a directed tree toward zero. For a fixed nonzero center the intervals during its survival telescope, since $\delta_U$ is constant there. The height at which it loses is at least $|x-w(x)|/(k+1)$ by the diameter bound. Hence the product in (6) is at most $C_k$ times the product, over nonzero marks $x$, of
$$
       \big(\min(S,1+|x-w(x)|)\big)^{-5/4}
       \left(\frac{S}{\min(S,1+||x|-D|)}\right)^{2/3}.             \tag{8}
$$
The additional one in the latter denominator changes only constants.

Uniformly in the parent $w$, the sum of (8) over $|x|\le D+1$ is at most $C(D/S)^2 S^{3/4}$. To see this, within a ball of radius $l$, $1\le l\le S$, about $w$, the number within distance $u$ of the cutoff circle is $O(lu)$ for $1\le u\le l$. This follows by covering an arc of length $O(l)$ in a ball of radius $2l$ by $O(l/u)$ disks of radius $O(u)$, since $l\le D$. Thus the total boundary weight on this ball is $\lesssim l^2(S/l)^{2/3}$ by dyadic summation. At dyadic parent distances $l\le S$ the sum costs at most $C S^{2/3}l^{1/12}$, summable up to $C S^{3/4}$. For the rest cover by $O((D/S)^2)$ balls of radius $S$. This proves the bound.

There are boundedly many labeled tree choices depending only on $k$. Sum from leaves to root, dropping the tree restrictions on positions when taking the upper bound. A marked zero gives no free summation. Thus (6) proves (2). The same argument for $k=0$ uses just the source and $y$ test, with the empty product.

## 5. Exponentially small cost of the cutoff at bounded volume

We need
$$
       R^a\mathbb P_p(A_{KR},\, V\le2R^d)\le C e^{-cK},
                      \qquad K\ge1,                               \tag{9}
$$
uniformly in $p$ for all large $R$. For $|p-p_c|R^{3/4}\ge1$ this follows from (8) of NEAR-CRITICAL: $T=|p-p_c|^{-4/3}\le R$ there, and $(R/T)^a e^{-cKR/T}\lesssim e^{-c'K}$. For the other parameters we give the details of a block argument using [FISHER §§2–4](FISHER.md). Only RSW and one-arm estimates up to fixed multiples of $R$ will be needed.

Use maximum norm boxes in the lattice basis. Take a dyadic $r$ between $R/2$ and $R$. We claim that for each $\eta>0$ there is $c_\eta>0$ such that a given translate of $B_{2r}$ is good with probability at least $1-\eta$. Good means that **every** open path in $B_r$ from the central $B_{r/10}$ to the layer of radius $r$ belongs within $B_{2r}$ to an open component of at least $c_\eta r^d$ sites, with boxes concentric and radii rounded as necessary.

To verify this, use the four rectangles and circuit grid of FISHER §2 with $t=\lfloor r/m\rfloor$ for a sufficiently large fixed $m$. A path as above contains a crossing of one of the rectangles. The proof there with lower representatives gives, except with probability $C e^{-cm}$, that every such crossing cluster is joined to at least $c m$ selected circuits within the enlarged box. This is the crossing estimate **before** imposing a source arm. It uses no critical-only input: the same assertions with uniform constants hold here by §2 of NEAR-CRITICAL. Now condition only on the exterior record of this grid in $B_{2r}$, with strict interiors of outermost circuits hidden, **not** on the crossing estimate. The grouping of selected circuits into components within $B_{2r}$ is determined, by rerouting. In each component with at least $cm$ circuits there is conditional probability $\le e^{-c'm}$ that none of them has interior contribution $\ge c_0 t^d$, by independence and the uniform second-moment lower bound in FISHER §3. There are at most $O(m^2)$ such groups. Combining the two failure bounds proves the claim by taking $m$ large and then $c_\eta$ small. On the crossing estimate, any crossing path is in a group with the required number of circuits, regardless of whether portions of the crossing itself are hidden.

Partition the lattice into squares of side $\lfloor r/50\rfloor$ in these coordinates, and test goodness centered at a nearest central site of each. Dependencies have bounded range on this coarse grid. For $K$ large a path to distance $KR$ yields a nearest-neighbor or diagonal coarse path which, after trimming and erasing loops, has a simple segment of length at least $cK$ with centers all at norm $\ge4r$, and starting in the band from $4r$ to $5r$. Indeed the endpoint norm is at least a fixed positive multiple of $KR$ and one can use the last exit from the inner band. Consider just its first $\lfloor cK\rfloor$ steps for a smaller absolute $c$. For each such visited box the original path, followed back toward zero until first leaving the radius-$r$ box, supplies the path tested by goodness. Out of this segment greedily select a fixed positive fraction of centers with disjoint radius-$2r$ boxes, deterministically from the segment. This is possible by bounded overlap. Each good one contributes $c_\eta r^d$ distinct sites to the origin cluster. Therefore on the event of (9) at most a constant (depending on $\eta$) of the selected boxes are good.

For any fixed coarse segment the selected tests are independent, and also independent of the necessary initial arm of zero to norm $r$, of probability at most $Cr^{-a}$. For $K$ sufficiently large at least half the selected boxes have to be bad. The segment has at most $C_0^{\lfloor cK\rfloor+1}$ possible choices by the bounded number of starts and bounded degree. Taking $\eta$ sufficiently small for the binomial union bound proves (9), and the bounded $K$ case follows from the initial arm estimate (or (8) of NEAR-CRITICAL).

## 6. A smooth approximation at the lattice scale

Take $R=n^{1/d}$, $p=p_c+xR^{-3/4}$ and fix $i\ge0$. Write
$$
       Q_R(x)=R^{a+d(1+i)}\Delta^i q_p(n),\qquad
                         |x|\le R^{3/4}/2 .
$$
This is a polynomial. We know $Q_R\to F_i$ locally uniformly and
$$
          |Q_R(x)|\le C_{i,H}(1+|x|)^{-H}                          \tag{10}
$$
for every $H>0$ by NEAR-CRITICAL. We shall bound every $x$-derivative by some polynomial growth in $|x|$ **uniformly in $R$**. Then rapid decay of derivatives follows by interpolation.

Take $0<h\le1/8$ with $h\ge R^{-1}$. For any fixed integer $m\ge1$ take a smooth signed kernel $\psi$ supported in $(-1,1)$ with integral one and vanishing moments of orders $1,\ldots,m$. Such kernels follow by multiplying a positive bump by a polynomial using the invertible moment matrix. Let
$$
      b_h(v)=h^{-1}\psi((v-1)/h),\qquad
      g_{R,h}(v)=n^i\sum_{l=0}^i(-1)^{i-l}\binom il b_h(v-l/n).
$$
This latter function has support in $[1/2,2]$ for $R$ sufficiently large and norm $\|g_{R,h}\|_{C^k}\le C_{i,k,m}h^{-1-i-k}$ by iterated integration of first derivatives. Put
$$
     P_{R,h}(x)=R^a\mathbb E_p[g_{R,h}(V/n);\ \neg A_{R/h}].
$$
Then uniformly in the full parameter interval
$$
                    |P_{R,h}(x)-Q_R(x)|\le C_{i,m} h^m.           \tag{11}
$$
Indeed (9) allows omission of the cutoff at cost $C h^{-1-i}e^{-c/h}$, taking the test zero at infinity. After shifting indices the resulting expression is
$$
 \frac1n\sum_{u\in\mathbb Z} b_h(1+u/n)\,H(u),\qquad
           H(u)=R^a n^{1+i}\Delta^i q_p(n+u)
$$
on the support of the weights. For $|u|\le n/4$ and any fixed order $j$, $|\Delta^j H(u)|\le C_{i,j}n^{-j}$ by NEAR-CRITICAL (13). Thus
$$
      H(u)=\sum_{j=0}^{m-1}\binom uj\Delta^j H(0)
                      +O_{i,m}(((1+|u|)/n)^m)
$$
for $|u|\le hn$. This discrete Taylor estimate follows by successive summation forward or backward; the polynomial matches the initial differences of orders $<m$, and the $m$th difference of the remainder is bounded by $C n^{-m}$. The absolute sum of the weights is bounded, including the prefactor $1/n$. The integral against $b_h(1+\cdot)$ of the polynomial with $u$ replaced by a real variable times $n$ is $H(0)$ by the moment conditions. Its grid sum differs from that integral by $O_{i,m,L}((nh)^{-L})$ for every fixed $L$: rescale the variable to $u/(nh)$, where the functions are compactly supported with uniformly bounded derivatives, and apply the usual smooth trapezoidal bound (equivalently Poisson summation and integration by parts). As $nh\ge h^{1-d}$, take $L$ sufficiently large. This proves (11).

For $|x|\le 2R^{1/4}$ one has $S=R/\max(1,|x|)^{4/3}$ tending uniformly to infinity. Consequently (2), with $K=1/h$, gives
$$
 \left|\frac{d^k}{dx^k}P_{R,h}(x)\right|
      \le C_{i,k,m}(1+|x|)^{B_k} h^{-3k-3-i}                      \tag{12}
$$
for some $B_k$ (one can take $4(k+1)$). Indeed the conversion factor is $R^{a-3k/4}S^{3k/4-a}$ and $D/S=(R/S)/h$. No derivatives of the cutoff are involved.

## 7. Interpolation and conclusion

Fix $j\ge1$. For any smooth $U$ the elementary forward interpolation bound, for step $e>0$, is
$$
 |U^{(j)}(x)|\le C_j\left(e^{-j}\sup|U|+
                                      e\sup|U^{(j+1)}|\right),     \tag{13}
$$
using just $[x,x+je]$; take a $j$th difference with step $e$ and use Taylor's theorem. The backward version also holds.

Work first on $|x|\le R^{1/4}$. Use dyadic $h$ from $1/8$ down to $h_*$ in $[R^{-1},2R^{-1})$. For successive approximants take $U=P_{R,h}-P_{R,h/2}$ and $e=h^b$ in (13). By (11)–(12),
$$
 |U^{(j)}(x)|\le C_{i,j,m}(1+|x|)^{B_{j+1}}
                       \left(h^{m-bj}+h^{b-3(j+1)-3-i}\right).
$$
Choose the integer $b$ greater than $3(j+1)+4+i$ and also greater than $2d(j+1)+1$, then $m>bj+1$. This bound is summable; for the first approximant use (12) directly. For $U=Q_R-P_{R,h_*}$ use (13) with the same rule and the additional crude bound $|Q_R^{(j+1)}|\lesssim_{i,j} R^{2d(j+1)}$. Indeed $q_p(n+l)$ has degree at most $7(n+l)$ by summing the probabilities $p^{n+l}(1-p)^{|\partial C|}$ over possible origin clusters $C$ with external site boundary $\partial C$, since $|\partial C|\le6(n+l)$. Apply the polynomial Markov inequality iteratively to (10) on the full parameter interval of length $R^{3/4}$. The chosen $b$ absorbs this extra term. We obtain a polynomial bound in $1+|x|$ uniform in $R$ for $Q_R^{(j)}$ on the central range.

For $|x|\ge R^{1/4}$ apply the same polynomial Markov inequality on the interval of the same sign from $|x|=R^{1/4}/2$ to the endpoint of the full parameter interval. By (10) its supremum decays faster than any power of $R$. This gives the polynomial bound globally (and rapid decay on this outer range). Finally apply (13) to $Q_R$ with $e=(1+|x|)^{-B}$, using an inward step near endpoints. The polynomial bound for $Q_R^{(j+1)}$ and (10), taking $B$ sufficiently large for each requested decay order and then $H$ sufficiently large, imply
$$
             |Q_R^{(j)}(x)|\le C_{i,j,H'} (1+|x|)^{-H'}
                              \quad\text{for every }H'>0.          \tag{14}
$$

Compactness on bounded intervals and identification by integration now give $F_i\in C^\infty(\mathbb R)$ and locally uniform convergence of all derivatives $Q_R^{(j)}\to F_i^{(j)}$. The bound (14) passes to the limit and gives the weighted uniform convergence on the growing intervals. Translating the derivatives in $x$ back to $p$ proves (1).
