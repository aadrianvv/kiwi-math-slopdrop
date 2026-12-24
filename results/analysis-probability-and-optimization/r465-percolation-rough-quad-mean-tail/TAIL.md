# A sharp lower tail for crossing spectra on rough quads

We give the triangular-site case of [Garban–Pete–Schramm (GPS), *The Fourier spectrum of critical percolation*, §11 Question 7](https://arxiv.org/pdf/0803.3750#page=92). The quad is arbitrary, with the exact crossing convention of GPS §2.1. The result is about the small nonzero spectral size, not the small size of the pivotal set.

## 1. Statement and route

Use [MEAN](PROOF.md) and [CAPACITY](../r414-percolation-polar-sets/CAPACITY.md), in particular their conventions for $P,S$ and $m(b)=b^2\alpha_4(b)$. For **critical triangular-site percolation**, any fixed Jordan quad $Q$, all sufficiently large $R$ and integers $n\ge1$,
$$
             \mathbb P(0<|S_{RQ}|\le n)
                       \asymp_Q \min(1,n^{2/3}R^{-1/2}).            \tag{T1}
$$
In particular when the cutoff is comparable to $m(b)$, $1\le b\le R$, the probability has order $(b/R)^{1/2}$. This is the sharp tightness of GPS Theorem 1.1, by the mean theorem and the sharp arm inputs below. We use integer inclusive cutoffs to avoid a vacuous strict inequality at a microscopic threshold. We do not prove the square-bond upper bound here.

GPS Theorem 1.1 concerns squares, and their Theorem 7.4 gives a qualitative tightness result for general quads. We use the dynamical method of [Tassion–Vanneuville (TV)](https://arxiv.org/pdf/2011.04572), not a generalization of the GPS lower-tail covering argument. The main new issue is to make boundary contributions summable even when arbitrarily many sheets of the boundary can cut a single tile. Three ingredients are:

* the compulsory-patch count and corner gate ordering in MEAN;
* a conditional probability estimate on many annuli for one noised copy, leaving the first free for the patch count;
* two gains for a deterministic slit: a winding loss for two arms, and control of microscopic pinches in an otherwise three-arm test.

Use the static estimates, uniformly for $1\le b\le u$,
$$
              \alpha_j(b,u)\asymp (b/u)^{\beta_j},
        \qquad (\beta_2,\beta_3,\beta_4)=(1/4,2/3,5/4).             \tag{T2}
$$
Here types are polychromatic for two and three arms and alternating for four. These follow from quasi-multiplicativity and [Du–Gao–Li–Zhuang, Theorem 1.3 and (1.6)](https://arxiv.org/pdf/2205.15901#page=4), with ordinary fixed-scale comparisons. In particular $m(b)\asymp b^{3/4}$. We use fixed factors of slack when changing annulus shapes, centers by bounded lattice errors, or radii at lattice rounding. Constants in the proof can depend on fixed geometric ratios but not on $Q$'s boundary detail beyond the disk bounds in MEAN, except for the lower bound, which uses a fixed bulk patch.

## 2. The lower bound

In a fixed positive-area bulk square, take a disk $B$ of radius $u$ small relative to $R$ but larger than a suitable constant. At least one bit of an inner disk of radius $u/10$ is pivotal with probability $\gtrsim\alpha_4(u,R)$, by the bulk first and second moments as in [CAPACITY §1](../r414-percolation-polar-sets/CAPACITY.md). In particular the event that changing the inner bits can change the crossing has at least this probability.

In disjointly buffered radii between $u/4$ and $3u/4$, use an open circuit event $A$ around the inner disk and a closed circuit event $C$ around it. Each has probability at least a constant. Couple the configuration with one above it having law conditioned on $A$ and one below it conditioned on $C$, keeping the exterior of $B$ fixed. This is possible by association and monotone coupling on the finite product space (couple each to the original, then conditionally independently given the original). If the inner bits are active in the original configuration, both white target paths reach the inner disk in one completion and both black target paths in another. Thus in the upper copy the open circuit joins the white paths, and in the lower the closed circuit joins the black paths. Use strict black paths as in MEAN §7, or its sign-preserving polygonal approximation. Otherwise monotonicity still orders the two crossing values. For the sign $f$,
$$
              \mathbb E[f\mid A]-\mathbb E[f\mid C]\gtrsim\alpha_4(u,R).
$$
Cauchy–Schwarz applied to $\mathbb E[f\mid\omega_B]$ and Parseval imply
$$
     \mathbb P(\varnothing\ne S\subset B)
          =\operatorname{Var}(\mathbb E[f\mid\omega_B])
          \gtrsim \alpha_4(u,R)^2.                                 \tag{T3}
$$
Use whole tiles with bounded margins in all disk conventions. For $x\in B$, the Boolean derivative is the pivotal indicator, so
$$
 \mathbb P(x\in S,\ S\subset B)
   =\mathbb E[\mathbb P(x\in P\mid\omega_B)^2]
   \lesssim \alpha_4(u,R)\alpha_4(R).
$$
Indeed the conditional probability is at most $C\alpha_4(u,R)$ by the independent outer four-arm annulus, and its mean is at most $C\alpha_4(R)$. Summing and using Markov shows that at least a fixed fraction of (T3) is obtained on $|S|\le C_1m(u)$, for a suitable constant $C_1$. Pack $\gtrsim (R/u)^2$ disjoint such disks; the nonempty containment events are disjoint. Taking $u$ a small fixed multiple of $\min(R,n^{4/3})$ gives the lower bound, and for bounded $n$ sum $\mathbb P(S=\{x\})=\mathbb P(x\in P)^2$ over the bulk.

## 3. Conditioning one noisy copy

Write $\omega'$ for the result of independently resampling each site of $\omega$ with probability $\theta\in(0,1]$, and set
$$
                               r=\theta^{-4/3}.
$$
The sensitivity length in [TV (2), Theorem 1.4](https://arxiv.org/pdf/2011.04572#page=6) is comparable to $r$ by (T2). The probability of four alternating arms to distance $s$ in both copies from a fixed inner scale is at most
$$
                    C\alpha_4(s)\min(1,(r/s)^{5/4}).                \tag{T4}
$$
For $s$ much larger than $r$, use a one-copy four-arm event to scale $r$ and the TV two-copy bound beyond a sufficiently large constant times $r$, with disjoint annuli. Otherwise the one-copy estimate suffices.

Here is a second consequence of noise sensitivity that we need. For **fixed** ratio $L$ and a fixed standard two- or polychromatic three-arm event $E_w$ in a square annulus of radii $w,Lw$,
$$
 \|\mathbb P(\omega'\in E_w\mid\omega)-\mathbb P(E_w)\|_k\longrightarrow0
                 \quad(w/r\to\infty),                              \tag{T5}
$$
for every finite $k\ge2$. We recall a justification so (T5) is not confused with merely a constant-factor dynamical estimate. For a single fixed quad at scale $w$ the $L^2$ assertion follows from GPS Theorem 7.4: the squared norm is the sum of the nonconstant Fourier masses times $(1-\theta)^{2|S|}$, and $\theta m(w)\to\infty$. For a bounded Boolean function of finitely many such crossings, use the two conditionally independent noised copies. Denote that function by $h$ and let $g$ be a sufficiently large multiple of the sum of the crossing indicators. Both $g+h$ and $g-h$ are increasing, since changing the crossing vector upwards changes the sum by at least one unless the vector is unchanged. Apply association to their conditional expectations given $\omega$; this bounds the variance of the conditional expectation of $h$ by that for $g$, which tends to zero. For fixed annuli the arm indicators are approximable in $L^2$, as the mesh goes to zero, by such finite functions with arbitrarily small error. This is the scaling-limit statement in [Garban–Pete–Schramm, *Pivotal, cluster and interface measures*, Lemma 2.9 and §2.3](https://arxiv.org/pdf/1008.1378#page=22): use a countable generating family of regular quad crossings, approximate the limiting indicator by a finite cylinder, and use convergence in probability of the arm and fixed regular crossing indicators in a coupling with almost sure quad-space convergence. Conditional expectation contracts $L^2$; boundedness gives all fixed $k$. We may center the standard annulus at a nearest lattice point, using translation invariance. Standard annuli inside slightly larger test annuli suffice throughout.

We will use (T5) only with $L,k$ fixed before taking the cutoff on $w/r$. In particular, if the second copy requires full-plane two arms from $b$ to $u$, $b\ge r$, its conditional probability has $L^k$ norm
$$
                         \le C_{\delta,k}(b/u)^{1/4-\delta}          \tag{T6}
$$
for any fixed small $\delta>0$. Test on disjoint annuli of radii $w,Lw$ separated by fixed-factor gaps, starting at $w\ge C_{k,L} b$. By (T5) and (T2) each conditional probability has norm at most $C L^{-1/4}$, with $C$ independent of $L$; the conditional probabilities multiply, and their norms multiply too since they depend on disjoint original bits. Take $L$ sufficiently large for the fixed-factor gaps and constants to cost at most $\delta$ in the exponent. Loss of finitely many end scales is absorbed in $C_{\delta,k}$.

## 4. A deterministic slit costs a power for two arms

Consider two opposite-color arms from $b$ to $u$ in the full plane with the white arm required to avoid a given deterministic crosscut of the annulus from inner to outer rim. Then for some $\zeta>0$ the probability is at most
$$
                          C(b/u)^{1/4+\zeta}.                      \tag{T7}
$$
Here we work with geometric paths; we can take them in the interiors of their color sets, with slack at both rims. In our application the avoided crosscut lies outside the polygonal disk. The proof also allows a separately specified crosscut in each of the disjoint intermediate rings used below.

In this section only take the disks $H_v$ of [Schramm–Steif (SSt), Appendix A](https://arxiv.org/pdf/math/0504586#page=50), the union of the hexagons meeting the disk of radius $v$, centered at a lattice point. The tests $A(v)$ below are their $A_2(b,v)$ and their probabilities are comparable to (T2). For the strip hookup of CAPACITY §3 use ordinary angular coordinates and signed radial distance from the circle: the tile rim is within a bounded lattice error of that circle, so exactly the same separated strips work. The winding tests in the intervening bands use Euclidean circles. We may round radii inward and outward by fixed factors and increase the inner cutoff to a fixed constant. Use potential insertion scales $b_i$, in geometric progression with a large fixed ratio, say $2^{12}$, with $b_1\ge 100 b$ a fixed multiple of $b$, and $b_i\le u/100$ up to the last scale. In the band of radii $2b_i$ to $8b_i$, choose one portion of the deterministic crosscut crossing the band. According to the sign of its angular increment from inner to outer boundary, forbid a simple **black** crosscut having angular increment at least $8\pi$ in magnitude with the opposite sign (choose either if zero). Use the same annulus boundaries for measuring both crossings. The forbidden event is denoted by $B_i$. Disjoint crosscuts of a round or regular hexagonal annulus have angular increments differing by at most $2\pi$, by lifting the annulus to the strip and ordering the ends. Hence any white path disjoint from the slit must meet such a black crossing. Small radius margins can be taken so the angular test is in a geometric annulus and the entire event is supported strictly between $b_i$ and $10b_i$.

Write $A(v)$ for the unrestricted two-arm test from $b$ to $v$, $F_i=\bigcap_{j\le i}B_j^c$, $F_0=\Omega$, and
$$
        Z_i=\mathbb P(A(u)\cap F_i)/\alpha_2(b,u),\qquad
        U_i=\mathbb P(A(b_i)\cap F_{i-1})/\alpha_2(b,b_i),\qquad U_0=1 .
$$
Unrestricted exterior arms and quasi-multiplicativity give $Z_{i-1}\le C U_i$. We claim
$$
        Z_{i-1}-Z_i\ge c (U_i-\tfrac14 U_{i-1})                     \tag{T8}
$$
for some fixed $c>0$. This suffices: $Z_i+(c/2)U_i$ contracts by a fixed factor from $Z_{i-1}+(c/2)U_{i-1}$, by subtracting at least $(c/2)U_i+(c/4)U_{i-1}$. Thus avoidance through all scales costs a positive power.

Here are details of the insertion in (T8). Reveal up through radius $b_i/4$, including the earlier forbidden-band tests. Explore the interfaces running from that rim across to radius $b_i$. On $A(b_i)$ there are at least two such through interfaces. In SSt notation their least tip distance on the outer rim is $s(b_i/4,b_i)$. The estimate in [SSt Lemma A.2](https://arxiv.org/pdf/math/0504586#page=51) is **unconditional**: for fixed $a\in(0,1)$,
$$
      \mathbb P\{s(a v,v)<\tau v\}\le C(a)\tau^{c_0}
$$
for every $v,\tau>0$ (here $a=1/4$ and $b_i/4>1$). We do not apply it conditionally on earlier arms. The bad-tip test uses only the new annulus with at most a bounded lattice margin, so
$$
 \mathbb P(A(b_i)\cap F_{i-1}\cap\{\text{bad tips}\})
       \le C(1/4)\tau^{c_0}\,\mathbb P(A(b_i/8)\cap F_{i-1}).
$$
The factor on the right involving $F_{i-1}$ is at most $C_* U_{i-1}\alpha_2(b,b_i)$: for $i>1$ drop the most recent forbidden-band constraint and shorten to $b_{i-1}$; for $i=1$ use (T2). Here $C_*$ depends on fixed scale ratios only. First fix the ratios, then take $\tau$ with $C(1/4)C_*\tau^{c_0}\le1/4$, then take the absolute inner cutoff large for the strips. The eventual hookup cost may be small depending on $\tau$ but it multiplies **both** terms in (T8).

On the remaining event the two colors reaching the terminal rim from the initial test have separated attachable exposed chains, one of each color. This uses exactly the channel replacement in CAPACITY §3: trace the two arms from the originally tested region up to their last departure from the starting disk. Earlier excursions returning to it can use the exposed channel backs or revealed returning caps. Their final legs occupy distinct through channels of opposite colors. Thus the revealed data suffice to identify a usable pair even if the arms originally witnessing $A(b_i)$ used unqueried cells. Attach the two chains in the unqueried tips and free exterior by the bent strips there. Continue in parallel through two disjoint spiral tubes, winding for example six turns of the prescribed sign across the test band, then going to prescribed separated ports. Such tubes have a fixed positive relative width: in log-radius and angular coordinates they can be taken around parallel straight segments a half turn apart, with straight end collars and a little radial slack. A crossing of the black tube forces $B_i$: take a simple subcrossing between the exact circles; the lift of the narrow spiral strip fixes its angular displacement within a small error of six turns. Finally attach opposite-colored outer arms from this fixed-factor band to $u$, at cost at least $c'\alpha_2(b_i,u)$, by ordinary separation, RSW and the straight-end gluing in CAPACITY §3. All these demands together have conditional probability at least a fixed multiple of $\alpha_2(b_i,u)$ on the good revealed data. This proves (T8) by quasi-multiplicativity. In particular no lower estimate conditional on the *absence* of earlier winding, with no allowance for badly separated arms, is being assumed.

## 5. A one-color component avoiding a slit: the pinch estimate

Here $L$ is a large fixed number and $w$ is large. Consider the extended square annulus
$$
                  w/4\le |z|_\infty\le4Lw
$$
and a deterministic simple polygonal slit from inside to outside, in general position with the lattice. Suppose an open component traverses this annulus without meeting the slit: that is, the component of the open set **in the whole annulus**, not with the slit removed, misses the slit. We claim that, except for an event of probability $\le C_L w^{-c}$, this implies the ordinary three-arm event of type one open and two closed in an intermediate annulus with comparable radii. Either color may be called open. No length or regularity bound on the slit is used.

Take a whole-cell annulus with rims near $w,Lw$. If two disjoint closed arms cross it, the conclusion follows using the open traversal, after trimming by fixed factors. Otherwise, by the vertex form of Menger's theorem on the graph of closed hexagons, deleting at most one closed hexagon suffices to block all closed radial crossings. Equivalently, by opening that hexagon if necessary we obtain an open circuit winding around the center, by planar duality. Use a simple polygonal circuit through cell centers. It meets the original open traversal and therefore, except for the possible changed hexagon $v$, is in the specified open component. Indeed its open cells other than $v$ are connected along the rest of the circuit, and the original open traversal intersects the circuit away from the closed cell, in the original colors. Since the circuit has odd intersection number modulo two with the slit, $v$ is necessary and all intersections are there. In particular all other cells of the circuit miss the slit in their interiors. This is the pinch event to be bounded.

Cover the middle annulus by $O_L(1)$ small patches with typical radius $h/100$, $h=w/100$, each inside a disk $B_{h/2}(p)$ contained in the extended annulus, with balls in the maximum norm. Choose auxiliary boundaries in general position; the slit ends are outside these disks. For a pinch with $v$ in such a patch, the two branches of the circuit leaving $v$ reach the outer part of this disk on **different sides** of the slit. More precisely their first open neighbor centers lie in different components of the disk minus the slit. Otherwise join them there: the little circuit arc via $v$ and this join give a closed walk in the disk with odd intersection parity with the slit, impossible because both slit ends are outside. The branches stay in those respective components until their first exits; the winding circuit has to leave the disk since it surrounds the origin.

Consider the configuration after opening $v$, an operation preserving the individual-configuration weight at this fixed site. We specify exactly the local event this gives. Put $D_p=B_{h/2}(p)$. Cut $D_p$ along the slit, and let $K$ range over the closures of the complementary components, with $W_K=K\cap\text{slit}$. For the patch size, take $t=h$, $s=s_0=2^9$ and $q$ a nearest fine center to $v$ as in MEAN §4. Thus $q\in B_{h/32}(p)$ for large $w$, and the entire cell $v$ lies in $B_q=B_{16s_0}(q)$. Choose the component containing one of the two neighbor centers and follow that branch to its first exit from $D_p$. The branch stays there up to this exit, even if other portions of the slit return into $D_p$ many times. Its start can be connected in the open color to $W_K$ in $v$: follow the short center segments from this neighbor via $v$ toward the other neighbor up to the first slit contact. Such contact exists by odd parity, is in the interior of $v$, and is on the boundary of the chosen component. For $F$ take the open component in the outer band $K\cap\{h/8\le |z-p|_\infty\le h/2\}$ containing the **last** traversal ending at the first disk exit. It joins the two rims and is unchanged by the flip, which is far inside the band.

Every open path in $K$ from $W_K$ to $F$ must now meet $B_q$. Otherwise, before the flip that path could be continued inside the unchanged $F$ to the original circuit branch, in the extended annulus, connecting the slit to the original open component. This contradicts the hypothesis. These are both activity conditions of MEAN §4. Its proof applies to **all** these components together. Indeed the slit is a simple polygonal arc whose ends are outside $D_p$; with transverse cuts at the disk rim it gives finitely many disjoint proper crosscuts. Only the following properties are used: each component meeting our patch is polygonal, every exit in the interior of $D_p$ must meet its $W_K$, and different components can meet there only on the slit. In particular the local splice argument still applies if $W_K$ has several arcs. The BK argument in the middle of the band is unchanged: an attempted same-tile join either connects two terminals in their component, or first hits the slit, impossible for terminals supporting activity. Thus even with the multiplicity of active pairs $(q,K)$, bounded in MEAN by $J\sum M_r$, for every $\epsilon>0$
$$
       \sum_{q,K}\mathbb P(q\text{ active in }K)\le C_\epsilon h^\epsilon.
$$

The extra event is independent at the level of **hexagon bits**. Fix a site $v$, hence $q$, and a component closure $K$ before testing any colors. Its activity is measurable on the cells whose closed hexagons intersect $K$. From a neighbor of $v$ on the other branch there must be an open arm to distance $h/10$ using only cells whose closed hexagons **miss** $K$ and the slit. To see this, follow that branch only up to the first such distance. All its cells after $v$ are strictly inside $D_p$ and within the extended annulus, with room for the bounded cell margin. They belonged to the original open circuit minus the defect, so meeting the slit in a cell interior was impossible. The slit has no endpoint here, misses tile vertices and crosses edges transversely. Thus a closed hexagon meeting the slit would have its interior meeting it as well. Each of these entire connected hexagons consequently lies in the other open component of the slit complement and misses the closure $K$. No assumption is needed about disjoint bit supports of two **whole** slit-side events. The event asking only for this one arm on the allowed cells, from any of the at most six neighbors, is independent of activity in $K$ and has probability $\le C h^{-c_1}$ by the full-plane one-arm bound. Sum over $v$ (boundedly many per $q$), $q,K$, and the finitely many patches, choosing $\epsilon<c_1$. This proves the claim. In particular an arbitrarily thin slit through a **single** closed tile has not been treated as two disjoint closed arms.

As a consequence, for $s\le t$ the following second-copy test has conditional probability with $L^k$ norm
$$
                   \le C_k\min\{1,(\max(s,r)/t)^{3/5}\}.             \tag{T9}
$$
Test the existence of such a slit-avoiding component in the second copy in each of the disjoint extended annuli from scales $w\ge C_{k,L}\max(s,r)$ up to $4Lw\le t/32$, using a **fixed** choice of open color and deterministic slit for each annulus. Centers may be fixed nearest lattice points. Indeed the fixed-ratio three-arm event has conditional norm at most $C L^{-2/3}$ by (T2),(T5), using a trimmed standard annulus. The pinch event has conditional norm at most $(C_L w^{-c})^{1/k}$ by Jensen. First fix $L$ so large that the constants and fixed gaps in multiplying bounds $C' L^{-2/3}$ over scales in ratio $32L$ leave exponent at least $3/5$; then take $C_{k,L}$ large enough. The events use disjoint sets of bits of the two-copy coupling across the scales. The estimate also holds for a union over the two possible fixed color choices, with a changed constant.

## 6. Two-time pivotal bound

For the crossing let
$$
       D(\theta)=\sum_x\mathbb P(x\in P(\omega),\ x\in P(\omega')).
$$
We prove
$$
                           D(\theta)\le C R^{-1/2} r^{5/4}.         \tag{T10}
$$
If $r\ge R$ the mean bound suffices. For $r\le R$ work first in the polygonal disks of MEAN §2, uniformly. Use the bit layers $s$, constants $s_0,A,T$, scales and coarse and fine centers $p,q$ in MEAN §§5–6. For $s>T/A$, (T4) in a fixed relative bulk gives (T10) after summing over $O(R^2)$ locations. Suppose $s\le T/A$.

For a common pivotal, perform the odd-component selection of MEAN §5 in both copies. Use the **smaller** selected radius $t$, calling the copy that gave it the first copy; both orders may be summed by symmetry. Retain its orientation and ordered gate class. The following three tests have disjoint spatial supports; within each test the two copies may of course be correlated.

**Inner.** Use (T4) inside radius $s/10$ around $x$, since an interior pivotal forces four arms. At $s=s_0$ use the trivial bound with an adjusted constant. Thus the cost is at most
$$
                              C a(s)\min(1,(r/s)^{5/4}).            \tag{T11}
$$

**Middle.** For the first copy in the one-side case use $G=G_q$ of MEAN §5, measurable outside the inner test and inside $B_t(p)$. It can be used without knowing which of the bits near $q$ was the pivotal. The comparison by Harris there, and MEAN (4), give
$$
                         \sum_q \mathbb P(G_q)\le C_\epsilon (t/s)^\epsilon.
$$
For the second copy we require only (T9). Here is why it is necessary when $t>As$. Its selected one-side radius is at least $t$, since a two-side stopping choice would have radius $As$. On the same nested chain, the odd component at $t$ therefore also has just one accessible side: it is contained in the selected component and contains an intersection, hence meets the boundary. Use the corresponding color, which need not be the first copy's color. As in MEAN §5, inside that component choose an odd subcomponent $K'$ of $D\cap B_{t/2}(p)$, and a passage giving an open arm to an outer-band terminal $F$ with no open path in $K'$ from the accessible side $W$ to $F$ avoiding $B_q$. These are assertions about this copy's own orientation and witness, not about the first-copy event $G_q$.

Take the suffix of the passage after its last visit to $B_q$, continuing to $F$. It traverses every extended annulus of (T9) around $q$ (or a nearest lattice point), with that entire annulus disjoint from $B_q$ and strictly inside $B_{t/2}(p)$. Choose one such traversal. Its full-plane open component **within the annulus** misses $\partial D$ and cannot leave $D$. Indeed, if there were a path in this component from the traversal to the boundary or exterior, take its first boundary hit, allowing also a hit at the start. Up to and including that hit it stays in $D\cap B_{t/2}(p)$ and starts in $K'$, so it stays in the **same** component $K'$. The hit must be on $W$, since $K'\cap\partial D\subset W$. Reverse this piece, then follow the suffix from the joining point to $F$. This gives an open path in $K'$ from $W$ to $F$ missing $B_q$: the reversed piece misses it by the annulus choice and the continuing suffix misses it by the last-visit choice. This is impossible. All the paths just used are geometric paths in the open color interiors; any first boundary contact is allowed at the starting side, and no passage between two sheets through a common tile has been assumed. The suffix outside $B_q$ has its original color regardless of the pivotal bit state.

In particular this crossing component misses a deterministic slit in the exterior of the polygonal disk. Such a slit exists since the inner radius exceeds a large multiple of $s$, a boundary point is within $3s$ of $q$, and the exterior is open and connected. Take a simple polygonal path there from inside the inner rim to beyond the outer one and perturb generically. Thus the second-copy test is necessary, with no dependence of the slit on the percolation realization.

Given the first copy, use Hölder with exponent $k$ for the conditional probability in (T9). Summing over $q$ and using that there are $O((t/s)^2)$ centers, the entire middle cost summed over $q$ is at most
$$
 C_{\epsilon,k}(t/s)^{\epsilon+2/k}
                              \min\{1,(\max(s,r)/t)^{3/5}\}.        \tag{T12}
$$
For $t=As$ use the same bound trivially by changing the constant; there are boundedly many fine centers. This includes all two-side cases. Notice that the first-copy activation need not be preserved under noising or monotone as a function of exterior configurations. The conditional norm is used before the sum, not a claim of uniform decorrelation given arbitrary bits.

**Outer.** Write $b=\max(t,r)$. If $b$ is a sufficiently small fixed multiple of $R$, both copies must have two opposite-color arms from scale $10b$ to a fixed multiple of $R$ about $x$. Indeed the two crossings in the two pivotal states meet in the bit tile and each has at least one far endpoint by separation of opposite sides. Their arms are present outside that tile in either state. They stay in the disk and hence avoid a deterministic exterior slit, available as above. Use (T7) for the first copy, and (T6) for the second copy **without** the slit, using Hölder as for (T12). The joint cost is at most
$$
               C_{\delta,k}(b/R)^{(1/4+\zeta)(1-1/k)+1/4-\delta}.
$$
For $b$ comparable to $R$ use the same estimate trivially. There is also the ordered gate test of MEAN §6, with probability at most $(1-c)^j$ if $j$ deterministic gates remain beyond $p$ in its class. It concerns only the first copy. These two outer tests need not be independent. Bound the intersection by the geometric interpolation of their bounds, giving a sufficiently small fixed weight to the gate bound. First choose $\delta$ small and $k$ large, then this weight small but positive. Thus, summed over $p$ using the geometric series, the outer cost is at most
$$
                          C(b/R)^{1/2+\lambda}                     \tag{T13}
$$
for a fixed $\lambda>0$. At $t=T$ there are only boundedly many coarse positions. All outer tests are outside $B_t(p)$ with margin. All three displayed costs are uniform over the relevant locations; the outer bound before summing over $p$ uses only $j,t,r,R$.

Multiplying (T11)–(T13), with $O(s^2)$ bit centers per $q$, bounds the contribution at $s,t$ by
$$
 C\, s^{3/4}\min(1,(r/s)^{5/4})
       (t/s)^\nu
       \min\{1,(\max(s,r)/t)^{3/5}\}
       (\max(t,r)/R)^{1/2+\lambda},
              \qquad \nu=\epsilon+2/k .
$$
We may take $0<\lambda<1/20$, $\nu<1/40$ by increasing $k$ and shrinking the other exponents if needed. For $r\le s\le t$ divide by $r^{3/4}(r/R)^{1/2}$; the residual factors are $(s/t)^{1/10-\nu}(t/R)^\lambda$. For $s\le r\le t$ they are $(s/r)^{3/4-\nu}(r/t)^{1/10-\nu}(t/R)^\lambda$. For $s\le t\le r$ they are $(s/t)^{3/4-\nu}(t/r)^{3/4}(r/R)^\lambda$. Each dyadic double sum is bounded. This proves (T10). The exact Boolean approximation of MEAN §7 transfers it to the Jordan quad simultaneously for both copies.

## 7. Recovering the spectral tail

For the monotone sign, Parseval gives
$$
  -\frac{d}{d\theta}\operatorname{Cov}(f(\omega),f(\omega'))
     =\sum_{B\ne\varnothing}|B|\widehat f(B)^2(1-\theta)^{|B|-1}
     =D(\theta),
$$
since the discrete derivative at a bit is its pivotal indicator. Thus (T10) and $r=\theta^{-4/3}$ yield
$$
     \operatorname{Cov}(f(\omega),f(\omega'))
                  \le C R^{-1/2}\theta^{-2/3}
$$
by integrating to $1$. With $\theta=1/(2n)$ this bounds a fixed multiple of the mass on $1\le |S|\le n$, proving (T1).
