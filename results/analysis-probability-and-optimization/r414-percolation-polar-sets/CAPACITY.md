# Capacity of deterministic targets for planar percolation

We work in the bulk of critical triangular-site and square-bond percolation. For every set of bits, however irregular, the probability of being hit by the spectral sample and that of being hit by the pivotals of a crossing are both comparable to the same four-arm capacity. The separate question about **containment** in arbitrary families of sets needs more than hit comparability.

## 1. Statement and inputs

Use the conventions of [Garban–Pete–Schramm (GPS), *The Fourier spectrum of critical percolation*, §§2, 8.2, 10, 11](https://arxiv.org/pdf/0803.3750). Take critical site percolation on the triangular lattice or bond percolation on the square lattice, at parameter $1/2$. For a fixed Jordan quad $Q$ let $f=f_{RQ}$ be the $\{-1,1\}$ sign of its open crossing at scale $R$, in lattice units. The two target arcs are called west and east, the other two north and south (topological labels). Write $P$ for the pivotal bits, and $S$ for the spectral sample, of law $\mathbb P(S=F)=\widehat f(F)^2$ in the orthonormal product basis. Identify bits with tile centers, i.e. sites or edge midpoints. Let
$$
 a(r)=\alpha_4(r),\qquad
 C_r(A)=\left[\inf_\nu\sum_{x,y\in A}
        \frac{a(|x-y|)}{a(r)}\nu(x)\nu(y)\right]^{-1},                  \tag{1}
$$
where $\alpha_4$ is the alternating four-arm probability with fixed admissible microscopic inner radius as in GPS; put $a=1$ below this radius. The infimum is over probability vectors on a finite set $A$; use $C_r(\varnothing)=0$. The norm, bounded lattice scale conventions and fixed factors in $r$ affect only comparison constants. The subscript normalizes the capacity; the kernel is not cut off at $r$.

**Theorem 1 (two hit estimates).** Fix a compact $K\subset\operatorname{int}Q$. Uniformly for all large $R$ and all $A\subset RK$ of bits,
$$
       \mathbb P(S\cap A\ne\varnothing)
             \asymp C_R(A)\asymp\mathbb P(P\cap A\ne\varnothing).       \tag{2}
$$
The constants may depend on $Q,K$; in a square they are uniform over translations in a fixed relative bulk. The result for $P$ also holds separately with either crossing sign required in the probability.

This copy contains only the discrete capacity estimates used in the main proof. No equality in law of pivotal and spectral samples is claimed.

**Standard input.** We use RSW, product association, planar crossing duality, arm separation and quasi-multiplicativity as in [Schramm–Steif (SSt), Appendix A](https://arxiv.org/pdf/math/0504586#page=50) and GPS §§2–3. In particular, for $1\le r\le R$ and absolute $c,C,\epsilon>0$,
$$
 c(r/R)^{2-\epsilon}\le\alpha_4(r,R)
              \asymp a(R)/a(r)\le C(r/R)^{1+\epsilon},              \tag{5}
$$
with the usual bounded-radius adjustments. When four alternating arms cross an annulus, requiring separated prescribed landing sectors, with straight continuations in narrow corridors for a fixed factor at each end, costs only a constant in the unconditional arm probability (SSt Appendix A including Remark A.7 and the inward version). We recall the actual extension procedure below. In the bulk,
$$
 \mathbb P(x\in P)=\mathbb P(x\in S)\asymp a(R),\qquad
 \mathbb P(x,y\in P)=\mathbb P(x,y\in S)
                                \lesssim a(R)a(|x-y|).              \tag{6}
$$
Here the spectral identities are GPS (2.13). For the first bound extend four arms at a bit through fixed disjoint tubes to the boundary arcs, using the opposite crossing in the other bit state. For the second use disjoint four-arm annuli at $x,y$ up to a constant times their separation and outside both up to a fixed bulk radius, then (5); well-separated points on the macroscopic scale need only the two inner annuli. Uniformity on compact interiors follows by a finite cover: one may take the terminal tubes to cross clear through the target arcs, using a plane homeomorphism extending the quad coordinates. Each such finite collection of **fixed-width** tubes can be implemented with finitely many rectangles by compactness, including a short straight radial piece inside the bulk. Taking the coloring of a pivotal bit fair shows that either sign has half the one-point probability. The second moment method applied to $\sum\nu(x)\mathbf1_{\{x\in S\}}$ or its pivotal versions proves the lower bounds in (2).

For the harder direction we first prove an extension estimate which does not assume anything like a positive density of $A$. It will lead to a *lower* bound for hitting two separated sets simultaneously. The latter forces the matching *upper* bound on hitting one arbitrary set by an energy argument.

## 2. Local tests

We explain the planar conventions used in the proof. In an interior disk one can work with a trivalent cell tiling (three tiles meeting at any vertex). For triangular sites use hexagons. For square bonds use GPS §2.1, whose half-unit squares have alternating types around each vertex: a permanently open primal tile and an opposite permanently closed dual tile, the other two being edge tiles. Truncate the two edge-tile corners slightly at every such vertex, inserting a short edge between the two deterministic tiles, for instance splitting the small deleted diamond between the latter. This creates trivalent vertices. This local drawing is only for interior connectivity. It preserves it for both colors: two diagonal edge tiles of the same color already join through the corresponding deterministic tile, and the new common edge is between opposite colors. In particular all color connections through an interior patch are unchanged when tested outside that patch. One may taper the modification to zero away from the patch, leaving $f$ itself, including the exact boundary convention, unchanged. The interfaces have simply been rerouted in bounded neighborhoods, since there were never four alternating colors at a square vertex.

Use polygonal disks $H_r(z)$, whole cells approximating a fixed regular hexagon or square centered at $z$ (lattice translates suffice), of inradius and circumradius between $r/2$ and $2r$ for large $r$. For example take a hexagonal ball of lattice radius $\lfloor r\rfloor$ in site coordinates or the tiles with centers in a coordinate square of radius $r$, using the preceding truncation. Their boundary cycles differ by bounded lattice error from the indicated polygons. Open and closed paths can be drawn through interiors of cells and across common edges, with contacts on a rim in relative interiors of edges. Along interfaces we use the sequences of adjacent cells, not paths that change color at a vertex.

Fix $\eta=10^{-4}$, assume $A$ is within Euclidean distance $\eta r$ of $z$, and $r$ is larger than a sufficiently large absolute constant. Use three tests indexed by $S,+,-$:

* For $S$, take the open color in $\omega$ and the closed color in $\omega^A$, in which $A$ has been independently resampled.
* For $+$, require some open $x\in A$ in $\omega$, and use open in $\omega$ and closed in $\omega^x$ (flip $x$). For $-$ require a closed $x\in A$ and use open in $\omega^x$ and closed in $\omega$. Only the same witness $x$ may be used for both paths of a test.

The **rim test** $H^j_A(z,r)$ is the existence of four cyclically alternating contacts on the rim of $H_r(z)$, the open pair connected inside by an open path and the other pair connected inside by a closed path, in the indicated configurations. The **routed test** $D^j_A(z,r)$ requires the open connection across $z+[-8r,8r]^2$ from west to east, restricted to the union of $z+[-4r,4r]^2$ and the horizontal strip of half-width $r/8$ through $z$, and likewise the closed connection from north to south in the core square and vertical strip. Straight ends can equivalently be drawn in the continuous closed tiles, with the paths routed to the end segments. Use generic cuts or shift segment ends by bounded lattice errors if needed. These tests are local and use no information about the boundary of $RQ$.

Here are three elementary observations.

1. If an open crossing of a larger quad changes from present to absent on replacing bits inside an interior disk, there is a rim witness in that disk. Indeed some two open rim contacts connected inside must no longer be connected; otherwise the crossing could be routed as before. It suffices to replace the excursions reaching the changed region, at positive distance from the rim, of which a continuous path has only finitely many. Contacts can be chosen through open boundary edges, since there is an unchanged collar. Equivalently, for connected crossings one may replace the finitely many color components in the disk by their rim partitions. By Hex duality in the disk there is a closed crosscut between the two complementary rim arcs in the new configuration, separating these contacts. To see this, take short open rim arcs at the contacts as target sides; the corners can be cut strictly inside their open edges. A missing connection gives a closed crossing between the complementary sides. The same argument works with a larger rim witness in place of a change of crossing: the two alternating paths certify opposite answers to one quadrilateral crossing inside the larger disk. Corners can always be put between successive contacts in edge interiors. This avoids assumptions about genericity of the outer boundary.
2. For a decomposition $A=\bigsqcup_i A_i$ and disks containing the $A_i$ strictly inside the test disk, the probability of a rim test is at most the sum of the corresponding smaller rim probabilities. For flips this follows by the location of $x$. For resampling, resample the pieces successively. The initially present and finally absent crossing of the witnessing rim quadrilateral must change from present to absent at some step. Use observation 1 for that step, discarding which quadrilateral it was. At each deterministic step the pair has the required ordinary resampling law.
3. Each routed probability is nondecreasing under enlarging $A$ in the allowed core. For flips this is immediate. For resampling, the probability is an expectation of the product of an increasing and a decreasing indicator in the two copies. Removing a remaining common bit and making it independent can only increase this expectation, by conditioning on all other variables.

Write $h^j_A,d^j_A$ for the test probabilities.

## 3. Extension through an annulus

We give details because a direct appeal to unconditional arm separation need not preserve an arbitrary inner witness. We will prove
$$
                     h^j_A(z,r)\le C d^j_A(z,r).                    \tag{7}
$$

**Channels.** In an annulus of cells with uniform common colors expose interfaces starting on one rim and follow them until reaching the opposite rim or returning to the starting rim. Reveal the annular cells along the starting rim and those incident to explored interfaces. All unqueried bits are still independent and fair. This exploration just follows the edges separating colors, starting at every color change along the rim, with no branching; at the next vertex only the third cell can require querying. The deterministic square tiles retain their prescribed colors.

Suppose there are through interfaces. They divide the annulus into channels, each between successive through interfaces. In each channel cut off the caps of returning interfaces based at the starting rim (only the outermost such caps in the channel need be removed). The part facing the terminal rim has a connected exposed chain of one color along its two lateral sides and its back, running from one terminal tip to the next. Indeed the sides there are the cells immediately adjacent to the two through curves on the channel side. The back follows the starting rim with detours along the facing sides of the returning curves. Between successive detours there is no remaining color change. Along a detour the facing color is constant and continues the preceding color; consecutive cells along this boundary coincide or share an edge by trivalence. This also shows that all *queried* cells in the part facing the terminal rim have that color. The channels alternate in color. An arm crossing the annulus stays between through interfaces and must be of that channel's color, since it meets the starting rim and cannot cross an interface. Closed interface loops and excursions from the terminal rim have not been queried.

The description has two useful consequences.

* With the starting disk also exposed, any connection from its interior out to the terminal rim can use the exposed chain of the channel in which it emerges. All excursions from the starting disk into a channel and back can be replaced along its exposed back and sides. More precisely, the unqueried region on the terminal side can meet the revealed structure only through that chain; entrances to the caps on the starting side can be treated by exposing the entire caps as well. For clarity, a connection from one terminal contact to another meeting the starting disk has legs from those contacts to the first and last visits of the starting disk. Each leg stays in its own channel: a through interface is a crosscut reaching **all the way to the rim**, so going around a tip would require leaving the test disk. Color paths through cell centers and common-edge interiors avoid interface vertices. Nor can a leg jump through a returning interface into a cap. Between visits to the starting disk, portions outside are either in exposed caps or in a single channel, and in the latter case their two ends on the starting rim are joined by its exposed back. Replacing these portions and using the exposed sides for the legs preserves the pairing. For contacts of alternating colors the four terminal gaps are distinct: each gap carrying an arm meeting the starting disk has its assigned single channel color and occurs just once in cyclic order. Thus the four distinct cyclically ordered channels have the required pairings in revealed data, even though the locations of the original terminal contacts need not be known. With no through interfaces there are no alternating crossing arms. This follows also by tracing an interface between neighboring opposite-color arms.
* In the other orientation, with the exterior exposed and exploration inward, the part still free inside can affect outside connectivity only through the connections between those chains. When there are exactly four channels, there is just one bit of topology: which of the two pairs of opposite chains connects. Indeed the four chains form the alternating boundary conditions of the remaining disk, so precisely one such connection occurs, by planar crossing duality. In this description keep the exposed chains as boundary terminals: they may already touch or have filled thin fjords. One can equivalently cut along the interface curves themselves, retaining the colored cells on the disk side. The resulting topological disk is bounded by the four return-adjusted backs and the two sides of each through curve traversed oppositely. At their ends the two adjacent chains have opposite colors. Rounding off tiny slits gives the ordinary Hex argument. More explicitly, the unexposed central disk together with the four channels (caps deleted) has four consecutive monochromatic boundary walks, one for each channel from tip to tip. Duplicate the two banks of a slit in the walk. A same-color connection passing a duplicated bank has the same connectivity as before, since the two banks have opposite colors. The Hex dichotomy on this disk is thus exactly the chain-pair dichotomy. Equivalently, the cut surface is the central disk with four disks glued along consecutive terminal-gap arcs: each strip between two through curves is a disk after cutting off its outermost return caps, and its opposite rim interval is intact. Duplicate lateral banks up to their inner tips. At each tip the two annulus cells have opposite colors and the third, central cell has exactly one of those colors. Hence no same-color adjacency across a vertex is lost or manufactured, and every bank contact is through a chain. This inward form will be used for pivotal conditioning.

**Extending selected channels.** At terminal scale $r$ suppose the through tips are mutually separated by at least $\delta r$, with annular thickness at least $r/3$. For any four selected cyclically alternating channels, the conditional probability of extending their chains on the free side through four prescribed separated corridors in the same order is bounded below by $c(\delta)>0$. Here the corridors go to fixed ports a bounded factor farther out, or to a fixed small central disk for the inward version. Widths and radial factors are fixed, and we leave straight runs of fixed relative width for further attachment. This is the bent-strip construction of SSt Lemma A.3. We spell out the conditional detail:

Take a small neighborhood of the first tip bounding each selected channel in cyclic order. Route a narrow strip from the free side into the annulus just after the tip, around the tip on the annulus side of the rim, and back through the rim just before it. Require a crossing in the selected channel color. The portion entering after the tip must meet its exposed chain: the through interface starts at the tip and leaves the neighborhood into the annulus, and the crossing cuts it off from the rest of the annulus. Hitting a different part of that channel's back or sides earlier works as well. The claim uses no smoothness of the interface. For specificity, straighten the nominal polygonal rim by a fixed radial bi-Lipschitz change to a circle. In tangential and signed radial coordinates around each tip, use legs at tangential offsets $\pm b r$ from the tip, crossing from depth $-b r$ to $b r$ (positive toward the annulus), joined by the transverse segment at depth $b r$, with $b$ sufficiently small compared with $\delta$. Use strips of width at most $b r/10$, so lattice errors are harmless. Extend the entering leg on the free side to its port. These four extensions can be disjoint with width bounded below in scale units: interpolate the four ordered angles to the four ordered destinations in a circular annulus, leaving the terminal legs straight. All these fixed-shape strip demands have uniformly positive RSW probability by finite overlapping rectangle crossings.

For a rigorous coupling in this argument use auxiliary independent percolation for each strip, keeping the real unqueried cells of the corresponding channel and its free-side strip, and filling in other cells with fresh bits (the deterministic tiles are always kept deterministic). These real unqueried sets for different strips are disjoint. Within the channel, queried cells on the facing side already have the desired color. Stop the auxiliary path on first hitting that chain. Until this time it uses real cells or cells already favorable, since switching channels or entering a cap would first touch the chain. If there are multiple rim excursions, all visits before the transverse traverse are in the small arc of the selected channel. To check the forced contact, take the portion from its last entering-leg rim visit to the first exiting-leg rim visit. This is a crosscut inside the annulus joining the two rim arcs flanking the tip (erase loops or use the planar separation of intersecting crossings). It cuts off the tip in a neighborhood of diameter $O(br)$: together with the short rim arc it forms a loop in that neighborhood. The through curve has to leave that neighborhood to reach the starting rim. Hence there was contact, possibly already earlier. All statements allow lattice-scale endpoint adjustments by taking strip centers separated from the tips and the transverse traverse separated from the rim by fixed multiples of $br$. This proves the conditional bound, including for arbitrary revealed inner connections. End corridors can use the ordinary RSW attachment rule: a transverse bar crossing the straight strip just before its end meets any successful arm; connect it to a further strip by overlapping rectangles. These demands are favorable in the same color as the successful arm on every overlap, so Harris applies after orienting the order of the bits by color. Opposite-color overlaps are avoided.

**Bootstrap.** Explore outwards between radii $r/2,r$ in the common annulus of the two test configurations, revealing also the starting disk. Caps may be exposed. On a rim success the open and closed connections have to intersect in the changed region, so both visit the starting disk. Thus four paired channels as above are available, and can be selected using only revealed data: look for connected chains of the required colors and pairings in the exposed configuration(s), for flips allowing any witnessing bit in $A$. This event need not specify the original terminal contacts. If all through tips are separated by $\delta r$, extension gives the routed test with conditional probability at least $c(\delta)$, by routing to the four straight strips by radius $4r$. No conditioning on unqueried continuations witnessing the original success is being made.

For any $\zeta>0$ choose $\delta$ so small that the unconditional probability of at least four through curves and a bad tip separation is at most $\zeta$ for sufficiently large $r$. This is the tip estimate of SSt Lemma A.2 and its inward version in the proof of their Proposition A.1. Here is also a direct check for the contours used here, in either orientation, with terminal scale $r$ and radial thickness at least $r/3$. Tips within $\gamma r$ of any nominal corner cost $O(\gamma^{c})$ by the one-arm bound along the side of a through curve. Away from those neighborhoods, two tips at distance $\delta r\ll\gamma r$ give a consecutive pair within $O(\delta r)$ of one another, along one flat side up to bounded lattice errors. For four or more through curves there are three distinct channels there, of alternating colors. Follow the cell sides of the two interfaces, one in each of the three channels, to distance $c_0\gamma r$ for small absolute $c_0$. This gives three disjoint alternating half-plane arms from radius $O(\delta r)$ to $c_0\gamma r$, using a parallel supporting line shifted a bounded distance to include lattice errors. The order follows from the two interface crosscuts up to first exit; for the middle arm use the bank of either curve facing the other. Cover the rim by $O(1/\delta)$ such intervals. [GPS (4.12)](https://arxiv.org/pdf/0803.3750#page=40) bounds the resulting probability by $O(\delta/\gamma^2)$, using lattice symmetries for the flat sides. First choose $\gamma$ small, then $\delta$, then the lower scale cutoff. This leaves no corner estimate at a reentrant angle implicit. The bad event uses only the annulus and is independent of the rim test at $r/4$. Thus, suppressing $j,z$,
$$
                    h_A(r)\le c(\delta)^{-1}d_A(r)+\zeta h_A(r/4).    \tag{8}
$$
To absorb the last term, partition $A$ into at most $M$ parts $A_i$ each within $\eta r'$ of a lattice translate $z_i$, with $r'=r/64$ and $|z_i-z|\le 2\eta r$. This takes a bounded absolute number $M$ for all sufficiently large $r$. Observation 2 gives $h_A(r/4)\le\sum_i h_{A_i}(z_i,r')$. For routed tests, ordinary RSW attachment at the four straight ends, now at **fixed** ratios and widths independent of $\delta$, gives
$$
                  d_{A_i}(z_i,r')\le C_* d_{A_i}(z,r)
                                          \le C_* d_A(z,r).           \tag{9}
$$
Only common colors are used in the added corridors in the first inequality. In the second we use observation 3.

Choose $\zeta M C_*<1/2$ first. Equations (8)–(9) prove (7) by induction, starting on a bounded range of large radii where a uniform finite constant suffices. Indeed if $A$ is nonempty, one can force a crossing and its flipped dual through any one prescribed bit using the four corridors (and for resampling insist all other resampled bits agree). At lattice scale take the four arms at a site or at a primal edge and its crossing dual, and extend to the prescribed targets by separated arms and RSW. The costs are bounded below on that finite range, with the lower cutoff large enough to allow the corridors. This proves (7) without iterating a fixed loss at every scale of $A$.

## 4. Simultaneous hits

For $j=S$ let $E_j(A)=\{S\cap A\ne\varnothing\}$; for $j=+,-$ take $E_j(A)$ to mean $P\cap A\ne\varnothing$ with the indicated sign. Put $p_j(A)=\mathbb P(E_j(A))$. If $A$ lies as above in a patch of scale $r$ in the bulk and $r$ is at most a sufficiently small fixed multiple of $R$, observation 1 and disjoint exterior arms imply
$$
               p_j(A)\lesssim \frac{a(R)}{a(r)} d^j_A(z,r).           \tag{10}
$$
Indeed in the spectral case
$$
 \mathbb P(E_S(A))=\tfrac12\mathbb E(f-f^A)^2
                       =4\mathbb P(f=1,f^A=-1),                    \tag{11}
$$
by independent resampling. In all cases apply the rim test both at $r$ and at a fixed bulk radius. The latter requires four alternating arms through the annulus beyond $3r$, independent of the first test. Now use (7).

Let $A,B$ lie within $\eta r$ of centers $z_1,z_2$ with
$$
             100r\le |z_1-z_2|\le M_0 r
$$
for a fixed $M_0$, both in a small common bulk patch (its diameter at most a small fraction of its distance to the boundary). For all sufficiently large $r$ we claim
$$
 \mathbb P(E_j(A)\cap E_j(B))\gtrsim
       \frac{a(R)}{a(r)} d^j_A(z_1,r)d^j_B(z_2,r)
                  \gtrsim \frac{a(r)}{a(R)}p_j(A)p_j(B).            \tag{12}
$$
Constants may depend on $M_0$ and the fixed bulk. For the first inequality use independent routed tests inside the two disjoint patches. For $S,+$ arrange a series connection: connect one open end at each patch to the other patch, and the two remaining ends to west and east. Route each pair of closed ends to north and south, respectively, avoiding the other patch. The two closed routes to north may merge and likewise to south. To see the geometry put the patches on a horizontal row, join the middle horizontal ends, and use two upper and two lower branches to a common upper and lower exit. For arbitrary relative direction interpolate the four angles in disjoint collars about each patch so its open axis becomes parallel to the row, and interpolate again around the pair to put the four final ports in the required order. Use fixed-width strips and transverse attachments; in pair-scale units the widths can be bounded below since the separation is between fixed multiples of $r$. Continue by four separated arms from this scale to a fixed bulk radius and prescribed corridors to the four arcs of $RQ$. The cost is $\gtrsim a(R)/a(r)$ by (5), arm separation, and RSW. To be explicit about gluing, take the arm event with straight ends in narrower corridors at both scales, and use transverse attachments in those ends only. After conditioning off the overlaps, the events are increasing for the order favoring the respective color on each overlap. This holds for the routed tests also when the pivotal witness is not fixed: any existing witness works after such improvements. For example, keep all configurations fixed except on the four disjoint straight ends of a routed test. In those ends the original and resampled configurations coincide; orient the open ends upward and the closed ends downward. Improving these variables retains both specified paths in their respective configurations, since neither path uses the other color's end strips. Thus one can impose a transverse bar and an outward connector in each end with the ordinary Harris lower bound conditional on all bits off the attachment regions, with **no** requirement of joint monotonicity in the two copies on $A$ or $B$. One may equally first integrate over the cores, obtaining increasing conditional probabilities as functions of the attachment bits alone. Opposite colors outside the two cores use disjoint strips.

For $+$ the resulting open crossing has both sites pivotal, since flipping either produces a closed dual crossing. For $-$ interchange open and closed, making the closed crossing the series connection. For $S$ the constructed event has $f=1$ and $f^A=f^B=f^{A\cup B}=-1$ using the same replacement bits. The spectral probability of both hits is
$$
         \tfrac14\mathbb E(f-f^A-f^B+f^{A\cup B})^2,
$$
by orthogonality on the two independent groups, so the event suffices. This proves (12). It is essential that this is a double-hit estimate for arbitrary **sets**, not just the equality of the two-point inclusion statistics.

## 5. From double hits to energy

Fix $j$ and omit it. We may work in one small square of side $s_0$ a fixed small positive multiple of $R$ in the bulk, since finitely many such squares cover $RK$ and (1) is monotone under inclusion. Partition this square into $b^2$ equal children at each step, using a fixed large integer $b$ chosen below and assigning faces consistently. For a node $I$ write $p_I=p(A\cap I)$. Two children $J,J'$ of side $s$ whose centers have distance at least $L s$, for a large **fixed** $L$ independent of $b$, satisfy by (12)
$$
         \mathbb P(E(A\cap J)\cap E(A\cap J'))
                      \ge c_b w(bs)p_J p_{J'},\qquad w(u)=a(u)/a(R).  \tag{13}
$$
Indeed take $r=2s/\eta$ and centers rounded to lattice translates, with e.g. $L=1000/\eta$; choose $b>2L$. The constants may be very small, but are fixed. Stop at the last level with side at least a fixed lower cutoff sufficient for (13).

Suppose $p_0>0$ at the root. Send mass $m_0=1$ down the tree, assigning child masses
$$
         m_J=m_I p_J/T_I,\qquad T_I=\sum_{J\text{ child of }I}p_J .
$$
Ignore zero-probability nodes. Since $p_I\le T_I\le b^2p_I$, the quantity
$$
 \Delta_I=\frac{m_I^2}{p_I}-\sum_J\frac{m_J^2}{p_J}
          =\frac{m_I^2(T_I-p_I)}{p_I T_I}
$$
is nonnegative, and all drops plus the leaf sum telescope to $1/p_0$. The surplus $T_I-p_I$ is at least the probability of hitting any two prescribed children together. Thus (13) gives
$$
 w(bs)\sum_{J,J'\ \mathrm{separated}}m_Jm_{J'}\le C_b\Delta_I.
$$
For the remaining ordered pairs, including the diagonal, the sum of their mass products is at most $C L^2\sum_J m_J^2$ by bounded degree. By (5) choose $b$ so large that $CL^2 w(bs)\le w(s)/2$, uniformly. Hence
$$
          w(bs)m_I^2\le C_b\Delta_I+\tfrac12 w(s)\sum_J m_J^2 .
$$
At a leaf $I$ of side $s$, $p_I\lesssim 1/w(s)$ by the four exterior arms (or (6) and bounded leaf size). Summing gives
$$
                   \sum_I w(\operatorname{side}I)m_I^2\lesssim 1/p_0. \tag{14}
$$
Place each leaf mass on one member of $A$ there. The energy of this probability is bounded by a constant times the left side of (14): group distances between two consecutive scales and charge to the coarser scale, where each square has boundedly many neighboring squares and (5) bounds the change of weights. Distances below the last scale cost only a constant multiple of that level since its side is bounded; distances above $s_0$ are covered by the root. Thus $p_0\lesssim C_R(A)$, proving (2).

For later use, (7) and Theorem 1 also give a local estimate independent of any larger domain:
$$
                   h^j_A(z,r)\lesssim C_r(A)
                    \quad\text{if } A\subset B_{\rm Eucl}(z,\eta r). \tag{15}
$$
Indeed a routed success forces a change or a pivotal in the auxiliary square of radius $8r$ itself. Apply (2) there, with (11) for resampling. Generic terminal cuts may be used throughout, or the paths routed slightly past the auxiliary square so there are no endpoint issues.
