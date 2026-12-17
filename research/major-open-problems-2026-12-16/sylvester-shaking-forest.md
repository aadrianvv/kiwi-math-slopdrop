# Arbitrary sample size: shaking coefficients through one endpoint derivative

Use the notation of the [six-point shaking proof](sylvester-six-shaking.md) but let $m\ge2$ be arbitrary. The result here concerns the mixed derivative comparison
\[
 D(P,Q,a,b)\ge D(PQ,\varnothing,a,b)
\]
for $a+b\le1$ and $|P|+|Q|=m-a-b$. In particular this covers the whole polynomial when **both sampled extreme heights are pinned at zero-width tips** ($a=b=0$); it does not prove shaking of the ordinary $m+2$ point probability when the higher endpoint powers are present.

## 1. Removing interior collisions

Take $x_0=0$ and write $R=x_{m+1}$. Interpolate the position of one labeled interior mark while keeping all other labels fixed; its profile at site $i$ is the Green tent $G(i,t)=\min(x_i,t)(R-\max(x_i,t))/R$. At $t=0,R$ this moving profile is zero, unlike the distinct endpoint derivative symbols in $D$. Differentiating this mark first in the recursion shows either term of the comparison is a nonnegative linear combination of these tents, hence concave in the moving position. At a repeated interior label $k$ the aligned term is affine through the neighboring coordinates $x_{k-1},x_{k+1}$: a first pin at site $k$ kills the other mark there, so the coefficient of the sole tent with kink at $x_k$ vanishes. Thus the difference is at least the weighted mean of its values after moving the mark to either adjacent coordinate, with the linear interpolation weights.

Repeat, choosing any colliding pair and moving one specified member until reaching a vacant site or an absorbing endpoint. This nearest-neighbor walk stops almost surely, since the finite interval has strictly positive transition probabilities with a uniformly positive probability of reaching an endpoint in at most $m+1$ steps if not stopped earlier. An endpoint gives zero difference; a vacant site strictly reduces the number of excess copies. Boundedness on the finite state space and induction reduce the weak inequality to distinct interior labels. For strictness with nonempty $P,Q$, any collision can also be resolved with positive probability by moving an excess mark to a vacant interior site through occupied sites; hence strictness for all distinct lists with those color counts suffices.

## 2. Parking and the Green determinant

Let $I=\{1,\ldots,m\}$ and $G_{ij}=G(i,x_j)$. For any subset $S\subseteq I$ write $d(S)=\det G_S$, $d(\varnothing)=1$. This equals the product of successive gaps of the sorted set $S\cup\{0,m+1\}$ divided by $R$ (successive row elimination, or multiplying the diagonal Green pivots below). The chain derivative in a list of $|S|$ marks equals $d(S)$ times the following parking weight. Start a nearest-neighbor walk at each mark in reverse order, with the two neighbors chosen to preserve the mean coordinate. Stop each walk at the first vacant site in $S$, removing that site, or fail on hitting an outer endpoint. Weights multiply along a sequence and sum over choices. A left endpoint mark means a walk started at $\varepsilon>0$ with weight $1/\varepsilon$ as $\varepsilon\downarrow0$, so it occupies the leftmost vacant site $i$ with weight $1/x_i$. A right endpoint gives $1/(R-x_i)$ at the rightmost site. For off-grid starts use linear interpolation to the two neighboring positions.

Indeed, in a term of the derivative recursion the first mark pins $i$ with nearest inherited boundaries $l,r$. Its factor (3) is the local diagonal Green value $(x_i-x_l)(x_r-x_i)/(x_r-x_l)$ times the probability for a walk from the mark to hit $i$ before $l,r$, or the corresponding endpoint weight. In reverse order, all descendants have already parked and the still-vacant sites at the two sides nearest $i$ are exactly $l,r$ (or the killing boundaries); assigning $i$ requires exactly this hit. Conversely every successful assignment meets the recursion restrictions, since at each pin all marks on its two sides must have parked on those sides before the pin is filled. The diagonal factors telescope to $d(S)$ since inserting $i$ splits a gap $(l,r)$ into two. Derivatives commute, so any prescribed order of parking the marks is allowed.

For the total contribution take a partition $S,T$ of $I$ into red and blue target sites and multiply the two parking weights by $d(S)d(T)$. Each color uses only its own targets. For $a+b=1$ the endpoint mark may have either color and is parked last, according to the two summands in $D$.

## 3. Orientations

The inverse $L=G^{-1}$ is the grounded path Laplacian: at each interior site $i$ the diagonal is $c_{i-1}+c_i$, and the off-diagonal entries on edge $(j,j+1)$ are $-c_j$, where $c_j=1/(x_{j+1}-x_j)$. This follows by applying slope drop to the Green tents. By the complementary principal-minor identity (or the Schur complement),
\[
                  d(S)d(T)=\det(G)^2\det L_S\det L_T .
\]
Expand each determinant by multilinearity of rows. A site chooses a left or right outgoing edge, with factor equal to that edge's conductance, and row $e_i-e_j$ if the chosen neighbor $j$ is in the same part, $e_i$ otherwise. Any directed cycle internal to one part gives determinant zero by summing its rows. In the absence of such cycles, topologically order the sites to give determinant one. Since the graph is a path, the only cycles are reciprocal pairs of adjacent arrows, necessarily disjoint. Thus $d(S)d(T)$ is the common factor $\det(G)^2$ times the sum over orientations weighted by products of conductances, **subject only to the two ends of each reciprocal pair receiving opposite colors**.

## 4. No endpoint derivative

For distinct labels all sites are marked. The aligned weight is $d(I)$. In the mixed case assign each target its own mark's color. Every chip parks at once and the resulting term $d(P)d(Q)$ is at least $d(I)$ by the orientation expansion: all no-pair orientations contribute to each side. If the colors are both present, some neighboring sites have opposite colors, and one can choose an orientation with only that reciprocal pair, so the comparison is strict.

## 5. One endpoint derivative

By reflection suppose $a=1,b=0$. Let $k$ be the single unmarked site. Write
\[
 r_i=\frac{G(i,x_k)}{G(k,x_k)x_i},\qquad
 r_k=1/x_k .
\]
Thus $0<r_i\le r_k$ by linear interpolation on either side of $k$.

In the aligned case all interior labels are red. The endpoint can be red, when all target sites are red and the endpoint parks at $k$ with weight $r_k$. Otherwise exactly one site $i$ is blue. If $i=k$, the endpoint again has weight $r_k$. If $i\ne k$, the red marks other than $i$ park on their own sites, then the red chip at $i$ must reach $k$ before the absorbing boundaries, with probability $G(i,x_k)/G(k,x_k)$. Finally the blue endpoint mark fills $i$ with weight $1/x_i$. Thus the aligned list of terms, before each determinant factor, is indexed by $k$ twice (all red or $k$ blue) and each $i\ne k$ once ($i$ blue), with weights $r_i$.

In the mixed case retain the following terms. For $k$ twice, color each marked site by its chip and allow either color at $k$. For $i\ne k$, flip the color of target $i$ relative to its chip and give target $k$ that chip's original color, leaving the other colors unchanged. All other chips park directly, then the chip at $i$ must reach $k$, and the endpoint chip fills $i$. These are distinct target partitions with exactly the same weights $r_i$ as above before multiplying by determinants.

Compare for each fixed orientation in §3.

* No reciprocal pair: the two lists have equal weight.
* At least two pairs: the aligned list contributes nothing.
* Exactly one pair $e$ containing $k$: the aligned list has one $k$ choice and the term indexed by the other endpoint of $e$. In the mixed list one $k$ choice survives, and flipping the neighboring site makes it opposite $k$, giving at least those same weights.
* Exactly one pair $e=\{i,j\}$ away from $k$: the aligned list contributes $r_i+r_j$. If the original colors there agree, the mixed list admits both flips at $i,j$. If they disagree, both $k$ choices contribute, with weight $2r_k\ge r_i+r_j$.

This proves the inequality after restoring the common conductance factors and summing orientations. When both colors occur, strictness also follows: one of the gap-free no-pair orientation terms can be supplemented by a positive contribution not retained above. Namely choose any red mark $i$ and blue mark $j$ and exchange both target colors, leaving $k$ red, say. Let all other marks park at their own sites; the two displaced chips can reach opposite targets $j$ and $i$ with positive probabilities if $k$ does not obstruct the red chip. If $k$ intervenes, let the red chip take $k$ instead and have the red endpoint mark take $j$; in either case the blue chip can reach $i$. More explicitly, after the direct placements the blue chip has only target $i$, and the red chip has targets $j,k$, so with positive probability it hits one of the two, and the red endpoint chip fills the last one. This additional partition differs at two marked sites and had not been used.

