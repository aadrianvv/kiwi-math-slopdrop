# The Yule–Harding maximum agreement subtree is polynomially below square-root size

For two independent Yule–Harding rooted binary trees on the same \(n\) distinct leaf labels, let \(A_n\) be the largest size of a common rooted induced subtree. Here a restriction to a label set uses its most recent common ancestor as root and suppresses other degree-two vertices. Let \(\widehat A_n\) be the analogous largest size after forgetting the roots and suppressing the resulting degree-two vertices. There are absolute \(c,C,\delta>0\) such that
\[
  {\mathbb E}A_n,\ {\mathbb E}\widehat A_n=O(n^{1/2-\delta}),\qquad
  \Pr(\widehat A_n>Cn^{1/2-\delta})=O(n^{-1/8}).
\tag{1}
\]
The same probability bound holds for \(A_n\le\widehat A_n\). For the rooted upper bound one can take \(\delta_r=-\log(1-2^{-26})/(16\log2)\); using \(\delta=\delta_r/2\) gives both versions. These are small fixed positive exponents, not an optimal-exponent claim.

There is also a simple sorted-root agreement construction with output \(L_n\) satisfying \({\mathbb E}L_n\asymp n^{\beta_Y}\), \({\mathbb E}L_n^2=O(n^{2\beta_Y})\), and
\[
 \lim_{\epsilon\downarrow0}\limsup_{n\to\infty}\Pr(L_n\le\epsilon n^{\beta_Y})=0,\qquad
 \Pr(L_n<n^\alpha)=O_\alpha(n^{-c_\alpha})\quad(0<\alpha<\beta_Y)
\tag{2}
\]
for some \(c_\alpha>0\). Its exact exponent is
\[
       (2^{-\beta_Y})^2+(2-2^{-\beta_Y})^2=(1+\beta_Y)^2,\qquad
        7/15<\beta_Y<1/2
\tag{3}
\]
(numerically about \(0.46736\)). Thus this is a lower bound for either optimum, not a matching upper bound.

**Source and prior scope.** [Aldous, May 2003 open problems, Example 3](https://www.stat.berkeley.edu/~aldous/Research/OP/problems_old.pdf#page=5) asked for a power-law exponent below \(1/2\) in both the uniform and Kingman-coalescent cladogram models; we treat the latter, whose unranked rooted topology is Yule–Harding. [Budzinski–Sénizergues, J. Éc. polytech. Math. 11 (2024), §5.2, printed p.426, “Other models of random trees”](https://numdam.org/item/10.5802/jep.256.pdf#page=33) explicitly ask for the extension of their sub-square-root theorem to Yule–Harding. This proves that upper-bound extension, not the existence of the optimal exponent of the original 2003 question. Their theorem for **uniform** trees, based on the Brownian continuum random tree, is a different prior result. For Yule–Harding, [Bernstein–Ho–Long–Steel–St. John–Sullivant, SIAM J. Discrete Math. 29 (2015), Theorems 3.1 and 4.3](https://www.math.canterbury.ac.nz/~m.steel/Non_UC/files/research/siam_agree.pdf#page=6) prove a formal lower exponent approaching \(0.344184\ldots\) and a square-root upper bound. [Their Remark 1, p.2072](https://www.math.canterbury.ac.nz/~m.steel/Non_UC/files/research/siam_agree.pdf#page=8) also reports a lower exponent around \(0.384\) by sometimes skipping the first split. Their lower already uses daughter matching, with a different casewise cardinality estimate. Here the exact matched-intersection moments give the stronger lower. The first-moment estimate used *locally* below is their established bound; the new upper mechanism is simultaneous loss across every possible adaptive agreement route. Searches for later Yule–Harding sub-square-root results and the sorted-match exponent (3) did not locate either result. The uniform weighted-centroid lower construction is not used in this proof.

## 1. Independent address cascades

At each vertex of each of two infinite binary trees place an iid \(U\sim{\rm Unif}(0,1)\). A cylinder with mass \(x\) has child masses \(xU,x(1-U)\). Conditional on these two independent mass environments, give each label an independent pair of infinite addresses sampled from their respective mass measures, independently across labels. The finite compressed rooted trie of the \(n\) addresses in either tree is exactly a Yule–Harding tree.

Indeed, with \(m\) labels at a vertex, the two ordered daughter sizes are \(K,m-K\), with \(K\) uniform on \(0,\ldots,m\) by integrating \(\operatorname{Bin}(m,U)\). If one side is empty, the surviving child environment is fresh, so repetition until the first nonempty split yields the uniform law on \(1,\ldots,m-1\). Given the ordered label sets at that split, the child environments and the suffix samples are independent with the respective original laws. The same ordered size rule and independence hold for the Yule growth process: given a uniformly growing leaf population starting from the two first children, their sizes follow a Pólya urn with initial counts \(1,1\), and within each daughter, the subsequence of splits chooses its current leaf uniformly. Uniform final labeling gives the ordered-set law. For the Kingman comparison, all sequences of pairwise merges are equiprobable. The count \(H_j=\prod_{r=2}^j\binom r2\) of histories on \(j\) labels gives \(\binom{m-2}{k-1}H_kH_{m-k}/H_m=2/[(m-1)\binom m k]\) for a prescribed unordered final split of sizes \(k,m-k\); the histories in the two groups are independent conditional on the split, since their number of interleavings does not depend on either history. Fairly ordering that split gives the same recursion.

This model is sampling-consistent directly: restricting to chosen labels discards the other iid address pairs before taking the induced compressed trie. More generally, the upper argument applies when the split variables in the two environments have any two fixed laws on \((0,1)\), iid separately within each tree, with at least one law atomless. All address and conditioning assertions here use only iid split environments and independent address samples. For any one such law, the unconditional probability that a pair of labels has the same first \(d\) bits is \(r^d\), where \(r={\mathbb E}[U^2+(1-U)^2]<1\); conditional on sharing a prefix, the split at its next vertex is fresh. Thus for finitely many labels their compressed trie is well-defined almost surely. The same argument applies from any fixed descendant cylinder. The extension includes the symmetric beta laws \({\rm Beta}(\theta,\theta)\), \(\theta>0\), which by binomial mixing and conditioning on nonempty daughters give the usual beta-splitting root laws in that range.

## 2. A loss uniform over all agreement routes

At a pair of cylinders with masses \(x,y\), assign the weight \(W=\sqrt{xy}\). For an agreement label set \(S\) whose current labels in the pair form a nonempty rooted agreement, one of the following steps is valid.
* If only one child on either side contains these labels, advance just that side into this child. This is exactly suppression of a unary node after restriction.
* If both sides have both children represented, both roots survive in the induced rooted agreements, and their two daughter label sets match in one of the two orientations. Advance in both trees and create the two matched child pairs.

The old label set is partitioned into the nonempty sets in the resulting pairs. Once a pair contains a single selected label, one may keep advancing one side along its address forever, so no route terminates before an imposed common number \(h\) of steps. A move of the first sort multiplies total weight by \(\sqrt U\) or \(\sqrt{1-U}\). A move of the second multiplies the total by
\[
                            \sqrt{U Z}+\sqrt{(1-U)(1-Z)},
\tag{4}
\]
where \(Z=V\) or \(1-V\) is the corresponding split in the other tree. Both are \(\le1\). Call a move a loss if its factor is \(\le1-\varepsilon\), with \(\varepsilon=2^{-26}\) for the uniform laws.

Along any **fixed** sequence of ray instructions, a skip uses only the split of the side that advances. A match uses both splits and advances both. In particular every split actually used is at a vertex not previously queried along that instruction word. The sequence of vertex addresses used is deterministic from the instructions, not selected according to their masses. Thus the loss tests use disjoint independent split variables along that fixed word. A skip has non-loss probability at most \(2\varepsilon\) in the uniform model. For (4), a non-loss implies
\[
  (\sqrt U-\sqrt Z)^2+(\sqrt{1-U}-\sqrt{1-Z})^2<2\varepsilon,\qquad
                              |U-Z|<2\sqrt{2\varepsilon}.
\]
It has probability at most \(4\sqrt{2\varepsilon}<2^{-10}\), by the uniform law of \(Z\). These same non-loss probabilities can all be made \(\le2^{-10}\) by a sufficiently small fixed \(\varepsilon\le2^{-26}\) for the general laws in §1: the one-side conditions approach the excluded endpoints, and each aligned equality \(U=V\) or \(U=1-V\) has probability zero by independence and atomlessness of at least one law.

A ray instruction at one step is one of eight possibilities: four skips (side and child) or four matched advances (orientation and selected daughter of the first tree). A union bound over the \(8^h\) words and over subsets of at least \(h/2\) non-loss locations shows that, except with probability at most
\[
                       8^h\,2^h\, (2^{-10})^{h/2}=2^{-h},
\tag{5}
\]
every \(h\)-step word has at least \(h/2\) loss steps. This is an environment event, uniform over the chosen label set and over all adaptive choices of splits or orientations when they are not unique; no conditional independence is claimed for a word selected using the environment.

Run the moves for \(h\) levels on any rooted agreement \(S\). Its frontier has at most \(2^h\) pairs. If the total child weight at an internal pair is \(c_v\) times its own weight, divide the weight ratios there by \(c_v\): the resulting child probabilities sum to one. The weight of a frontier pair is the probability of its path under these transitions times \(\prod c_v\) on the path (root weight one). On the event in (5), that product is at most \((1-\varepsilon)^{h/2}\) on every path. Consequently the sum of the actual frontier weights is at most \((1-\varepsilon)^{h/2}\).

## 3. Local agreement bounds and the global exponent

For any two independent exchangeable sampling-consistent rooted binary-tree families (not necessarily the same law), the standard first-moment argument gives, at \(m\) labels,
\[
                  \Pr(A_m\ge k)\le \binom mk\,2^{k-1}/k!
                       \le (2e^2 m/k^2)^k .
\tag{6}
\]
Indeed, at most \(2^{k-1}\) automorphisms are possible for any rooted binary shape on \(k\) leaves (one daughter swap choice at each internal vertex). Thus in either exchangeable model every prescribed labeled tree has probability at most \(2^{k-1}/k!\). For each chosen \(k\)-label set, the two induced trees are independent with their \(k\)-label laws, giving (6) by a union. This is the first-moment estimate of Bernstein et al., §4, with the maximum single-tree mass also allowing different laws.

Fix a **deterministic** pair of cylinder addresses \(u,v\) of depths at most \(h\) in the two environments. Condition just on their strict ancestor masses. Their label intersection has size \(N\sim\operatorname{Bin}(n,xy)\), where \(x,y\) are the two masses. Chernoff at parameter \(\log2\) gives
\[
                           \Pr(N>2nxy+t)\le 2^{-t}.
\]
One may now expose which labels traverse the two prefixes, but **not** any suffix for labels reaching the prescribed cells, nor any descendant split variable at or below these cells. Prefix membership is decided solely by those ancestor splits and the independent choices along the two paths. Given both prefix sets and the ancestor masses, the two descendant environments at \(u,v\) are fresh independent environments, and the common labels' suffixes in each are independent samples from them. Therefore their compressed tries on the common labels are independent with their original \(N\)-label laws. Even though estimates for different deterministic pairs can overlap, this single-pair conditioning is valid separately for each pair. With (6), the probability that the local rooted agreement is at least \(\lceil6\sqrt N+t\rceil\) is at most \(2^{-t}\), since \(2e^2/36<1/2\). Thus the local rooted agreement is bounded by \(9\sqrt{nxy}+8t\) except with probability \(2\cdot2^{-t}\) for this deterministic pair (take \(t\ge1\)).

Take
\[
                   h=\lfloor (\log_2 n)/8\rfloor,\qquad
                   t=\lceil 16\log_2 n\rceil .
\]
There are at most \(4\cdot2^{2h}\) deterministic pairs of prefixes of depths at most \(h\), covering every possible agreement frontier. The union error in all their local bounds is at most \(8n^{-15}\). This union does not condition on the simultaneous contraction event of §2. For any agreement label set, its frontier pieces are rooted agreements within their corresponding cells, because each step either suppresses a unary node or takes matched daughter restrictions. Summing these bounds on the same event, uniformly for **every** rooted agreement \(S\), yields
\[
                      |S|\le 9\sqrt n(1-\varepsilon)^{h/2}+8t\,2^h .
\tag{7}
\]
Equations (5) and (7) prove the claimed rooted exponent \(\delta_r=-\log(1-\varepsilon)/(16\log2)\), with failure \(O(n^{-1/8})\). For the expectation, on this failure event use the deterministic cutoff \(6\sqrt n+1\) except for the exponential upper tail from the global version of (6); there \(A_n\le n\). This gives \(O(n^{1/2-\delta_r})\) in mean as well.

Forgetting the roots costs at most a logarithmic factor in this model. Deterministically, for rooted binary trees of which the first has height \(H\), an unrooted agreement of size \(m\ge3\) induces a common unrooted tree. The two rooted restrictions are obtained by inserting roots at points in its edges (the respective most recent common ancestors, suppressed on forgetting roots). On the path connecting these root points, the number of interior branch vertices is at most \(2H\), by lifting the path to the first original tree. If both root points are on the same unrooted edge the rooted restrictions already agree. Otherwise partition the leaves into the side branches along the path and the two end branches. There are at most \(2H+2\) groups. In each group the two rooted induced trees agree: following the path from either root into that group enters through the same edge and gives the same orientation inside it. Thus \(\widehat A_n\le (2H+2) A_n\), also trivially when the optimum has fewer than three leaves. In the first mass cascade, with probability at least \(1-n^{-2}\) all \(n\) addresses are distinguished by depth \(\lceil 4\log n/(-\log r)\rceil\), by the pair bound of §1 and a union. Suppression only lowers this height. Together with (7) this proves (1), absorbing a logarithm into half the rooted exponent saving, and the expectation follows from \(n\Pr(H>C\log n)\le n^{-1}\).

## 4. The stronger lower bound in the Yule–Harding model

In each rooted tree sort the two root daughters by their ordinary sizes, with an independent fair order in a size tie. Match smaller with smaller and larger with larger, restrict each paired slot to its common labels and recurse, gluing the two results through the root when both are nonempty. This returns a rooted agreement, using only the nonempty slot if the other is empty. Base sizes 0 and 1 return themselves. Conditional on the actual two pairs of daughter sets, the two pairs of restricted shapes remain independent Yule–Harding, by the root recursion and consistency in §1; sorting including ties depends on sizes and a fair ordering only. Denote the two matched intersection sizes by \(D_-,D_+\).

The ordered unsorted root count \(K\) is uniform on \(1,\ldots,m-1\), so \(K/m\) can be coupled to \(U\) with deterministic error at most \(2/m\). The sorted single-tree fractions converge to \(Y=\min(U,1-U)\), \(Z=\max(U,1-U)\), with the same error. Given the sizes in both parents the intersections are hypergeometric with mean the product of those sizes divided by \(m\) and variance \(O(m)\). Hence for fixed \(0<s<1\), by \(s\)-Hölder continuity of \(u^s\), independence of the parent sizes yields
\[
  m^{-s}{\mathbb E}[D_-^s+D_+^s]
       = (\mathbb EY^s)^2+(\mathbb EZ^s)^2+O_s(m^{-s/2}).
\tag{8}
\]
The exact moment sum on the right, denoted \(\rho_Y(s)\) without its error, is the left side of (3) divided by \((1+s)^2\); integrate the uniform densities 2 on \([0,1/2]\) and \([1/2,1]\). This sum strictly decreases from \(2\) to below \(1\) at \(1/2\) by strict Jensen. At \(7/15\), \(2^{-7/15}<181/250\) since \(2^7 181^{15}>250^{15}\), and \(z^2+(2-z)^2\) decreases on \([0,1]\). The exact rational test
\[
              (181/250)^2+(2-181/250)^2>(22/15)^2
\]
therefore gives \(\rho_Y(7/15)>1\), proving (3).

For completeness, write \(f(m)=\mathbb E L_m\); it satisfies \(f(m)=\mathbb E[f(D_-)+f(D_+)]\). Choose \(s'=\beta_Y-\eta>0\) with \(0<\eta<\beta_Y/2\). The positive tests \(m^{\beta_Y}\mp d m^{s'}\), with sufficiently small fixed \(d>0\), are respectively super- and subsolutions for large \(m\), since \(\rho_Y(s')>1\) and the errors in (8) at \(\beta_Y\) are \(o(m^{s'})\). Both child sizes are strictly below \(m\) for \(m\ge2\); scale the tests to handle finitely many small sizes, whose means are positive (identical trees and coinciding ties suffice). This proves the matching first moments. In the second-moment recursion the conditional independence given the ordered sets makes the cross term \(O(m^{2\beta_Y})\) by the first moment bound. Since \(\rho_Y(2\beta_Y)<1\), a sufficiently large multiple of \(m^{2\beta_Y}\) absorbs it, proving the second moment bound by induction.

Paley–Zygmund now gives a fixed positive probability of at least \(c m^{\beta_Y}\) output at every sufficiently large \(m\). At any fixed depth, all leaf sizes in that split recursion exceed a sufficiently small fixed multiple of \(m\) with probability arbitrarily near one for large \(m\), by the positive limiting fractions and the hypergeometric concentration, iteratively conditional on the earlier sets. Their continuation shapes are independent after conditioning on those sets. Increasing that fixed depth makes the probability no continuation attains its Paley–Zygmund bound tend to zero; then sending \(\epsilon\downarrow0\) gives the first assertion in (2). For the second, follow the larger daughter at each node, which has size at least \(m_\star/8\) except with conditional probability \(O(m_\star^{-1})\) at current size \(m_\star\), by its mean at least \(m_\star/4\) and the hypergeometric variance. At each visit, its smaller sibling has size at least some fixed \(\zeta m_\star\) with fixed positive probability uniformly for large sizes; the conditional Paley–Zygmund test there has probability bounded below of returning at least \(c(\zeta m_\star)^{\beta_Y}\). For \(\alpha/\beta_Y<\tau<1\), explore \(\lfloor(1-\tau)\log m/\log8\rfloor\) such steps. On the regular backbone their sizes are all \(\ge m^\tau\), so any successful side test supplies at least \(m^\alpha\) for large \(m\). At a visit expose only the current child sets and the side outcome, leaving the next backbone pair uninspected; iterate the uniform conditional failure and union-bound the \(O(m^{-\tau}\log m)\) backbone-size errors. This proves (2) without treating adaptively chosen trials as unconditionally independent.