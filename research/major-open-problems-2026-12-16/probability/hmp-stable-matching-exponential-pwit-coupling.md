# Stable Poisson matching versus the PWIT up to exponential search volumes

[Holroyd–Martin–Peres, *Stable matchings in high dimensions via the Poisson-weighted infinite tree*, arXiv:1708.04519v2 (2017/2019), published Ann. Inst. H. Poincaré Probab. Stat. 56 (2020)](https://arxiv.org/abs/1708.04519), Proposition 4.1 couples the complete descending search trees up to volume \(T\) for \(d>cT\). Their Proposition 5.1 obtains the asymptotic unmatched blue density in the asymmetric rule, with the sufficient dimension of order \((1/p)e^{1/p}\) for a fixed relative accuracy when blue probability is \(p\). Their Open Problem (v), printed p. 28, asks about high-dimensional matching distances, including the behavior of tail power bounds. The search below only investigates branches needed to decide the root match. This yields a coupling at volumes exponential in dimension, and a relative unmatched-density statement down to \(p\) of order \(1/d\). We do not infer fixed-\(d\) exponents from that high-dimensional range or solve the fixed-dimension perfect-matching question. Targeted searches by the paper, quantity and adaptive-coupling mechanism found no exact prior upgrade.

## 1. Statement

Let the total Poisson intensity in \(\mathbb R^d\) be 1. Give each point an independent color. From its Palm version let \(\xi_d\) be the origin's color, let \(D_d\) be its matching distance (infinite if unmatched), and put \(V_d=v_dD_d^d\), where \(v_d\) is the unit-ball volume. Use the same colors and compatibility on the Poisson-weighted infinite tree, whose children at every vertex carry independent rate-one Poisson edge weights, and denote the root color and matching weight by \((\xi_\star,V_\star)\). Consider either:
* **asymmetric two-color:** blue probability \(p\in(0,1)\); red–red and red–blue allowed, blue–blue forbidden;
* **equal different-color:** \(k\ge2\) equally likely colors, two different colors compatible. The one-color unrestricted rule also satisfies the same comparison below.

There are absolute constants \(\beta>0,C<\infty\) so that, for \(T_d=e^{\beta d}\), the two root colors and matching weights *censored at \(T_d\)* can be coupled to agree except with probability \(Ce^{-5\beta d}\), uniformly in \(p\) or \(k\). Censoring means replacing a value greater than \(T_d\) by \(\infty\). In both models the **uncensored** joint laws consequently have total variation distance \(O(e^{-\beta d})\).

In particular, in the asymmetric rule the intensity \(b_d(p)\) of blue points left unmatched satisfies, uniformly over \(0<p<1\),
\[
 b_d(p)=p e^{1-1/p}+O(e^{-\beta d}). \tag{1}
\]
The ratio to \(p e^{1-1/p}\) tends to one uniformly over \(p\ge 2/(\beta d)\); in particular there are unmatched points for all such \(p\) in sufficiently high dimensions. In the second rule, writing \(\zeta=1-1/k\) (or \(\zeta=1\) for unrestricted one-color matching),
\[
 \Pr(V_d>t)=\frac{1+O(e^{-4\beta d})}{1+\zeta t}
       \qquad (0\le t\le e^{\beta d}). \tag{2}
\]
For each fixed \(u\in(1,e^\beta]\), (2) gives \(\Pr(D_d>u v_d^{-1/d})\sim \zeta^{-1}u^{-d}\), a high-dimensional distance law rather than a tail asymptotic as \(t\to\infty\) at fixed \(d\).

## 2. Pruned search on the tree

To decide whether a point is available just below some weight \(t\), enumerate its compatible neighbors of weight \(u<t\) in increasing weight. Recursively test each for availability below \(u\), and stop at the first available neighbor. If none exists the point is still available; otherwise that first neighbor is its partner below \(t\). This recursion follows from stability in the absence of infinite descending chains, as in HMP Proposition 2.2 and its proof. For a child entered via a parent edge of weight \(u\), that parent edge cannot be used by the recursive test below \(u\). The full descending search is finite almost surely for every finite \(t\), with the expected number \(e^t\) of vertices on the tree (HMP Lemma 4.8); thus the pruned recursion is well-defined. At the root the procedure returns the exact first matching weight below the censoring threshold, or the no-match symbol.

Let \(p_i\) be the color probabilities, \(s_i(t)\) the conditional probability that a tree vertex of color \(i\) is available in its own subtree below \(t\), and \(F_i(t)\) the conditional mean number of recursive queries, including its own query, for this test. Denote compatibility by \(i\sim j\) and put \(x_i(t)=p_i s_i(t)\), \(m_i(t)=p_iF_i(t)\). A possible child at weight \(u\) of a compatible color \(j\) will be queried just when there is no successful earlier child. Other subtrees are independent, so under the one-child Palm calculation this event has probability \(s_i(u)\) and is independent of the queried child's own subtree. Campbell's formula gives
\[
 F_i(t)=1+\int_0^t s_i(u)\sum_{j\sim i}p_j F_j(u)\,du,\qquad
       m_i'=x_i\sum_{j\sim i}m_j. \tag{3}
\]
This counts exactly the queried children, not all possible descendants. One may still *expose* the whole child list of weights below the current threshold at each query to obtain the increasing scan order. For the total number \(N_{\rm exp}\) of exposed vertices, including the root and all children on these lists even if not queried later, we have
\[
 \mathbb E N_{\rm exp}\le 1+T\sum_i m_i(T). \tag{4}
\]
Indeed, the occurrence of a query and its threshold are determined before seeing that node's children; the full exposure then has Poisson mean at most \(T\). This expectation bound is for the uncapped tree procedure.

For the asymmetric rule write \(r=x_R,b=x_B\). The independent child calculation gives the original HMP equations \(r'=-r(r+b),\ b'=-br\), with \(r(0)=1-p,\ b(0)=p\). In particular,
\[
 r(t)\le(1+t)^{-1},\qquad b_\infty=p e^{1-1/p},\qquad
              0\le b(t)-b_\infty\le r(t). \tag{5}
\]
For completeness, dividing the equations gives \(r/b=(1-p)/p+\log(b/p)\). The nonnegativity of \(r\) bounds \(b\) below by \(p e^{1-1/p}\); since \(r(t)\to0\), this lower bound is the limit. The last bound of (5) follows by monotonicity of \(b-r\), whose derivative is \(r^2\).

We claim \(\sum_i m_i(t)\le C(1+t)^2\), uniformly in \(p\). Up to \(t_0=1/b_\infty\), (3) gives \((m_R+m_B)'\le(r+b)(m_R+m_B)\). By (5) its logarithmic integral is at most \(2\log(1+t)+b_\infty t\), so the claim holds there. After \(t_0\), use \(z=b_\infty(t-t_0)\). We have \(r(t)\le b_\infty e^{-z}\), since \(r(t_0)\le b_\infty\) and \(r'\le-b_\infty r\); also \(b(t)\le2b_\infty\). In \(z\) time,
\[
 \frac{dm_R}{dz}\le e^{-z}(m_R+m_B),\qquad
 \frac{dm_B}{dz}\le2m_R .
\]
Monotonicity of \(m_R\) gives \(m_B(z)\le m_B(0)+2z\,m_R(z)\), where the zero argument here refers to \(t=t_0\). Thus the coefficient in the resulting scalar Grönwall bound on \(m_R\) is \((1+2z)e^{-z}\), integrable on \([0,\infty)\), and its forcing is bounded by \(m_B(0)e^{-z}\). Hence \(m_R(z)\le C(m_R(0)+m_B(0))\), and \(m_R(z)+m_B(z)\le C(1+z)(1+t_0)^2\le C'(1+t)^2\). For the last inequality use \(1+z=t/t_0\), \(t\ge t_0\ge1\). This proves the claim.

For equal different-color matching, symmetry and the same independent-child calculation give all \(s_i(t)=(1+\zeta t)^{-1}\). Then all \(F_i(t)=1+\zeta t\) by (3). The one-color calculation is identical with \(\zeta=1\). In particular, in every model of the statement,
\[
                  \mathbb E N_{\rm exp}\le C(1+T)^3. \tag{6}
\]

## 3. Coupling the queries in Euclidean space

Use the ball-exposure coupling of HMP §4, but follow the adaptive pruned search rather than the full descending tree. For any \(T\) set \(R=(T/v_d)^{1/d}\). At a queried Euclidean point \(x\) with threshold \(t\le T\), expose the entire open ball of volume \(t\) centered at \(x\). The true points in its unexplored part are a fresh marked Poisson process conditional on the past: the ball is chosen from exposed information, and Poisson independence on the unexplored region holds inductively after each such query. Independently sample a supplementary marked Poisson process on its already-explored part. Their union gives the correct homogeneous Poisson child list for the tree query, by mapping relative radii \(r\) to weights \(v_dr^d\). If the supplement is nonempty, declare failure; otherwise the new lists match, provided there are no unintended known neighbors. On a failure, complete the independent tree offspring and the Euclidean process using their proper conditional marginal laws.

We impose the following conservative geometric checks on every full exposed list, including points that never get queried. A new point must be at distance at least \(R/2\) from its parent. A new point must be at distance greater than \(R\) from every previously discovered point other than its parent, and all new siblings must be at pairwise distances greater than \(R\). Thus throughout a successful search all distinct discovered points have mutual distance at least \(R/2\), and the only edges of length at most \(R\) between them are tree edges. The original points already known in a current query ball give no extra child: the point itself is excluded, its parent lies at the threshold distance and is excluded by strict inequality, and no other old point is within distance \(R\). A successful search therefore returns the same censored answer in the two models.

Here are explicit estimates, including the stopping cap. Write \(a=-\tfrac12\log(15/16)>0\). The intersection of two balls of radii \(\le R\) whose centers are separated by at least \(R/2\) lies in a ball of radius \(\sqrt{15/16}\,R\) about the midpoint of the centers, by the parallelogram identity. Its volume is at most \(T e^{-ad}\) (one may enlarge both balls to radius \(R\) first). Stop if the total number of exposed tree points exceeds \(K\). Before a given query there are then at most \(K\) such points and at most \(K\) prior queried balls. Conditional on the successful past, the expected supplementary count and the expected number of new-child/old-nonparent pairs at distance \(\le R\) are each at most \(KT e^{-ad}\), by the intersection bound. The chance of a child closer than \(R/2\) to its parent is at most \(T2^{-d}\). For a sibling pair with first member outside that half-radius ball the same intersection estimate and the Poisson second factorial moment give a probability upper bound \(T^2e^{-ad}\); pairs involving a member in the half-radius ball are already charged. These bounds can all use the supplemented full list since it has the correct conditional Poisson law. None requires independence conditional on a *future* successful completion.

Before cap overflow there are at most \(K+1\) queries, each at a previously discovered vertex queried at most once in the tree recursion. If the cap is reached before any geometric failure, the uncapped tree search, with its correct marginal law, has exposed more than \(K\) vertices. Thus (6), Markov and the preceding per-query union give total error at most
\[
 C\frac{(1+T)^3}{K}
   +C(K+1)\big[KT e^{-ad}+T^2 e^{-ad}+T2^{-d}\big]. \tag{7}
\]
Take \(\beta=a/64,\ T=e^{\beta d},\ K=\lceil e^{8\beta d}\rceil\). The first term is \(O(e^{-5\beta d})\); all remaining terms are smaller exponentials. This proves the joint censored coupling, not just an approximation of the separate one-time survival probabilities.

## 4. Removing the censoring and rare blues

In the asymmetric Euclidean model denote the two survivor intensities at volume cutoff \(T\) by \(b_d(T),r_d(T)\). Blue points that survive this cutoff but eventually match must use different red points also surviving the cutoff. By stationary mass transport,
\[
 b_d(T)-r_d(T)\le b_d(p)\le b_d(T).
\]
The corresponding tree inequality follows from (5). The censored coupling approximates \(b_d(T),r_d(T)\) by \(b(T),r(T)\) with errors \(O(e^{-5\beta d})\). Equation (5) and the displayed squeeze give (1). More quantitatively, for \(p\ge2/(\beta d)\), the increasing function \(p e^{1-1/p}\) is bounded below, for large \(d\), by \((2/(\beta d))e^{1-\beta d/2}\). The error relative to that value is \(O(d e^{-\beta d/2})\).

There are at most \(2r_d(T)\) units of intensity of points matched at weights greater than \(T\), because late matched red points form a subset of the surviving reds, and the late matched blues have distinct mates in that subset. The tree counterpart is at most \(2r(T)\) by (5). Both bounds are \(O(e^{-\beta d})\); combining with censored total variation establishes the full-law assertion in the asymmetric case. For the equal-color and one-color cases the probability of any finite matching above \(T\) is bounded by the total censored tail, already \(O(e^{-\beta d})\) for both laws. Finally, for \(0\le t\le T\) the censored law supplies absolute tail error \(O(e^{-5\beta d})\); division by the explicit tree tail, at least \(1/(1+T)\), yields (2).
