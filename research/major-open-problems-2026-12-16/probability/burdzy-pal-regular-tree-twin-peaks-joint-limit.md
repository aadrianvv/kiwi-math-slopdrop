# The joint limit of twin peaks on regular trees

Let \(\mathcal T\) be the infinite tree rooted at \(o\) with \(d+1\) children at the root and \(d\) children at all other vertices, where \(d\ge2\) is fixed. Let \(\mathcal T_k\) be its levels \(0,\ldots,k\). Uniformly label the vertices by distinct ranks and condition on exactly two local maxima. Write \(K_1,K_2\) for their vertices in decreasing order of label, \(|x|\) for depth, and \(\xi_k\) for the path from \(o\) to \(K_2\), viewed through its finite prefixes.

**Theorem.** As \(k\to\infty\), \((K_1,k-|K_2|,\xi_k)\) converges jointly to independent \((X,R,\xi)\). The ray \(\xi\) is uniform (first child uniform among \(d+1\), all subsequent choices uniform among \(d\)). The law of \(X\) assigns to each vertex of depth \(a\) mass proportional to
\[
 q_a=\prod_{j=1}^a\big[(d+1)d^{j-1}-1\big]^{-1},\qquad q_0=1.
 \tag{1}
\]
This is the same limiting vertex law as in the **one**-peak model. The nonnegative integer \(R\) has mass at \(r\) proportional to \(d^{-r}w_r\), with the positive and bounded constants \(w_r\) explicitly given below. In particular,
\[
 \operatorname{dist}(K_1,K_2)-k
 \ \Longrightarrow\ |X|-R-2|X\wedge \xi|,
 \tag{2}
\]
where \(X\wedge\xi\) is the last common vertex of their paths from \(o\). The root is the most likely individual site for the highest peak, but its limiting probability is strictly less than \(1/2\) because the total depth-one weight is \((d+1)/d>1\).

[Burdzy and Pal, *Twin peaks*, Random Structures & Algorithms 56 (2020), 432–460, §7, Theorem 7.2](https://doi.org/10.1002/rsa.20883) proves root maximization of the most likely ordered pair for \(d\ge10\), comparability of probabilities when the higher peak is at the root, and concentration of the interpeak distance around \(k\) on a \(\sqrt{k}\) scale for \(d\ge3\) ([author arXiv pp. 16–17](https://arxiv.org/pdf/1606.08025#page=16)). Their one-peak hook product and cut observation are the starting points. The joint depth-deficit/ray law and tight \(\operatorname{dist}-k\) limit here are not in those results. This is about the regular trees, not the separate square-grid two-peak conjecture. Searches for the exact regular-tree joint limit found the original comparability and concentration results, not this law.

## 1. One peak and an upper bound summable over all cuts

Use independent continuous uniform \([0,1]\) labels, which induce the desired rank law. In a tree \(T\) with a specified sole peak at \(u\), labels must decrease away from \(u\): any edge directed the other way would allow an uphill path to a peak in the component away from \(u\). If \(s(v)\) denotes the descendant size when rooting at \(u\), including \(v\), the probability \(P_1(T,u)\) of this event is \(\prod_v s(v)^{-1}\) (Burdzy–Pal (6.1)). Moreover conditional on it, each label is its parent label times an independent \(\operatorname{Beta}(s(v),1)\) factor, taking the artificial parent label of \(u\) to be 1. To see both facts, integrate over the root label \(z\): by scaling, every branch of size \(n\) contributes its one-peak probability times \(z^n\). The root density is therefore \(s(u)z^{s(u)-1}\), and the rescaled branches conditional on that label are independent with the same laws recursively. Equivalently, the negative logs of the factors are independent rate-\(s(v)\) exponentials. Rerooting across an edge whose far component has size \(b\) multiplies the one-peak probability by \(b/(|T|-b)\) by canceling all unchanged hook factors.

Write \(M_h=(d^{h+1}-1)/(d-1)\) for the size of a full \(d\)-ary subtree of height \(h\); \(|\mathcal T_k|=N_k=1+(d+1)M_{k-1}\). Put \(p_k=P_1(\mathcal T_k,o)\). Upon cutting an edge whose original child \(b\) is at depth \(s=k-h\), let \(B\) be its descendant subtree of size \(M_h\), and \(A\) the part containing \(o\). Then
\[
 \frac{P_1(A,o)P_1(B,b)}{p_k}\le C_d.
 \tag{3}
\]
Only the \(A\)-ancestors of \(b\) have changed hook factors; the ratios are \(N_k/(N_k-M_h)\le (d+1)/d\) at \(o\), and \(M_{k-j}/(M_{k-j}-M_h)\le(1-d^{j-s})^{-1}\) at depths \(1\le j<s\). These have bounded product. Along a path in \(A\) from \(o\) to a prospective peak \(x\) of depth \(a\), the far size in the reroot ratio at depth \(j\) is at most \(M_{k-j}\le d^{1-j}M_{k-1}\), whereas the other component has size at least \(N_k-2M_{k-1}\ge(d-1)M_{k-1}\). Thus
\[
 P_1(A,x)/P_1(A,o)\le d^{-a(a-1)/2}.
 \tag{4}
\]
In \(B\), at distance \(j\ge1\) from \(b\), the reroot factor is at most \(d^{-j}/(1-d^{-j})\le 2d^{-j}\), so \(P_1(B,y)/P_1(B,b)\le 2^a d^{-a(a+1)/2}\) at distance \(a\). Both relative weights are summable over the respective component vertices, with tails tending to zero uniformly in \(k\) and the cut.

If a labeling has exactly two peaks, the edges off the path between them decrease away from that path, by the uphill argument above. Hence the path has exactly one valley (the sequence decreases then increases), and cutting an edge incident to the valley gives one peak in each part. Call an edge admissible if its cut does give one peak in each part at the two original peaks. Ignoring the across-edge inequality gives the upper bound \(P_1(A,x)P_1(B,y)\) for admissibility with those component peak sites. The number of edges at cut height \(h\) is \((d+1)d^{k-h-1}\). Therefore (3)–(4), after summing over all cut edges and locations, imply that the mass of labelings having **any** admissible cut of height \(h>H\) or with \(A\)-peak of depth \(>J\), divided by \(d^kp_k\), is at most
\[
 C_d\left(d^{-H}+\sum_{a>J}d^a d^{-a(a-1)/2}\right).
 \tag{5}
\]
The same sum without restrictions bounds the total two-peak probability by \(C_d d^kp_k\). For good cuts with \(h\le H\), the chance that the higher peak is the \(B\)-peak is negligible on this scale for fixed \(H\): the maxima of the two independently one-peak labelings have Beta laws of their respective sizes, so the probability that the \(B\)-maximum is larger is \(M_h/N_k\le M_H/N_k\). The additional admissibility condition can only lower this bound. Thus, outside mass negligible as \(H,J\to\infty\), the first peak is the \(A\)-peak at depth at most \(J\), and the second is in \(B\) at depth at least \(k-H\).

## 2. The local count at a fixed leaf deficit

Fix \(x\) at depth \(a\) and \(y\) at depth \(k-r\), where \(a,r\) are fixed. Along the path from \(y\) toward \(x\), write \(w_j\) for the vertex at distance \(j\) from \(y\). For fixed \(i\ge1\) and all large \(k\), \(w_i\) and \(w_{i+1}\) are ancestors of \(y\) strictly below its last common ancestor with \(x\). A valley at \(w_i\) is represented by cutting \(w_iw_{i+1}\) and requiring the single peaks \(x\) in \(A\), \(y\) in \(B\), with \(L(w_i)<L(w_{i+1})\). This is necessary and sufficient for exactly those two peaks and that valley, since the two monotone paths meet there. These cases are disjoint for different \(i\). For the order \(K_1=x,K_2=y\), also require \(L(x)>L(y)\).

Define
\[
 D_{r,i}=\prod_{j=0}^{i-1}\frac{M_{r+j}}{M_{r+i}-M_{r+j}},\qquad
 C_{r,i}=\prod_{j=i+1}^{\infty}\frac{M_{r+j}}{M_{r+j}-M_{r+i}}.
\]
Cutting \(B\) of size \(M_{r+i}\) from the full tree rooted at \(x\) changes the \(A\)-side hook product by the ratios of old to new descendant sizes along the path \(x\) to \(w_{i+1}\). For vertices \(w_j\) below the last common ancestor, \(j\ge i+1\), these are \(M_{r+j}/(M_{r+j}-M_{r+i})\). The remaining at most \(a+1\) sizes before cutting are at least \(N_k-M_{k-1}\) (their \(x\)-side component is contained in one original root branch), so their ratios tend to one. Restoring \(B\) initially with root \(w_i\) would cancel all its unchanged hooks. Rerooting it from \(w_i\) to \(y\) then multiplies by \(D_{r,i}\). Finally rerooting the full tree from \(o\) to \(x\) multiplies \(p_k\) by \(\prod_{j=1}^a M_{k-j}/(N_k-M_{k-j})\), which tends to \(q_a\) in (1). Thus
\[
 P_1(A,x)P_1(B,y)/p_k\ \longrightarrow\ q_a D_{r,i}C_{r,i}.               \tag{6}
\]
For fixed \(a,r,i\) these comparisons and limits are uniform in the choice of \(y\) of the stated depth; the last common ancestor's depth is at most \(a\), so the regular tail of the first product tends uniformly to its infinite product.

Under the two independently conditioned one-peak labelings, use independent rate-one exponentials on the paths. The negative log of \(L(w_i)\) has law
\[
 V_{r,i}= \frac{E'_0}{M_{r+i}}+
           \sum_{j=1}^i\frac{E'_j}{M_{r+i}-M_{r+j-1}},
\]
because the path is directed from \(y=w_0\) through \(B\). The negative log of \(L(w_{i+1})\) converges to the independent random variable
\[
 U_{r,i}=\sum_{j=i+1}^{\infty}\frac{E_j}{M_{r+j}-M_{r+i}}.
\]
This convergence holds by coupling the fixed-rate terms: their expected tail is summable, and the at most \(a+1\) shallow rates tend to infinity. The same uniformity in \(y\) applies. The difference has no atom at zero, and \(L(x)>L(y)\) fails with probability only \(M_{r+i}/N_k\). Therefore the boundary and order inequalities together have limiting probability \(\pi_{r,i}=\Pr(V_{r,i}>U_{r,i})>0\). This and (6) give the limiting contribution \(q_a D_{r,i}C_{r,i}\pi_{r,i}\).

The promised constants are
\[
 w_r=\sum_{i\ge1}D_{r,i}C_{r,i}\pi_{r,i}.
 \tag{7}
\]
They are positive and uniformly bounded: \(D_{r,i}\le 2^i d^{-i(i+1)/2}\) and \(C_{r,i}\le\prod_{\ell\ge1}(1-d^{-\ell})^{-1}\) by the same geometric size ratios. The summands are explicit expectations of convergent sums of independent exponentials.

## 3. Assemble the joint limit

For a fixed \(x,r\) and any fixed cylinder of rays \(J_0\), the fraction of vertices \(y\) at depth \(k-r\) whose root path has that prefix is exactly the uniform ray mass of \(J_0\) for all large \(k\). There are \((d+1)d^{k-r-1}\) such vertices before imposing the prefix. Restrict the unique valley cut toward \(x\) to height at most \(H\). For all large \(k\) these are exactly the cases in §2 with \(r+i\le H\): a cut on the other side of the last common ancestor would have child depth at most \(a\), hence height at least \(k-a\). Summing the fixed finitely many local limits now gives, divided by \(d^kp_k\), the limit
\[
 \frac{d+1}{d}\,q_a d^{-r}\, \Pr(\xi\in J_0)
       \sum_{1\le i\le H-r}D_{r,i}C_{r,i}\pi_{r,i}.
\]
The omitted mass is at most the high-cut term in (5) because the designated valley cut is itself admissible. Sending \(H\to\infty\) gives the same formula with \(w_r\). The two location tails in (5) and the higher-peak ordering bound ensure tightness of \(x,r\) for these unnormalized measures; the ray boundary is compact. The total limiting mass is therefore the sum of the displayed masses over \(x,r\), finite and positive by (1) and (7). This identifies the two-peak normalizing constant as well as the conditional limit, and it factorizes into the three asserted laws. Equation (2) follows from the tree distance formula: for a fixed \(x\), the common ancestor is determined by finitely many ray coordinates. The one-peak comparison is obtained directly by rerooting as in §2 and summing the same summable reroot bounds.
