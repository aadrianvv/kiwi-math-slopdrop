# A quantitative terminal-rounding bound for free p-space embeddings

**Exact priority.** The qualitative and uniform embedding question in Albiac–Ansorena–Cúth–Doucha [*Lipschitz free spaces for \(0<p<1\)*, 2018 preprint, Question 6.2](https://arxiv.org/pdf/1811.01265#page=28) was already solved in full by Albiac–Ansorena [*Lipschitz extensions into \(p\)-Banach spaces, and canonical embeddings of Lipschitz-free \(p\)-spaces for \(0<p<1\)*, arXiv:2603.28193, 30 March 2026, Theorem 3.5](https://arxiv.org/pdf/2603.28193#page=15). Their Remark 3.6 gives the uniform bound \(\|\iota^{-1}\|^p\le A\) with \(A\approx 13982.5642\). We give an independent direct flow proof and a stronger bound over almost the entire \(p\)-interval. This is not a new solution of Question 6.2. The earlier Cúth–Raunig [*Canonical embedding of Lipschitz-free \(p\)-spaces*, Theorem 3.21 and §4](https://arxiv.org/pdf/2311.02920#page=18) solved ordinary metric spaces, used a reduction to weighted trees, and raised both the remaining \(p\)-metric question and a sharp-constant problem; the much stronger sharp constant they ask about is not claimed here.

**Theorem.** Let \(0<p<1\), let \((M,d,0)\) be a pointed \(p\)-metric space (so \(d^p\) is a metric), and let \(0\in N\subset M\) with the induced distance. For the canonical linearization
\(\iota:\mathcal F_p(N)\to\mathcal F_p(M)\), we prove
\[
 \|\mu\|_{\mathcal F_p(N)}^p
 \ \le\ \left(1+\frac4{1-p}\right)\|\iota\mu\|_{\mathcal F_p(M)}^p .
 \tag{1}
\]
Also \(\|\iota\|\le1\). Combining with the March 2026 theorem gives
\[
 \|\iota^{-1}\|^p\le \min\{A,\ 1+4/(1-p)\}.
\]
For example, at \(p=1/2\) the new base in this \(p\)-th-power bound is \(9\), versus about \(13983\) in the previous \(p\)-metric estimate. The new argument works for every real \(p\)-metric space without separability, completeness, or a Lipschitz extension theorem. It rounds each individual molecule's flow and does not assert a common linear projection or complementation result. The real scalar convention is that of the defining paper, [§§2.2 and 4.1](https://arxiv.org/pdf/1811.01265#page=4).

## 1. Reduction to a finite signed flow forest

On a real finitely supported molecule \(b:M\to\mathbb R\) with \(\sum_x b(x)=0\), the defining Arens–Eells formula [Albiac–Ansorena–Cúth–Doucha, (4.12) and Theorem 4.10](https://arxiv.org/pdf/1811.01265#page=14) is
\[
 \|b\|_{\mathcal F_p(M)}^p
 =\inf\left\{\sum_e |a_e|^p d(x_e,y_e)^p:
           b=\sum_e a_e(\mathbf 1_{x_e}-\mathbf 1_{y_e}),
           \ \text{finite sum}\right\}.
 \tag{2}
\]
In these coordinates \(\delta(x)=\mathbf1_x-\mathbf1_0\), and the free space is the completion. We prove the lower side of (1) by rounding an arbitrary finite representation of a molecule supported on \(N\).

Regard the representation as a signed flow with divergence \(b\). Merge repeated unoriented edges by subadditivity of \(|\cdot|^p\) and drop all zero coefficients. If the undirected support has a cycle, add a real circulation along that cycle, leaving divergence unchanged. On the interval of circulation values about zero on which signs do not change, the cost is concave. If both boundary values are finite, some endpoint costs no more than zero circulation and removes an edge. If the interval is unbounded one way, all oriented coefficients on the cycle have the same sign; moving to the finite endpoint decreases their magnitudes. Iteration gives a forest of no greater cost, still with all retained edge coefficients nonzero. Each component has total mass zero; a nontrivial component has no leaf with zero mass because its unique incident flow is nonzero.

Consider one nontrivial tree. For each vertex \(x\) with \(b(x)\ne0\), attach a new leaf with label \(x\) and zero edge length and put the mass on that leaf rather than on \(x\). Label each old vertex by itself; the endpoints of every artificial edge thus have the same label in \(M\). Every remaining mass is at a leaf, all leaves have nonzero mass and labels in \(N\), and every edge has nonzero flow (the added edges have absolute flow \(|b(x)|\)). Root at any of the old vertices, now zero-balance and internal. Write \(a(v)\) for the signed sum of leaf masses below a vertex \(v\), including the leaf itself when \(v\) is a leaf, and let \(F(v)=|a(v)|^p\). For an edge with child \(v\), the oriented flow, in the direction contributing \(+a(v)\) at the child, is \(a(v)\) by conservation. In particular \(F(v)>0\) for every nonroot vertex and \(F(\mathrm{root})=0\). If \(w_e\) is \(d(x_e,y_e)^p\) on each original edge and zero on artificial edges, the tree cost is \(\sum_{e=(v,u),\,u\text{ child}}w_e F(u)\).

## 2. Child probabilities with a telescoping budget

For each internal vertex \(v\) with children \(u_1,\ldots,u_k\), put \(F_i=F(u_i)\), \(S=\sum_i F_i\), and \(F_*= \max_i F_i\). Set \(C=2/(1-p)\). We claim there are probabilities \(q(v,u_i)\) satisfying
\[
 q(v,u_i)\bigl(S-F_i+C F(v)\bigr)\le C F_i .
 \tag{3}
\]
There are no zero denominators in the proof below: \(F_i>0\), if \(k=1\) then \(F(v)=F_1>0\), and the zero-balance root necessarily has at least two children with nonzero signed flows.

To prove the claim, put \(t_i=|a(u_i)|\) and \(t_*=\max_i t_i\). Even with oppositely signed children, \(F(v)\le(\sum_i t_i)^p\). Applying concavity at \(t_*>0\) and using \(t_i\le t_*\) gives
\[
 F(v)\le t_*^p+p\,t_*^{p-1}\sum_{\mathrm{other}\ i}t_i
       \le F_*+p(S-F_*).
\]
Here “other” omits one maximizing child. Hence \(C(S-F(v))\ge2(S-F_*)\), while
\[
 \frac{S^2-\sum_i F_i^2}{S}
 \le\frac{S^2-F_*^2}{S}\le2(S-F_*).
\]
By weighted Cauchy–Schwarz,
\[
 \sum_i \frac{C F_i}{S-F_i+C F(v)}
 \ \ge\ \frac{C S^2}{S^2-\sum_i F_i^2+C F(v)S}
 \ \ge\ 1.
\]
Normalizing these positive bounds to sum to one proves (3).

## 3. Random terminal rounding controlled edge by edge

Independently at each internal vertex choose one child with the preceding probabilities. Let \(\tau(v)\) be the terminal leaf reached by following chosen children from \(v\), and \(\tau(v)=v\) at a leaf. Write \(\ell(\tau(v))\in N\) for its label. Replace each original or artificial edge with child \(u\) and parent \(v\) by the terminal molecule with coefficient \(a(u)\) on \(\mathbf1_{\ell(\tau(u))}-\mathbf1_{\ell(\tau(v))}\). By linear conservation at each internal vertex, the sum is \(b\) on the component; a chosen edge is collapsed. Since \(d^p\) satisfies the triangle inequality along the underlying tree paths (zero-length artificial edges have equal endpoint labels), the cost of this representation is bounded by
\[
 \sum_e w_e \sum_{\substack{(v,u)\text{ child edge}:\\
            e\text{ is on the path }\tau(v)\leftrightarrow\tau(u)}} F(u).
 \tag{4}
\]
The cost here is the cost of a candidate finite representation in (2), so repeated edges need not be combined.

Fix \(e=(v_1,v_0)\), with \(v_0\) its child, and let \(v_1,\ldots,v_h\) continue upward to the root. Write \(F_i=F(v_i)\), \(S_i=\sum_{u\text{ child of }v_i}F(u)\), \(q_i=q(v_i,v_{i-1})\) and \(R_i=\prod_{j=1}^{i-1}q_j\) (empty product one). An edge with parent \(v_i\) and child \(v_{i-1}\), including \(e\) itself when \(i=1\), has its image cross \(e\) exactly when the child representative follows the descending path through \(e\) and \(v_i\) chooses a different child. Its expected load is \(R_i(1-q_i)F_{i-1}\). For a different child of \(v_i\), its image crosses \(e\) exactly when \(v_i\)'s representative goes through \(e\); all these sibling contributions total \(R_iq_i(S_i-F_{i-1})\) in expectation. These exhaust all contributions: the children of a parent not on the ancestor path have all their representatives confined to one side of \(e\).

By (3),
\[
 q_i(S_i-F_{i-1})\le C(F_{i-1}-q_i F_i).
\]
And \(F_i\le S_i\), so
\[
 (1-q_i)F_{i-1}
 = F_{i-1}-q_iF_i+q_i(F_i-F_{i-1})
 \le (1+C)(F_{i-1}-q_i F_i).
\]
Therefore the total expected load in (4) on \(e\) is at most
\[
 (1+2C)\sum_{i=1}^h R_i(F_{i-1}-q_i F_i)
   =(1+2C)F_0.
\]
The equality is telescoping, since \(R_{i+1}=R_iq_i\) and \(F_h=0\). This estimate also applies to artificial edges, whose cost weights are zero. Summing over \(e\) and taking a realization no worse than the expectation gives a terminal-only representation of cost at most \(1+2C\) times the initial forest cost. Apply this in every component and sum.

Finally infimize over the arbitrary finite representations in \(M\) from (2). This proves \(\|b\|_{\mathcal F_p(N)}^p\le (1+2C)\|b\|_{\mathcal F_p(M)}^p\) for every finitely supported molecule on \(N\). The opposite inequality is immediate by testing the same representations in \(M\). Continuity and density extend the bounds to the completions, and the lower bound gives a closed isomorphic image. The child probabilities, and hence the rounding, depend on the individual input molecule; the proof deliberately makes no bounded linear projection assertion.


## 4. A second, \(q\)-sensitive bound from positive tree interpolation

For \(0<p\le q\le1\), the flow reduction also gives
\[
 \|\iota^{-1}\|\le 8^{1/q}
 \quad\hbox{if }d^q\hbox{ is a metric}.
 \tag{5}
\]
In particular the bound for ordinary metrics is independent of \(p\). For \(q=p\), combine (5) with (1) to get the uniform \(p\)-th-power bound \(\min\{8,1+4/(1-p)\}\). This does not attain Cúth–Raunig's conjectural \(2^{1/q}\). We use the positive interpolation construction of [Matoušek, *Extension of Lipschitz mappings on metric trees* (1990), §2](https://dml.cz/bitstream/handle/10338.dmlcz/106823/CommentatMathUnivCarol_031-1990-1_13.pdf#page=5), tracking its constant and gluing couplings on the underlying tree. The constant-order tree 0-extension principle is classical (see also [Englert et al., *Vertex Sparsifiers: New Results from Old Techniques*, §4](https://doi.org/10.1137/130908440)); an explicit 42 bound via a different rounding is in the proof of [Troy Lee, *Finding and Certifying Weighted Minimum Cuts with Cut Queries*, Lemma 25](https://arxiv.org/pdf/2611.03107#page=29).

**Positive interpolation.** Let \(T\) be a finite weighted tree with positive edge lengths, realized with its geodesic intervals, \(S\) a nonempty set of terminal vertices, and \(r(x)=d_T(x,S)\). We construct \(\nu_x\), a probability on \(S\), with \(\nu_s=\delta_s\) for \(s\in S\) and \(W_1(\nu_x,\nu_y)\le8d_T(x,y)\), where \(W_1\) is the minimum expected terminal distance over couplings. In each component \(U\) of \(T\setminus S\), choose a root point \(b\) and orient away from it. An anchor \(v\) covers the part of its descendant subtree at distance \(<h_v=r(v)/2\); points in this subtree at distance exactly \(h_v\) are new anchors, with predecessor \(v\). Start at \(b\) and repeat. No covered slab or anchor can meet a terminal, as its distance from its anchor is at most \(r(v)/2\). The rooted slabs partition \(U\): for any \(x\in U\), the compact root-to-\(x\) segment avoids \(S\), hence \(r\) has a strictly positive minimum there and only finitely many slab steps can precede \(x\).

Fix any nearest terminal \(s(v)\) for each anchor (ties arbitrary). On the initial slab use \(\delta_{s(b)}\). On a slab with anchor \(v\) and predecessor \(u\), at distance \(a=d_T(x,v)\) from \(v\), put
\[
 \nu_x=(1-a/h_v)\delta_{s(u)}+(a/h_v)\delta_{s(v)}.
\]
In particular the new anchor starts at its predecessor's terminal mass, which matches the limit from the previous slab. Now \(r(v)\ge r(u)-h_u=r(u)/2\), and
\[
 d_T(s(u),s(v))\le r(u)+h_u+r(v)\le4r(v)=8h_v .
\]
Within every slab ordinary two-atom coupling bounds its \(W_1\) slope by \(8\). Splitting a path inside \(U\) at slab boundaries (finitely many on each of the two root paths) gives the same Lipschitz bound in \(U\). Both terminals used at \(x\) are within \(7r(x)\) of \(x\): one distance is at most \(h_v+r(v)\), the other at most \(h_v+h_u+r(u)\le(7/2)r(v)\), and \(r(x)\ge r(v)/2\). Thus the masses converge in \(W_1\) to \(\delta_s\) as \(x\to s\in S\). By splitting at terminals, the bound holds across components as well.

**Rounding the flow.** At each discrete tree edge choose an optimal coupling of the endpoint masses \(\nu\). Sample a root label and sample children conditionally using these edge couplings; their consistency at common vertices, with no cycle, gives each edge exactly its prescribed joint law. This produces a single random terminal-fixing map \(f\) with \(\mathbb E d_T(f(x),f(y))\le8d_T(x,y)\) on every original discrete edge. Use the flow forest of §1 before adding artificial edges, with edge lengths \(d(x,y)^q>0\) and the component's molecule support as terminals. Replace each flow edge by the same coefficient on its new terminal pair, which leaves divergence unchanged. Because \(d(f(x),f(y))^q\le d_T(f(x),f(y))\), Jensen for \(t^{p/q}\) gives
\[
 \mathbb E\,d(f(x),f(y))^p
 \le \big(\mathbb E\,d_T(f(x),f(y))\big)^{p/q}
 \le 8^{p/q}d(x,y)^p .
\]
Averaging the cost, choosing a realization, infimizing in (2), and completing prove (5).
