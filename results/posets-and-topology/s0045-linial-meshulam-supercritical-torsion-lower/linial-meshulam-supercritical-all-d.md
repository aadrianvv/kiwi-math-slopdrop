# Supercritical 2-primary torsion in every Linial–Meshulam dimension

**Theorem.** For every fixed \(d\ge2\) and fixed \(c>c_d\), where \(c_d\) is the Linial–Peled real top-homology threshold, 
\[
  \liminf_{n\to\infty}\Pr\bigl(
       H_{d-1}(Y_d(n,c/n);\mathbb Z)\text{ has nonzero 2-primary torsion}
  \bigr)>0.
\]
There is in fact a Poisson lower tail for the torsion 2-rank at that fixed density. This upgrades the dimension-two red reserve result in [the dimension-two paper](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/3354ebe13de0c252aa5e91e571d1fe92b492ba41/research/major-open-problems-2026-12-16/topology/linial-meshulam-supercritical-2torsion.md); it does not rely on that dimension-two geometry, on Xu, or on any finite-field Betti theorem. It refutes the fixed supercritical direction of the Łuczak–Peled no-torsion conjecture [as stated in KLNP, Conjecture 1](https://arxiv.org/pdf/1710.05683#page=2) in *every* dimension \(d\ge2\). It says nothing about a shrinking critical window, whp occurrence at fixed density, the largest torsion group during the process, or odd primes. For comparison, [Xu v2](https://zenodo.org/records/23644679) advertises only the positive integral 2-torsion statement in dimension two for fixed \(c\ge58/5\).

## 1. Blue rational shadow in dimension \(d\)

Use the full \((d-1)\)-skeleton, and independently mark each \((d-1)\)-face (a \(d\)-subset) red with a small fixed probability \(\epsilon>0\). Each potential \(d\)-simplex (a \((d+1)\)-subset) has an independent uniform birth clock. First expose only the blue \(d\)-simplices, meaning that all their \((d-1)\)-facets are blue, with clock cutoff \(c/n\). Denote the sampled blue collection by \(S\).

Take \(c_0\in(c_d,c)\). By [Linial–Peled, Theorem 1.3](https://arxiv.org/pdf/1410.1281#page=3), the unmasked complex at \(c_0/n\) has \(\beta_d(\mathbb Q)\ge b n^d\) whp for some \(b>0\). Its red-touching deletions are at most \(bn^d/2\) whp if \(\epsilon\) is small enough: the red count is at most \(2\epsilon\binom nd\) whp, each red face excludes at most \(n-d\) possible \(d\)-simplices, and conditional on the marks the count born by \(c_0/n\) is binomial with expectation \(O_{c_0,d}(\epsilon n^d)\). Thus the masked top Betti is at least \(bn^d/2\) whp.

For sampled blue \(S'\) let \(\mathcal Q(S')\) be the set of all *blue* \(d\)-simplices \(f\) with \(\partial f\in\operatorname{span}_{\mathbb Q}\partial S'\), including the sampled ones. It is increasing and marks exactly the dependent subsequent additions. Conditional on the marks, the blue simplex order is uniform. There are at least \(b_0 n^{d+1}\) possible blue simplices whp, with fixed \(b_0>0\), by the same aggregate red-count bound. Those arriving up to \(c_0/n\) number at most \(K_0 n^d\) whp. Stop counting dependent arrivals at the first state with \(|\mathcal Q|\ge\delta n^{d+1}\), assigning zero counted successes after stopping. Before stopping and among the first \(\lfloor K_0n^d\rfloor\) arrivals the conditional success probability is at most \(2\delta/b_0\), since the choice is uniform among the remaining blue simplices. Choose \(\delta>0\) with \(2\delta K_0/b_0<b/4\). Binomial upper-tail domination then forbids reaching \(bn^d/2\) successes without crossing the shadow threshold, whp. By the blue Betti bound and monotonicity,
\[
                     |\mathcal Q(S)|\ge\delta n^{d+1}\qquad\text{whp}.
\]
No red-touching simplex has been exposed when finding this shadow.

## 2. A balanced odd necklace with an exact \(\pm2\) seam

Set \(q=d+1\). Take a cyclic word \(c_0,\dots,c_{f-1}\) of replacement colors in \(\{0,\dots,q-1\}\): use ten repetitions of \(0,1,\dots,q-1\), insert one extra word \(0,1,2\) between two repetitions, and read cyclically. Thus \(f=10q+3\) is odd; neighboring colors (including the seam) are distinct, and the gap between consecutive occurrences of any color is at most \(q+3<f/2\).

Let \(v_i\) be a distinct abstract vertex of color \(c_i\). At time \(i\) use the facet \(F_i\) consisting of the most recently born vertex of each color in cyclic order up to and including \(i\). There are \(f\) vertices and \(f\) distinct \(d\)-simplices. \(F_i,F_{i+1}\) share a \((d-1)\)-face \(G_i\), missing color \(c_{i+1}\). Nonneighbors share at most \(d-1\) vertices: on the shorter circular transition arc (of length at least 2 and at most \(f/2\)), at least two colors are replaced, and on the complementary longer arc every color is replaced; each of the two colors replaced on both arcs has distinct current vertices at the ends. For each \(F_i\) the two shared \((d-1)\)-faces \(G_{i-1},G_i\) are distinct as \(c_i\ne c_{i+1}\). Each shared face occurs in exactly its two adjacent \(d\)-simplices, and every other facet of an \(F_i\) occurs only once. Call the \(f\) shared faces private; call the other \((d-1)\)-faces public.

The balance is strict: every set of motif simplices uses at least as many vertices as simplices, since \(F_i\) contains its own distinct birth \(v_i\). A nonempty proper subset of the \(F_i\) uses strictly more vertices: take an included \(F_i\) preceded by an excluded \(F_{i-1}\); since their replacement colors differ, \(F_i\) still contains \(v_{i-1}\), in addition to the births of all included simplices.

Orient all top simplices and their facets by the order of colors, and set \(C=\sum_{i=0}^{f-1}(-1)^i F_i\). The shared faces cancel except \(G=G_{f-1}\) at the seam (both coefficients there equal \((-1)^{c_0}\)); thus
\[
             \partial C=B+2sG,\qquad s=(-1)^{c_0},
\]
where \(B\) is a signed sum of public facets. This is purely a chain computation; no manifold theorem is used.

Give one fresh anchor \(u_a\) to each color \(a\); let \(u\) be the anchor of the missing color of \(G\). Use \(u*\) for the integral oriented cone operator on chains outside \(u\). Then
\[
 z=G-u*\partial G,\qquad w=B+2s\,u*\partial G
\]
are \((d-1)\)-cycles, and \(2s z=\partial C-w\). Indeed \(\partial(u*\partial G)=\partial G\), so the identities also cover \(d=2\) using an augmented 0-cycle for \(\partial G\). Every simplex of \(w\) is either public or one of the cone facets \(u*\sigma\) with \(\sigma\subset G\), \(|\sigma|=d-1\); all have distinct colors. A cochain equal to 1 mod two on the private faces and zero on all other faces pairs to 1 with \(z\), since no anchor is a private-face vertex.

## 3. A public shadow filling template

For each public or cone facet \(Q\) used as above, impose that every properly colored \(d\)-simplex on its original necklace vertices and all \(q\) anchors is in the blue shadow. A properly colored \(d\)-simplex here uses one vertex of each color. The resulting finite \(q\)-partite \(q\)-uniform requirement hypergraph \(H\) contains **no** simplex including a private \(d\)-set: the largest old-vertex support of a simplex from a public facet carrier is precisely the old public facet of size \(d\), and cone facet carriers use at most \(d-1\) old vertices. None of the \(f\) private faces is imposed blue; instead require these private \(d\)-sets red.

These shadow requirements imply that \(w\) is a rational boundary in \(S\). Here is an explicit acyclic-carrier argument. Let \(K\) be the complex of the public and cone facets (all their subfaces). Send each vertex to its color anchor via the simplex map \(\phi\). For any face \(\sigma\) of \(K\) the complete \(q\)-partite simplicial complex on its original vertices plus all anchors contains both \(\sigma\) and \(\phi(\sigma)\), and is nested with respect to subfaces, since \(\sigma\) lies in at least one chosen facet carrier. It is a cone, because \(\sigma\) has at most \(d\) old vertices and hence some color has only its anchor. Define the chain homotopy between identity and \(\phi\) inductively in \(\sigma\): the already corrected \(j\)-chain \(\sigma-\phi(\sigma)-H_{j-1}(\partial\sigma)\) is a cycle in that cone, and can be coned to its singleton-color anchor to obtain \(H_j(\sigma)\). In degree zero use augmentation (the difference has total coefficient zero). Thus \(w-\phi(w)\) bounds a \(d\)-chain in the union of the prescribed carriers, and \(\phi(w)\) bounds in the full anchor simplex. Every \(d\)-simplex used is in the blue rational shadow, so every boundary term is rationally generated by \(\partial S\). This verifies rational, not integral, filling, which is sufficient.

## 4. Counting red-protected sites without assuming independent shadow

Given a dense \(q\)-uniform hypergraph \(\mathcal Q\), every fixed complete \(q\)-partite \(q\)-uniform pattern with part sizes \(l_1,\dots,l_q\) has at least a constant times \(n^{l_1+\cdots+l_q}\) labeled homomorphisms into it. If its ordered \(q\)-tuple density is \(\theta>0\), the normalized lower bound is \(\theta^{\prod l_i}\): average in the last part and apply Jensen for the power \(l_q\), then apply the corresponding \(q-1\) dimensional Jensen bound to each link and average its density. The \(q=1\) base is the ordinary product moment. Apply this to a complete multipartite pattern containing the required \(H\). Thus the unconstrained shadow template has \(\Omega(n^{f+q})\) labelings, with constants dependent on \(c,d\).

Let \(R\) be the ordered indicator kernel of the iid red \(d\)-sets, zero on repeats. Whp its difference from constant \(\epsilon\) has normalized strong \(d\)-cut bound \(o(1)\):
\[
 \sup_{0\le \psi_j\le1}
 \left| n^{-d}\sum_x (R(x)-\epsilon)\prod_{j=1}^d \psi_j(x_{\widehat j})\right|
       =o(1).
\]
Here each \(x_{\widehat j}\) is the ordered \((d-1)\)-tuple with that coordinate omitted. Reduce by layer cake to zero-one functions, of which there are at most \(2^{d n^{d-1}}\) tuples. For each tuple, coefficients of an unordered edge in the independent sum are at most \(d!\), and repeated tuples cost \(O(n^{d-1})\). Hoeffding at excess \(n^{d-1/3}\) beats this union count. This bound is uniform over any adaptively chosen functions.

Now replace each of the \(f\) red private factors in the combined pattern count by its constant density \(\epsilon\) successively. On fixing all labels outside that private \(d\)-set, the remaining factors each involve a proper subset of its \(d\) labels: \(H\) has no simplex containing the whole private set, and all other private sets are distinct. Assign each factor to an omitted coordinate it does not use, multiplying ones assigned to the same coordinate, and apply the uniform strong \(d\)-cut bound. Thus the normalized joint count differs by \(o(1)\) from \(\epsilon^f\) times the shadow-template count. This does **not** conditionally treat the reserve as independent of its own blue shadow. Since \(c,d,\epsilon\) are fixed, this gives \(\Omega(n^{f+q})\) combined labelings. Remove noninjective labelings (at most \(O(n^{f+q-1})\)), then project away the anchors (at most \(n^q\) choices), giving \(\Omega(n^f)\) labeled necklace sites with some witness. Anchor witnesses can be chosen deterministically thereafter. Deduplicate identical motif face sets, which changes count by at most \(f!\); private faces are determined by the motif faces as the degree-two facets, so this preserves the site event.

## 5. Finish with the independent red-touch stage

Conditional on all first-stage data, now sample every red-touching \(d\)-simplex independently at probability \(c/n\), restoring the exact original LM distribution after forgetting marks. A site succeeds if its \(f\) motif \(d\)-simplices are present and all other \(d\)-simplices incident to any of its \(f\) private faces are absent. They are all red-touching: each motif simplex has two private red faces. The conditional success probability of each site is between \((c/n)^f(1-c/n)^{f(n-d)}\) and \((c/n)^f\), hence \(\Theta_{c,d}(n^{-f})\). On success, the mod-two cochain on its private faces is a genuine cocycle of the entire final complex, with two private faces per designated top simplex and none elsewhere. It evaluates 1 on \(z\). But \(2s z=\partial C-w\) and \(w\) is rationally filled, so the integral class of \(z\) has finite even order. This implies nonzero integral 2-primary torsion.

Good first stages have probability tending to one. The conditional expected number of successful deduplicated sites lies in \([\lambda_-,\lambda_+]\) for fixed \(0<\lambda_-\le\lambda_+<\infty\). For two distinct sites sharing \(k\ge1\) vertices and \(t\) faces, strict balance gives \(t<k\): if \(t>0\), the common faces form a proper subset of the first necklace's simplices and use at least \(t+1\) shared vertices. The conditional joint success probability is at most \((c/n)^{2f-t}\) and there are \(O(n^{2f-k})\) pairs for each pattern. Therefore overlapping successful pairs have probability \(O_{c,d}(1/n)\), whereas disjoint site events are independent: a \((d+1)\)-subset cannot touch two disjoint private \(d\)-sets when \(d\ge2\). This already gives the positive lower limit by the second moment.

As in the dimension-two companion, this also gives
\[
 \liminf_n\Pr\bigl(d_2(\operatorname{Tor} H_{d-1}(Y;\mathbb Z))\ge R\bigr)
          \ge\Pr(\operatorname{Pois}(\lambda_-)\ge R)
 \quad\text{for each fixed }R\ge1 ,
\]
where \(d_2(T)=\dim_{\mathbb F_2}T/2T\). Indeed in a tuple of fixed many distinct sites, the first vertex overlap adds strictly more new faces than new vertices (the earlier sites are disjoint, so apply \(t<k\) to each intersection); later sites add at least as many new faces as vertices because every face subset has at least its face count in vertices. Joint probabilities of overlapping tuples thus total \(O(1/n)\). Disjoint tuple events factor, so all conditional factorial moments are \(\lambda_n^r+o(1)\) with \(\lambda_n=\mathbb E[X\mid\text{first stage}]\). On good first stages \(\lambda_n\in[\lambda_-,\lambda_+]\); truncate on the negligible bad stages. Subsequence limits are mixed Poisson with parameter supported in that compact interval (their factorial moment sequences determine the law). Successful sites are vertex-disjoint whp, and their cocycles evaluate on their classes by the identity matrix (each \(z\) uses only its own original vertices and its private fresh anchor; even if some anchors are shared with other sites, a cone term cannot equal an old private face of a disjoint site's support when \(d\ge2\)). Thus their finite even-order classes are independent modulo twice the torsion subgroup. The Poisson lower tail rules out a Cohen–Lenstra \(2\)-primary marginal at fixed supercritical density, since the CL rank tail is \(O(2^{-R^2})\); this remains distinct from the largest-torsion process conjecture.
