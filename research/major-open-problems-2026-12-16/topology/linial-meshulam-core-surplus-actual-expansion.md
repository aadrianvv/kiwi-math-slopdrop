# An actual peeling-core surplus expansion at high fixed density

**Theorem.** Fix \(d\in\{2,3\}\) and \(c\ge30\). In the independent Linial–Meshulam model \(Y_d(n,c/n)\) let \(F_C,R_C\) be the actual terminal peeling-core tops and touched rows, respectively, and write \(S_\infty=|F_C|-|R_C|\). There is an explicit absolutely convergent incidence-type series \(\mathcal K_d(c)\), below, for which
\[
 \mathbb E S_\infty=
 \frac{n^{d}}{d!}
   \left[\frac{c}{d+1}(1-t_c)^{d+1}
                    +ct_c(1-t_c)^d-(1-t_c)\right]
       +\mathcal K_d(c)n^{d-1}+O_{d,c}(n^{d-2}),              \tag{1}
\]
where \(t_c=\min\{t:t=e^{-c(1-t)^d}\}\). The theorem is about the **true** core, not a finitely many-round truncation. It gives the first expected finite-size surplus coefficient on the stated high fixed-density range. It does not treat the onset, all fixed \(c>c_d\), or fluctuations. The expansion method requires no local weak limit at growing depth; only the identification of the leading coefficient uses the known leading homology curve and the checked core-rank correction.

## 1. An exact balanced-tail identity

In a finite simplicial sample \(Y\) write \(R\) for the *entire* row set, including isolated rows, \(N=|R|\), and \(F\) for the sampled tops. For \(U\subseteq R\), write \(F(U)\) for every sampled top meeting \(U\). Call \(U\) **allowed** when:
1. every member of \(F(U)\) has at least two rows in \(U\); and
2. the incidence submatrix with columns \(F(U)\) and rows \(U\) is peelable (one can remove all its tops using degree-one rows **in \(U\)** as pivots).

These properties depend only on \(F(U)\) and its incidences in \(U\), not on other sample topology. They allow isolated rows, and are closed under unions. To see the latter, a top touching \(U\cup V\) already has two rows in one of the sets it touches. Peel all \(U\)-tops, using the \(U\) pivot order; each \(U\)-row still sees exactly its specified incident tops. The surviving tops touching \(V\) are a subset of its original peelable family (giving a restricted peeling order). They have no row in \(U\), so any pivot needed for them is in \(V\setminus U\). Peel those. Denote the maximal allowed set by \(P\).

Peel all \(F(P)\), then remove the isolated unused rows of \(P\). The remaining incidence system \(Y'\) has \(N-|P|\) rows, \(|F|-|F(P)|\) tops, and the same terminal core as the original sample, because we performed a valid initial sequence of elementary degree-one removals. It has no isolated rows initially: otherwise an isolated row \(r\) there meets only old \(F(P)\) tops in \(Y\), hence \(P\cup\{r\}\) is also allowed.

Now use any sequential degree-one peeling of \(Y'\). We claim no top removal isolates another row in addition to its pivot row. If a distinct row \(x\) does become isolated at some step \(k\), take \(x\), then recursively include the pivot row of each top of the original \(Y'\) touching the selected rows. This recursion is finite and only goes backward in the peeling order: all tops through \(x\) are at or before \(k\); for a new pivot row \(r\) all its tops other than its own pivot top were removed before that pivot. Moreover each encountered top was first reached from a selected **nonpivot** row for that top: this is \(x\) initially or an already selected other pivot row (whose own top was previously encountered). Thus every touched top meets at least two selected rows, its discovering row and its own pivot. The selected set \(U'\) is closed in \(Y'\), and is peelable by the original order restricted to its touched tops, using precisely their pivots. Then \(P\cup U'\) is allowed in \(Y\): the tops already touching \(P\) keep two rows there; the other touched tops lie in \(Y'\) and use two rows of \(U'\); peel \(P\), then \(U'\). This contradicts maximality. It follows that after removing \(P\) all subsequent peeling steps remove one row per top and no extra now-isolated rows. The exact surplus identity is therefore
\[
        S_\infty=|F|-N+|P|-|F(P)|.                            \tag{2}
\]
It does not depend on a message-branch approximation or on a choice of peeling order.

## 2. Möbius expansion over connected allowed incidence types

For \(W\subseteq R\), let \(P(W)\) be the largest allowed subset of \(W\), and \(G(W)=|P(W)|-|F(P(W))|\). Define
\[
                     \varphi(U)=\sum_{W\subseteq U}
                          (-1)^{|U|-|W|}G(W).                 \tag{3}
\]
Then \(|P|-|F(P)|=\sum_{U\subseteq R}\varphi(U)\). The coefficient \(\varphi(U)\) vanishes outside connected nonempty allowed \(U\)'s:
* To see the allowed restriction, define coefficients recursively on the poset of allowed sets (including \(\varnothing\)): \(g(U)=|U|-|F(U)|\), \(\psi(U)=g(U)-\sum_{V\subsetneq U,\,V\ {\rm allowed}}\psi(V)\). Then \(G(W)=g(P(W))=\sum_{V\subseteq W,\,V\ {\rm allowed}}\psi(V)\), since an allowed \(V\) is contained in \(W\) iff it is contained in \(P(W)\). Uniqueness of Boolean Möbius inversion gives \(\varphi(U)=0\) when not allowed.
* If the incidence of \(U,F(U)\) is disconnected, allowed tests and \(P(W)\) decompose over these components for every \(W\subseteq U\). Consequently \(G(W)\) is additive across their restrictions; the full alternating sum is zero by summing over any other nonempty component. A singleton isolated row is one allowed connected type and has coefficient 1. The empty type has coefficient zero.

For every allowed \(U\), \(|F(U)|\le |U|-1\) if nonempty and connected: use one distinct pivot for each top and at the last pivot that top still meets at least two rows originally in \(U\), none of its current incident rows having been removed earlier. (Any row removed earlier was pivot for a top and could not then meet an unremoved top.) At least one row remains unmatched. For arbitrary allowed \(V\) also \(0\le g(V)\le|V|\). Thus for \(|U|=s\),
\[
                             |\varphi(U)|\le s\,2^s.           \tag{4}
\]
All values in (3) depend only on the finite touched incidence \(U,F(U)\).

Define a finite abstract type \(\mathcal I=(U,F_U)\) on \(v\) vertex labels, with \(s=|U|\) rows and \(f=|F_U|\) distinct tops, whose row/top incidence is connected and allowed, and whose labels are exactly the union of its rows. In an allowed pattern every top uses at least two selected rows and hence has only old labels. Let \(A(\mathcal I)\) be its automorphism count preserving both families, let \(T(\mathcal I)\) be the number of potential tops on its own \(v\) labels that meet at least one of its rows (not just the sampled \(F_U\)), and put
\[
                       a(\mathcal I)=T(\mathcal I)-sv-f,\qquad
                       e(\mathcal I)=v-f .
\]
Then the total possible tops touching a labeled \(U\) is \(s(n-v)+T(\mathcal I)\): a new external vertex gives one distinct potential top for each row and cannot give a second row from \(U\) in that same top. Thus the exact expected contribution of the type to \(\sum_U\varphi(U)\) is
\[
       \frac{(n)_v}{A(\mathcal I)}\,\varphi(\mathcal I)
                (c/n)^f(1-c/n)^{sn+a(\mathcal I)}.              \tag{5}
\]
The term is zero if \(v>n\). This is an ordinary finite sample identity followed by an absolutely convergent limit below. A connected row–top witness tree starts with \(d\) vertices and adds at most one label per used top, so \(v\le d+f\) and \(e\le d\). All prescribed and forbidden faces in an actual type are distinct before applying their probability product.

## 3. Uniform control of the signed-type series

For clarity, we bound contributions of absolute value even though \(\varphi\) is signed. Give \(U\) a rooted alternating discovery tree through actual sampled top nodes, always selecting all undiscovered support rows in a new top. Let \(t\le s-1\) be its tops and \(j=f-t\) its extras. Each tree top gives one third/fourth vertex beyond its parent row and one nonempty subset of its \(d\) other rows as children. Let \(h=d+t-v\) be the number of those choices that reuse a label in tree preorder. Then \(h+j=d+f-v=d-e\). For any fixed \(m=0,1,2\), types with \(e\le d-m\) allow \(m\) repeat-or-extra marks, paying \(n^{-m}\operatorname{poly}(s)\) against the root cost \(n^d\), by choice of repeat positions and their known labels, or the choice of a marked extra on the old labels followed by its probability \(c/n\). This property of the total old choices holds in all plane reorderings of an actual tree. For a fixed \(c\) the marked density factors are constants.

For the other extras, there are at most \(sn\) candidates, as each must touch a row. At an auxiliary \(0<u<1\), summing unmarked extras \(j'\) charged \(c/n\) each costs at most \(u^{-j'}\exp(csu)\le u^{t+1-s}\exp(csu)\), since \(f\le s-1\). This puts edge weight \(cu\) on every tree top. The usual alternating rooted series with distinct unordered top siblings has recursion
\[
                 \mathcal T(x)=x\exp\!\left(cu[(1+\mathcal T(x))^d-1]\right).
\]
The factorials follow by weighting the plane orders of any actual unordered sibling list by their reciprocal factorial (children of a top are a fixed subset in a deterministic order). Label overlaps can be relaxed after valid probability products are formed. The coefficient at \(s\) is bounded by \(y^{1-s}\exp[cu((1+y)^d-1)s]\) by evaluation at \(y\exp[-cu((1+y)^d-1)]\) and height iteration. Finally the entire incident top pool has size \(\ge s(n-d)/(d+1)\), by incidence counting. Excluding its \(f\le s-1\) required presences, the absence factor is at most \(\exp[-c s/(d+1)+O_{d,c}(s/n)]\). This crude bound is valid for *all* \(s\), regardless of overlaps or row codegrees.

Multiplying these counts with (4), choose \(y=1/(d-1)\) and \(u=1/[c(1+y)^d]\). For \(n\) large at fixed \(c\ge30\), the rate in \(s\) is bounded by a fixed \(\rho<1\), since its unpadded limit is
\[
                \frac{2ec(1+y)^d}{y}\exp[-c/(d+1)]<1.           \tag{6}
\]
For \(d=3,c=30\) this is \(13.5\cdot 30\,e^{1-7.5}<.62\); for \(d=2,c=30\) it is \(240e^{-9}<.03\), both decreasing thereafter. For example these strict comparisons follow by lower-bounding \(e^{6.5}\) and \(e^9\) by their finite Taylor sums. We obtain the uniform bound
\[
 \sum_{\substack{\mathcal I:\,|U|=s\\ e(\mathcal I)\le d-m}}
    \left|\mathbb E(\text{contribution (5)})\right|
       \le C_{c,d}\, n^{d-m}\operatorname{poly}_d(s)\rho^s,
                       \qquad m=0,1,2.                        \tag{7}
\]
Factors \(u\) for any marked extras only change the fixed prefactor. The count divides tree plane representations, not actual type histories: every valid object may be given a canonical discovery tree, and its rooted unordered encodings count it at least once with the described plane-order convention. This upper-bounds even if some relaxed codes share labels or occurrences; their probability product is used only for the original valid distinct labels. No graph locality or bounded neighborhood is assumed.

In particular the sum from \(e\le d-2\) is \(O(n^{d-2})\), and the sum over sizes \(s>A_0\log n\) is \(O(n^{d-3})\) for sufficiently large fixed \(A_0\) by (7). Fixing \(s\), dividing (7) for \(m=0,1\) by \(n^{d-m}\) and taking \(n\to\infty\) also proves geometric summability over \(s\) of the limiting absolute type weights of excess \(d\), \(d-1\), with any additional size polynomial.

## 4. The explicit correction

For each type put
\[
  W(\mathcal I;c)=\frac{\varphi(\mathcal I)}{A(\mathcal I)}c^{\,f}e^{-cs},
 \qquad
  B(\mathcal I;c)=-\binom v2-c\,a(\mathcal I)-\frac{c^2s}{2}.
\]
All ingredients are finite: \(\varphi\) is (3), testing closed peelability on each subset of the type's rows, and \(T(\mathcal I)\) counts internal possible faces whether sampled or absent. The coefficient in (1) is
\[
 \boxed{\displaystyle
 \mathcal K_d(c)=\frac{d-1-c}{2(d-1)!}
       +\sum_{\mathcal I:\,e=d-1}W(\mathcal I;c)
       +\sum_{\mathcal I:\,e=d}W(\mathcal I;c)B(\mathcal I;c).
 }                                                                \tag{8}
\]
The sums are over unlabeled connected allowed incidence types and converge absolutely with geometric size tails, so this is a convergent prescribed computation of the coefficient at each specified \(c\ge30\). It is not a one-round proxy.

Indeed for \(s\le A_0\log n\), we have \(v\le s+d-1\), \(|a|=O_d((s+d)^2)\), and uniformly
\[
 \frac{(n)_v}{n^{\,v}}=1-\binom v2/n+O_d((s+d)^4/n^2),\qquad
 (1-c/n)^{sn+a}=e^{-cs}\big[1-(c a+c^2s/2)/n
                                      +O_c((s+d)^4/n^2)\big].
\]
Multiplying gives \(n^{e} W(\mathcal I;c)[1+B(\mathcal I;c)/n+O_c((s+d)^4/n^2)]\). Sum with (7); the size tail and its polynomial moments are negligible, and lower-excess patterns are \(O(n^{d-2})\). The exact ambient part of (2) has
\[
 \mathbb E |F|-N
 =\frac{c/(d+1)-1}{d!}n^d
        +\frac{d-1-c}{2(d-1)!}n^{d-1}+O_{d,c}(n^{d-2}).
\]
This proves (8) and identifies the leading term as the ambient coefficient plus the excess-\(d\) type sum. To write it as in (1), use [Linial–Peled, Thm. 1.3](https://arxiv.org/abs/1410.1281) for the normalized top nullity, and the [fixed-supercritical rational core correction](linial-meshulam-core-rational-rank-correction.md) (or its \(o_{\mathbb P}(n^d)\) consequence): \(\beta_d-S_\infty\) equals the rational core left nullity and is \(O_{\mathbb P}(n^{d-1})\). Since all normalized quantities are uniformly bounded in expectation with bounded second moments at fixed density (indeed core left nullity is bounded by the fixed row count), the leading expectation is the displayed known curve.

**Exact scope and barrier.** It is substantive that (8) expands the *actual* terminal peeling core. The signed component identity prevents the proliferation of unweighted depth-tree label repeats at depth \(\asymp\log n\); only finite connected allowed sets contribute and the large ones are suppressed absolutely on this high-density range. This proof's absolute majorant (6), and its unrestricted incident-star denominator \(d+1\), are too coarse near \(c_d\). Below the stated high-density range one needs further sign/collision cancellation or new core structure; no near-critical coefficient, critical shift, variance, or onset CLT is justified. The [Linial–Peled leading curve](https://arxiv.org/abs/1410.1281) and the existing exact one-round surplus correction are different statements. An initial targeted search found no previous actual-core order-\(n^{d-1}\) expected coefficient for the simplicial model, but priority is provisional.