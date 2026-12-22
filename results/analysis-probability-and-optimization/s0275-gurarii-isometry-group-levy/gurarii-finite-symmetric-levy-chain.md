# A finite symmetric Lévy chain in the Gurariĭ isometry group

**Theorem.** The strong-operator linear isometry group of the real Gurariĭ space is a Lévy group, witnessed by an increasing chain of finite symmetric groups. In particular both parts of Jordi López-Abad's Problem 2 at the 2015 Banff workshop are affirmative: compact approximation and the Lévy property [*Homogeneous Structures: A List of Open Problems*, §5, p. 131](https://cdm.ucalgary.ca/article/download/71723/55020/218407#page=4). Specifically, there are nested finite subgroups \(G_n\) with dense union such that for every identity neighborhood \(U\) and \(A_n\subset G_n\) of uniformly positive normalized counting measure, the normalized measure of \(U A_n\cap G_n\) tends to one.

A Lévy approximation by finite groups is called the [strong Lévy property](https://arxiv.org/pdf/2510.18919#page=3) by Dai–Gao–Yañez. This is stronger than the known [extreme amenability theorem of Bartošová–López-Abad–Lupini–Mbombo](https://ems.press/content/serial-article-files/32661). It uses the finite coherent partial-map lemma from the companion compact-approximation proof, not a Lévy conclusion inferred from a dense locally finite subgroup. Known finite Lévy chains for the Urysohn isometry group, such as [Pestov's theorem](https://arxiv.org/abs/math/0509402), do not supply the needed linear Banach model. Focused searches for a Lévy proof for \(\operatorname{Iso}(\mathbb G)\) did not find one. The group here is the strong-operator group, not the operator-norm group. We do not need a universal action in this construction.

## 1. From one finite action to an arbitrarily large symmetric group

Let a finite group \(K\) act linearly and isometrically on a finite-dimensional Banach space \(V\). Given \(\eta>0\), choose finitely many dual unit-ball elements \(f_1,\ldots,f_b\) such that \(\max_i |f_i(v)|\ge (1-\eta/2)\|v\|\) for every \(v\). Use a finite net of the compact dual ball. The coordinate map
\[
 j(v)(k,i)=f_i(kv)
\]
is \(K\)-equivariant for the right regular coordinate permutation, has pointwise bound \(|j(v)(k,i)|\le\|v\|\), and has sup norm at least \((1-\eta/2)\|v\|\) (test \(k=e\)). For a sufficiently large finite exponent \(q\ge1\), its norm in **normalized** \(\ell_q\) of the same coordinate set is still at least \((1-\eta)\|v\|\): it is bounded below by \((|K|b)^{-1/q}\) times the sup norm. Its upper bound is \(\|v\|\). Repeat the entire coordinate list an arbitrary integral number of times without changing its normalized \(\ell_q\) norm or the coordinate bound, and let \(K\) act identically on each list. The resulting \(N\)-coordinate space has an isometric action of the full symmetric group, with the old \(K\) embedded faithfully through its regular coordinate permutations. Its group and norm thus have the following properties:
\[
 K\hookrightarrow \operatorname{Sym}(N),\qquad
 (1-\eta)\|v\|\le\|j(v)\|_q\le\|v\|,
 \qquad \|j(v)\|_{\ell_\infty}\le\|v\|.
 \tag{1}
\]
Here \(q\) is fixed *before* taking as many repetitions, hence as large \(N\), as necessary.

We use two finite-dimensional preliminary operations. First, the companion finite equivariant partial-map lemma: if \(K\) acts on \(E\) and \(T\) is a bijection of two linear subspaces with both norms at most \(\lambda\ge1\), an isometric \(K\)-equivariant embedding puts \(E\) in a finite-dimensional Banach space \(V\) with an action of a finite group \(M\supset K\) and an element \(b\in M\) satisfying
\[
 \|bx-Tx\|_V\le(\lambda-1+\lambda/R)\|x\|_E
 \tag{2}
\]
on the domain of \(T\), for any integer \(R\ge1\). The proof is the weighted dual field construction on the coset tree of \(K*\mathbb Z\), leaving the old group exact; for arbitrary finite \(K\), not necessarily a \(p\)-group, use a finite quotient separating the finite collar, since the kernel of \(K*\mathbb Z\to K\) is free of finite index. Second, any finite-dimensional Banach enlargement \(E\subset V_0\) embeds in an isometric \(K\)-enlargement of \(E\): take the \(\ell_1\)-sum of copies \((V_0)_k\), identifying \(x\in E\) in copy \(k\) with \(kx\) in the identity copy. Left translation permutes copies and preserves all relations. The identity copy embeds isometrically by extending any of its unit dual functionals to each copy by Hahn–Banach, with restrictions on \(E\) prescribed by the identification. Both operations leave the old space isometric before applying (1).

## 2. The limit space and the dense chain

Fix \(\eta_n=2^{-n-2}\) for \(n\ge1\), and write \(P_m=\prod_{n\ge m}(1-\eta_n)>0\), with \(P_m\to1\). Build an increasing algebraic chain of finite-dimensional spaces \(E_n\) with faithful finite action groups \(G_n\). At each elementary step perform a task described below, then use (1) with \(\eta=\eta_n\) to embed the resulting intermediate space in \(E_{n+1}=\ell_{q_{n+1}}^{N_{n+1}}\), with normalized norm and full group \(G_{n+1}=\operatorname{Sym}(N_{n+1})\). Choose repetitions so large that
\[
 N_{n+1}\ \ge\ \exp\big((n+1)(q_{n+1}+1)\big).
 \tag{3}
\]
The old group is a prescribed subgroup and its action on the old vector images is unchanged. The connecting maps are contractions with lower factors \(1-\eta_n\). On the algebraic union after identifying these injective maps, define \(\|x\|_\infty=\lim_{n\to\infty}\|x\|_{E_n}\). The limit is decreasing on each old vector, and for \(x\in E_m\)
\[
 P_m\|x\|_{E_m}\ \le\ \|x\|_\infty\ \le\ \|x\|_{E_m}.
 \tag{4}
\]
In particular it is a genuine norm. Write \(W\) for its completion. Each old group acts coherently, faithfully and isometrically on \(W\), with the group inverse providing surjectivity. In (4), the symbol \(\|\cdot\|_\infty\) denotes the **limit** norm; the separate coordinate maximum in (1) was written \(\|\cdot\|_{\ell_\infty}\).

Dovetail the following two lists from every completed stage so that every listed task executes later. Each finite-step norm is fixed at the time of listing.
   
* **Banach extensions.** For every \(s\ge0\) choose countably many norms on \(E_m\oplus\mathbb R^s\) dense among those restricting to the given norm of \(E_m\), in the uniform topology on a fixed Euclidean unit sphere. This is a subspace of a separable metric function space, and convergence to a fixed norm gives arbitrarily small relative norm error. List each such extension \(B\). At execution at stage \(n\ge m\), let \(f:E_m\to E_n\) be the coherent inclusion. Its distortion in norms is \(|\|f(a)\|-\|a\||\le(1-P_m)\|a\|\). Put an isometric copy each of \(E_n\) and \(B\) into a common finite-dimensional space with their corresponding \(E_m\) maps within \((1-P_m)\|a\|\). Explicitly on \(E_n\oplus B\) use
\[
 \|(x,y)\|'=\inf_{a\in E_m}
  \left(\|x-f(a)\|+\|y+a\|+(1-P_m)\|a\|\right).
\]
This is the quotient norm from the three-summand \(\ell_1\)-sum, and each coordinate embedding is isometric by the two inequalities on \(f\) and the triangle inequality. The distance bound follows by taking \(a\) itself. Now extend the current finite group on \(E_n\) to an isometric enlargement containing this common space by the second operation of §1. Apply (1). The resulting linear copy of \(B\) in \(W\) has norms between \(P_n\) and \(1\) relative to \(B\), and remains within \((1-P_m)\|a\|\) of the existing map on \(E_m\).
* **Partial maps.** Choose a countable dense subset of \(E_m\). List all pairs of linearly independent tuples of equal length therein, their linear correspondences \(T\), and all integers \(R\ge1\). At execution at stage \(n\ge m\) use (2) with current space and group, and then (1). If \(\lambda_m\) is the bound on \(\|T\|,\|T^{-1}\|\) in the listed norm, the current bound is at most \(\lambda_m/P_m\) by (4) and the monotone contractions. The error from (2) does not grow in the final norm.

These lists can be scheduled by handling a growing finite initial rectangle of (stage index, task index) at successive rounds. Each elementary operation uses a new actual stage, and a single round never calls for infinitely many operations. This executes all recorded tasks.

The space \(W\) is Gurariĭ. Given \(A\subset B_0\) finite-dimensional and an isometric map \(u:A\to W\), approximate \(u\) in norm on a basis by \(f_0:A\to E_m\) for a large \(m\), so that (4) makes \(f_0\) nearly isometric also in the stage norm. Apply the displayed near-pushout construction with \(A\) as the common space and a parameter dominating that distortion. It contains \(E_m\) and \(B_0\) isometrically, with the new copy of \(A\) close to \(f_0(A)\) in operator norm. Identify the finite enlargement linearly with \(E_m\oplus\mathbb R^s\) fixing \(E_m\) and approximate its norm by one of the listed norms \(B\). The first task above realizes \(B\) into \(W\); (4) and \(P_n\ge P_m\) give arbitrarily small further distortion and error on the copy of \(A\). Thus we obtain an arbitrarily near-isometric \(v:B_0\to W\) with \(v|_A\) arbitrarily close to \(u\). Adding \((u-v|_A)P\) for a fixed bounded linear projection \(P:B_0\to A\) makes agreement exact while the smallness of the added operator norm preserves arbitrarily small distortion. By [uniqueness of the separable space of almost universal disposition](https://arxiv.org/pdf/1110.0903), \(W\) is the real Gurariĭ space.

For density, let an isometry \(U\) of \(W\) and a finite test set be given. Take a basis of its span and the image basis under \(U\). Approximate both by independent tuples in a fixed dense subset of one large \(E_m\). Their correspondence and inverse have norms near \(1\) in the limit metric by uniform convergence of the two tuple-norm functions on the compact coefficient unit sphere; (4) makes them near \(1\) in \(E_m\) as well for large \(m\). The associated partial-map task with large \(R\) then approximates \(U\) on the tuple and hence on the test set, since \(P_m\to1\). The resulting group element belongs to the same nested chain used throughout.

## 3. Concentration in the strong topology

Put normalized Hamming distance \(d_{\rm Ham}\) on \(G_n=\operatorname{Sym}(N_n)\). For any \(x\in E_{n-1}\), its coordinates in \(E_n\) have absolute values at most \(\|x\|_{E_{n-1}}\), because the intermediate map is isometric and the final map satisfies (1). If \(\sigma,\tau\in G_n\), at most \(N_n d_{\rm Ham}(\sigma,\tau)\) coordinates differ under their permutations (inverses have the same distance). Therefore
\[
 \|\sigma x-\tau x\|_\infty
 \le\|\sigma x-\tau x\|_{E_n}
 \le 2\|x\|_{E_{n-1}}\,d_{\rm Ham}(\sigma,\tau)^{1/q_n}.
 \tag{5}
\]
Fix a basic strong identity neighborhood testing finitely many \(x_i\in W\) at tolerance \(\delta>0\). Approximate the \(x_i\) within \(\delta/4\) by \(y_i\in E_m\), and put \(C=\max(1,\max_i\|y_i\|_{E_m})\). Later stage norms of the \(y_i\) are at most \(C\). By (5) and the isometric action on \(W\), for \(n>m\) the normalized Hamming ball about the identity of radius
\[
 r_n=\big(\min(1/2,\delta/(8C))\big)^{q_n}
\]
is inside this neighborhood in \(G_n\). Condition (3) gives \(N_n r_n^2\to\infty\) for each fixed \(C,\delta\).

For completeness, if a subset \(A\subset\operatorname{Sym}(N)\) has uniform mass \(a>0\), its Hamming distance function \(D(\sigma)=d_{\rm Ham}(\sigma,A)\) changes by at most \(2/N\) under one transposition. Exposing the images of a uniform permutation in order gives a Doob martingale with successive conditional expectations differing by at most \(2/N\): couple completions for two choices of the next image by swapping those images, which leaves the revealed prefix fixed. Azuma's inequality then bounds either tail around the mean by \(\exp(-Nt^2/8)\). Because \(D=0\) on \(A\), the lower tail gives \(\mathbb E D\le\sqrt{8\log(1/a)/N}\). It follows that whenever the masses of \(A_n\) are bounded below and \(N_n r_n^2\to\infty\), their \(r_n\)-Hamming neighborhoods have mass tending to one. Hamming distance is bi-invariant, so the latter neighborhoods lie in \(U A_n\cap G_n\) for the fixed strong neighborhood \(U\) considered above. This is the claimed finite-group Lévy approximation.
