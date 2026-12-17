# Finite-endpoint persistent torsion at fixed high densities

**Candidate theorem.** Couple \(Y_x=Y_d(n,x/n)\) by independent uniform top-face birth marks. Fix \(d\ge3\) and fixed endpoints \(C_d\le s\le u\), with \(C_d\) from the [fixed high-density rank theorem](linial-meshulam-fixed-high-density-all-d-rank.md). Let \(T_x=\operatorname{Tor}H_{d-1}(Y_x;\mathbb Z)\), \(f:T_s\to T_u\) be the actual inclusion-induced torsion homomorphism, \(I=\operatorname{im} f\), and \(\bar f:T_s/2T_s\to T_u/2T_u\) its reduction. Define \(t_x\) as the smallest root of \(t_x=e^{-x(1-t_x)^d}\), and
\[
  w(s)=s(1-t_s)^{d-1},\qquad
  H(z)=\tfrac12\left(\operatorname{atanh}g-g-\tfrac13g^3\right)
                    +\frac{z^6}{6(1-z)^3},\quad g=\frac{z}{1-z}.
\]
Then
\[
 \begin{split}
 \frac{\operatorname{rank}_{\mathbb F_2}\bar f}{n^{d-2}}
       &\longrightarrow \frac{H(w(s)t_u)}{(d-2)!},\\
 \frac{\dim_{\mathbb F_2}(I/2I)}{n^{d-2}}
       &\longrightarrow \frac{H(w(s)t_u)}{(d-2)!},
 \qquad
 \frac{\log|I|}{n^{d-2}}
       \longrightarrow \frac{(\log 2)\,H(w(s)t_u)}{(d-2)!}.
 \end{split}                                                     \tag{1}
\]
Convergence holds in \(L^1\) and jointly for any finite list of fixed endpoint pairs. This is the image of the **torsion maps**, not the torsion subgroup of the image of the full homology map. The two ranks in (1) need not be equal for a finite sample. No simultaneous moving-endpoint or path assertion, elementary-two assumption, or restriction on the odd part is used.

## 1. Shared bounded proxies and the first moment losses

We use the checked high-density scalar proof at the finitely many endpoints only. Recall its main objects: a bounded leading mod-two detecting piece is closed, with one naked core \(\Sigma\) and attached pair trees. For a core of \(r\) private rows, there are \(r\) mandatory top faces and \((d-1)r\) distinct public rows. It uses \(r+d-2\) labels, and its automorphism count is \((d-2)!\) times the dihedral stabilizer of the base ordered-list data. The sum of \(z^r\) over types divided by their automorphism counts is \(H(z)/(d-2)!\).

Use one finite maximum core size \(M\), private wave size \(K\ge M\), and public wave size \(L\) at all endpoints. For an endpoint \(x\), let \(A_x\) be the proxy set of **labeled** naked cores with \(r\le M\) that have appeared by \(x\) and that, after erasing their own fixed mandatory top faces, have all private roots size-\(K\) portable and all public roots not size-\(L\) portable. The same fixed erasure for a given core is used at every endpoint. Root portability is decreasing as top faces are added: after deletions a portable tree keeps the wave component of the root. Consequently membership in \(A_s\cap A_u\) tests mandatory presences by \(s\), private portability at \(u\), and public nonportability at \(s\).

Conditional only on a fixed core's mandatory presences by \(s\), bounded incidence neighborhoods in its seed-erased sample at \(u\), retaining birth marks, give independent marked Poisson \(d\)-trees at the distinct private and public roots. A size cutoff is decided by finite depth, with a large fixed cap removed after the Poisson limit. No independence of the two flags at a *single* root is claimed or needed. For a type with \(r\) private roots the shared conditional probability tends to \(t_K(u)^r(1-t_L(s))^{(d-1)r}\), with \(t_K(x)\uparrow t_x\). Thus at the fixed cutoffs
\[
    \frac{|A_s\cap A_u|}{n^{d-2}}\longrightarrow
       \sum_{\Sigma:r\le M}
              \frac{s^r t_K(u)^r(1-t_L(s))^{(d-1)r}}
                   {|\operatorname{Aut}\Sigma|}
                   \quad\text{in }L^2.                         \tag{2}
\]
Indeed expectations use the \(r+d-2\) labels and the \(r\) specified presences by \(s\). In the second moment disjoint labeled pairs have factored bounded marked limits, since mandatory clocks of the other core do not affect a capped exploration avoiding its old labels. Distinct overlapping cores either share only labels, losing at least a factor \(1/n\), or share \(j>0\) required tops on at least \(j+d-1\) common labels by strict proper subfamily balance. The diagonal is negligible since \(d\ge3\). All incompatible or combined presences may be charged at the largest endpoint for this upper bound. These first- and second-moment arguments apply to each pair in any fixed finite list.

We record the exact scalar-proof errors needed at each endpoint \(x\). Write \(V_x=T_x/2T_x\). The expected error in the upper bound \(\dim V_x\le |A_x|+E_x\), normalized by \(n^{d-2}\), is arbitrarily small by choosing \(M\) large and then the finite local cutoffs. The three-mark nonleading error has order \(n^{d-3}\); the two-mark size tail is bounded by the summable exponential series above \(M\). Every remaining minimum detector has a bounded leading piece; its private flags hold, and a public wave kills its torsion evaluation on the single-core good local event. Each seed contributes at most one dimension by the union-of-closed-pieces relative cokernel argument, which holds even on higher order torsion. Local blocker errors cost arbitrarily little by their single-core Palm probabilities times the \(O(n^{d-2})\) first moment of prescribed cores. These are bounds on expected errors, not an independence assertion for the large accepted collection.

At each endpoint, apart from an arbitrarily small expected normalized number of failures in \(A_x\), private bounded waves restore a closed leading piece with character \(q_{\Sigma,x}\). The cone rational-fill validation supplies an actual integral torsion class with cycle representative
\[
                 X_{\Sigma,x}=e_\Sigma-\alpha*\partial e_\Sigma ,
\]
where \(e_\Sigma\) is one of that core's private rows and \(\alpha\) belongs to one fixed finite set of reserved anchor labels. Its even order need not be two. Here \(q_{\Sigma,x}(X_{\Sigma,x})=1\) modulo 2. All error estimates use fixed-label Palm tests separately at the finitely many endpoints; they do not condition on a site passing at another endpoint. Choose the number of anchor trials, then \(L\) for the corresponding rational shadow error; endpoint events can be union bounded.

For working at more than one time, prune the conflicting cores among **all** the bounded actual leading pieces that can be used at any selected endpoint. Their size is at most \(MK\), and all their required tops are present at the largest endpoint (they need not still be closed at that endpoint). The fixed-law strict-subfamily argument for bounded leading pieces says that pairs of distinct cores with at least \(d-1\) shared vertex labels, or any shared required top, have expected count \(O(n^{d-3})\). The same is true of one piece using any reserved anchor label. Those counts only charge required presences, so they apply without change to this common upper-endpoint bound. Discard both cores in every such pair and every affected anchor core. In particular it is unnecessary to insist that two cores never share their \(d-2\) apex labels. Write \(G_x\subseteq A_x\) for the validated and unpruned sites. Then \(\mathbb E(|A_x\setminus G_x|+E_x)/n^{d-2}\) can be made arbitrarily small in the cutoff order. No growing-radius coupling or uniform-in-density support theorem is being imported.

## 2. The actual cross-time map

The surviving source classes in \(G_s\) span a space \(L_s\subseteq V_s\) of dimension \(|G_s|\), by their identity pairing at \(s\). Target characters in \(G_u\) give a surjective evaluation map \(\pi_u:V_u\to\mathbb F_2^{G_u}\) by the same pairing at \(u\). For any \(\Sigma\in G_s,\Sigma'\in G_u\), the actual pushed-forward integral class uses the **same chain** \(X_{\Sigma,s}\) at \(u\), and
\[
        q_{\Sigma',u}\bigl(f[X_{\Sigma,s}]\bigr)
                               ={\bf1}_{\Sigma=\Sigma'}.         \tag{3}
\]
Indeed the source row \(e_\Sigma\) is a private row of every piece with that same core, and cannot lie in another chosen piece by the common overlap pruning. Every remaining row of the source cycle uses a reserved anchor, absent from all chosen target supports. Formula (3) does not identify class equality between the two times and uses no elementary-two hypothesis.

Thus \(\pi_u\bar f|_{L_s}\) has rank exactly \(|G_s\cap G_u|\). The full reduced rank lies between that number and
\[
 |G_s\cap G_u|+
       (\dim V_s-|G_s|)+(\dim V_u-|G_u|).
\]
This follows by extending a basis of \(L_s\) and using the target kernel dimension \(\dim\ker\pi_u\). Both additional dimensions are bounded by the scalar upper errors plus \(|A_x\setminus G_x|\) just controlled. Also
\(|A_s\cap A_u|-|G_s\cap G_u|\le |A_s\setminus G_s|+|A_u\setminus G_u|\).
Consequently (2) gives the limit for \(\bar f\), after sending finite type and wave cutoffs through the expected losses. More explicitly choose \(M\) for the detector tail and limiting seed series, \(K\ge M\) for private approximation, then the anchor trials and \(L\) for the public and validation approximations, and finally \(n\to\infty\) for these fixed choices. The series converges: \(w(s)t_u\le w(s)t_s<1/2\). The first-moment bounds on the rank discrepancies and the \(L^2\) proxy convergence give \(L^1\), and finite endpoint or pair unions give the joint claim.

## 3. Image modulo its own doubles, and image size

Exactly
\[
  \operatorname{im}\bar f=I/(I\cap2T_u),\qquad
  0\le \dim(I/2I)-\operatorname{rank}\bar f
          =\dim((I\cap2T_u)/2I)
          \le r_2(2T_u).
\]
The last quotient is elementary two, and is a quotient of \((I\cap2T_u)/2(I\cap2T_u)\), whose dimension is at most \(r_2(2T_u)\) by inclusion on order-two elements. The expectation of \(r_2(2T_u)\) is \(O(n^{d-3})\) by the target high-density primitive-layer bound (its stronger versions also suffice). This proves the second claim of (1). For a subgroup \(A\subseteq T_u\), the number of its \(p\)-primary cyclic factors divisible by \(p^k\) is \(\dim_{\mathbb F_p}(p^{k-1}A_{(p)})[p]\), at most that of \(T_u\) by inclusion. Summing all weighted layers except \(p=2,k=1\) bounds \(\log|I|-\dim(I/2I)\log 2\) by the target's log defect, again \(O(n^{d-3})\) in expectation. This proves the last claim.

The corresponding dimension-two finite-pair theorem uses order-one Poisson counts under its stronger primitive regime. The present law is an \(n^{d-2}\) deterministic finite-endpoint limit in higher dimensions and only at the fixed high densities of the scalar input. [Mészáros's persistent homology theorem](https://arxiv.org/abs/2511.18338) concerns normalized reduced **real** persistence in a modified filtration; it does not treat these integral torsion images. No path limit or fluctuation statement is implicit in (1).