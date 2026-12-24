# Maz'ya Problem 4: exactly when a weighted homogeneous Sobolev completion embeds in distributions

Let \(\Omega\ne\varnothing\) be open in \(\mathbb R^n\), \(l\ge1\) an integer, \(1\le p\le\infty\), and \(\mu\) a nonnegative Radon measure on \(\Omega\). Complete \(C_c^\infty(\Omega)\) in
\[
  N_\mu(u)=\|\nabla^l u\|_{L^p(\Omega)}+\|u\|_{L^p(\Omega,\mu)}.
\]
For \(p=\infty\), use the essential supremum for both summands (zero for the zero measure). The question is whether the natural inclusion of test functions has a continuous injective extension to \(\mathcal D'(\Omega)\).

**Theorem.** It has such an extension if and only if both of the following hold.

1. **Local measure condition.** If \(1<p<\infty\), \(\mu\) charges no set of zero *inhomogeneous* Bessel capacity \(C_{l,p}\). If \(p=1\) and \(l<n\), it charges no \(\mathcal H^{n-l}\)-null set. If \(p=1,\ l\ge n\), or \(p=\infty\), there is no local restriction.
2. **Polynomial condition.** No nonzero polynomial in the following explicitly defined space \(\mathcal N(\Omega)\) vanishes \(\mu\)-almost everywhere. Set
\[
 k=\begin{cases}
       \lfloor l-n/p\rfloor,&1<p<\infty,\\
       l-n-1,&p=1,\\
       l-1,&p=\infty.
     \end{cases}
\]
Take \(\mathcal P_k=\{0\}\) if \(k<0\), otherwise all polynomials of degree at most \(k\). For \(\Omega=\mathbb R^n\), put \(\mathcal N(\Omega)=\mathcal P_k\). For proper \(\Omega\), put \(\mathcal N(\Omega)=\{0\}\), except in the following case: \(1<p<\infty\), \(r=n/p\) is an integer, \(k=l-r\ge0\), and \(F=\mathbb R^n\setminus\Omega\) has \(C_{r,p}(F)=0\). In that case put
\[
 \mathcal N(\Omega)=\{P\in\mathcal P_k:\ D^\alpha P|_F=0 \text{ for all }|\alpha|<k\}.
\]
The jet condition is empty at \(k=0\). All restrictions to \(F\) here are ordinary pointwise restrictions of polynomials.

This answers [Maz'ya, IEOT 90 (2018), article 25, Problem 4, §3.4, p. 7](https://link.springer.com/content/pdf/10.1007/s00020-018-2460-8.pdf#page=7), at every indicated derivative order and exponent. Local finiteness of a nonnegative measure is necessary for its displayed norm to be finite on all tests. We use "embeds" in the sense of a continuous injective extension, as in the proof of Maz'ya's unweighted criterion. The two issues are different: a polar atom can create a nontrivial element representing the zero distribution, even when all test pairings are bounded; a missed polynomial makes a test pairing itself unbounded in the norm.

**Prior scope.** [Maz'ya, *Sobolev Spaces*, 2nd ed. (2011)](https://doi.org/10.1007/978-3-642-15564-2), §15.2 solves the **unweighted** embedding problem; §16.4, Theorems 1–3, establish the classical diffuseness criterion for trace closability and relevant closability in the weighted norm. Chapter 16 also gives distinct **global** \(W^{m,q}\) inequalities with quantitative cube conditions. We credit those results: the new step here is the complete local weighted criterion, in particular the exact polynomial rescue or obstruction when the unweighted embedding fails. In the critical puncture case the cutoff must preserve the factor \(P\); replacing it by an unrestricted Sobolev approximation is not justified for an arbitrary weight. Targeted searches for the exact Problem 4 and the combined criterion found no matching later result; this is not a novelty certification.

For example, in \(\mathbb R^2\setminus\{0\}\) with \(l=p=2\), all Radon \(\mu\)'s pass the first condition, but the second says that the linear span of their support is the whole plane. One interior atom does not suffice; two atoms on distinct lines through the origin do. More generally, in the exceptional case with \(k\ge1\), if \(F\) has affine span \(x_0+L\), then \(\mathcal N(\Omega)\) consists precisely of degree-\(k\) homogeneous polynomials in the projection of \(x-x_0\) onto \(L^\perp\). Indeed the pointwise jet vanishing at each \(x_0+y\in F\) makes the same top homogeneous polynomial invariant under translation by \(y\); polynomiality upgrades invariance under its integer multiples to invariance along its real span.

## 1. Capacity tools and the possible vertical component

The inhomogeneous \(C_{j,p}\), \(1<p<\infty\), is the standard Bessel capacity corresponding to \(W^{j,p}(\mathbb R^n)\); equivalently use the infimum of \(\|g\|_p^p\) over positive Bessel potentials \(G_j*g\) majorizing 1 on the set. The following classical inputs are all for *inhomogeneous* spaces.

* If a compact \(E\) is \(C_{j,p}\)-polar, then in any neighborhood of \(E\) there is a bounded smooth compactly supported cutoff equal to 1 near \(E\), in \([0,1]\), with arbitrarily small \(W^{j,p}\)-norm. See [Véron, Prop. 3.14, p. 31](https://arxiv.org/pdf/0810.0647#page=31), or Maz'ya §16.4. Analogously at \(p=1,\ j<n\) for \(\mathcal H^{n-j}\)-null compact sets, by Maz'ya §17.2 Lemma 3 (Harvey–Polking cutoffs), localized by a smooth multiplier.
* A sequence of smooth functions converging to a smooth function in \(W^{j,p}_{\rm loc}\) has a subsequence converging pointwise outside a \(C_{j,p}\)-polar set. This follows from the Bessel potential representation and the bound \(C_{j,p}(\{|v|\ge t\})\le C t^{-p}\|v\|_{W^{j,p}}^p\) for smooth compactly supported \(v\), applied on increasingly large balls. See also [Véron, p. 32](https://arxiv.org/pdf/0810.0647#page=32), following Def. 3.15. For \(p=1,\ j<n\), the corresponding exceptional sets are \(\mathcal H^{n-j}\)-null: for smooth compactly supported \(v\), Frostman's lemma and Maz'ya's measure trace theorem (2011, §1.4.3, (1.4.21) at \(q=1\)) give
\[
 \mathcal H_\infty^{n-j}(\{|v|\ge t\})\le C\,t^{-1}\|\nabla^j v\|_1.
\]
Indeed a Frostman measure on this compact level set with \(\nu(B(x,s))\le s^{n-j}\) has \(\int |v|\,d\nu\le C\|\nabla^j v\|_1\). A fast subsequence and countable subadditivity of content give a set of zero content, hence zero Hausdorff measure. For \(p=1,\ j\ge n\) the same local convergence is locally uniform, using \(\|v\|_\infty\le\|\partial_1\cdots\partial_n v\|_1\) on compactly supported tests. For \(p=\infty\) the local convergence is locally uniform already at derivative order zero. Usual higher-order local Sobolev embeddings also give locally uniform convergence of every jet of order \(i\) with \(j-i>n/p\) for \(1<p<\infty\).

If condition 1 fails, regularity gives a compact polar (or Hausdorff-null) \(E\subset\Omega\) with \(0<\mu(E)<\infty\). Take the bounded cutoffs above supported in neighborhoods of \(E\) shrinking inside one fixed compact subset of \(\Omega\), with \(W^{l,p}\)-norm tending to zero. Their weighted values converge to \(1_E\) in \(L^p(\mu)\), by dominated convergence. Thus they form a Cauchy sequence for \(N_\mu\) with nonzero limit of norms but zero distributional limit. No injective natural continuous extension exists. A countable exhaustion suffices in all local applications of the second input.

## 2. All possible polynomial limits of tests with small derivative norm

Extend tests smoothly by zero to \(\mathbb R^n\). Suppose \(u_j\to P\) in \(W^{l,p}_{\rm loc}(\mathbb R^n)\) and \(\|\nabla^l u_j\|_p\to0\). Then \(\nabla^lP=0\) and \(P\) is a polynomial of degree \(<l\). For \(1<p<\infty\), homogeneous Sobolev inequalities impose \(D^iP=0\) at the smallest \(i\ge0\) with \(l-i<n/p\): when \(i<l\) use \(\|\nabla^i u_j\|_{L^q}\le C\|\nabla^l u_j\|_p\) with \(1/q=1/p-(l-i)/n>0\), and at \(i=l\) use the given norm. Thus \(\deg P\le k\). For \(p=1\) with \(l<n\) use the homogeneous \(L^1\) Sobolev inequality at order \(l\). If \(p=1,\ l\ge n\), apply the mixed derivative supremum bound from §1 to each \(D^\alpha u_j\) with \(|\alpha|=l-n\). This gives the degree bound \(l-n-1\). At \(p=\infty\) the original degree bound is already the one stated.

If \(F\ne\varnothing\), every jet of \(u_j\) is zero on \(F\). In the noncritical cases all derivatives of \(P\) up to order \(k\) are locally uniform limits by the Sobolev inequalities from §1, and hence vanish at any one point of \(F\), forcing \(P=0\). In the only remaining case \(1<p<\infty,\ r=n/p\in\mathbb N,\ k=l-r\ge0\), the derivatives of orders \(<k\) converge locally uniformly, and those of order \(k\) converge (on a subsequence) outside a \(C_{r,p}\)-polar set, by their local \(W^{r,p}\) convergence. The order-\(k\) derivatives of \(P\) are constants. If \(F\) has positive \(C_{r,p}\)-capacity that forces all these constants to vanish; lower jets at any point of \(F\) then force \(P=0\). Otherwise the only condition obtained is exactly the pointwise lower-jet condition in the statement. This proves every such polynomial limit belongs to \(\mathcal N(\Omega)\).

## 3. Realizing every allowed polynomial while preserving its zero set

For every \(P\in\mathcal N(\Omega)\) there are \(u_j\in C_c^\infty(\Omega)\) of the form \(P\) times smooth factors on \(\Omega\), tending to \(P\) locally in \(W^{l,p}(\mathbb R^n)\) after zero extension, with \(\|\nabla^l u_j\|_p\to0\).

First cut off at infinity. If \(k<l-n/p\) (\(n/\infty=0\)), take the usual cutoff \(\chi_R=1\) on \(B_R\), supported in \(B_{2R}\). The derivative norm is \(O(R^{k+n/p-l})\), tending to zero. This includes \(p=1,\infty\) whenever \(\mathcal N(\Omega)\) can be nonzero. In the equality case \(1<p<\infty,\ k=l-n/p\), take a smooth logarithmic cutoff \(\chi_R=1\) on \(B_R\), vanishing outside \(B_{R^2}\), with \(|D^i\chi_R(x)|\le C_i(\log R)^{-1}|x|^{-i}\) on the transition annulus for \(i\ge1\); use a fixed smooth function of \(\log(|x|/R)/\log R\). Then
\[
  \|\nabla^l(\chi_R P)\|_p^p\le
  C(\log R)^{-p}\int_R^{R^2}t^{-1}\,dt\longrightarrow0.
\]
For the full space these cutoffs suffice.

In the proper exceptional case, fix \(R\) and write \(v=\chi_RP\), with support strictly inside a bounded ball \(B_T\). We show \(v\) can be approximated in \(W^{l,p}(\mathbb R^n)\) by tests in \(\Omega\) still divisible by \(P\). Let \(\rho\) be a smooth regularized distance on \(\Omega\), comparable to \(\operatorname{dist}(x,F)\), at most a quarter of that distance, with \(|D^i\rho|\le C_i\rho^{1-i}\). Such a \(\rho\) is obtained by a smooth Whitney partition, summing the cube sizes with its partition weights and multiplying by a sufficiently small constant; overlapping cube sizes are comparable and derivatives of partition weights have the matching inverse-size bounds. Choose a smooth compactly supported kernel \(\kappa\) in the unit ball with integral 1 and all moments of orders \(1,\ldots,r-1\) zero, possible by correcting a smooth bump by a finite linear combination of its derivatives. Define
\[
 S\phi(x)=\int\kappa(z)\phi(x-\rho(x)z)\,dz,\qquad x\in\Omega.
\]
It preserves every polynomial of degree \(<r\). In integral-kernel form, the \(x\)-derivatives of order \(j\) are supported on \(B(x,\rho(x))\) and bounded in absolute value by \(C_j\rho(x)^{-n-j}\). For \(j\ge r\), subtract inside this derivative integral a fixed polynomial of degree \(<r\) chosen by the order-\(r\) \(L^1\) Poincaré inequality on \(B(x,\rho(x))\). Its differentiated integral is zero by polynomial preservation. This yields
\[
 \rho(x)^{j-r}|D^j S\phi(x)|
    \le C_j\,M(|D^r\phi|)(x)\quad(j\ge r)
\]
where \(M\) is the Hardy–Littlewood maximal function. For \(1\le j<r\) the same argument subtracts a polynomial of degree \(<j\) and gives \(|D^jS\phi|\le C_j M(|D^j\phi|)\); \(j=0\) follows directly.

If \(i\le k\), then \(|D^iP(x)|\le C\,\operatorname{dist}(x,F)^{k-i}\), by Taylor expansion at a nearest point of \(F\) with all lower jets zero. On the fixed support of \(v\), \(|D^i v|\le C_T\rho^{k-i}\) for \(i\le k\), by Leibniz and boundedness of \(\rho\) there. For \(i>k\), use a fixed bound. Consequently every term \(D^i v\,D^j S\phi\), \(i+j\le l\), is controlled in \(L^p(\Omega)\) by \(C_T\|\phi\|_{W^{r,p}(\mathbb R^n)}\). For \(j\ge r\) this uses \(i\le k\) and \(k-i\ge j-r\); for \(j<r\) use the unweighted bound. The Hardy–Littlewood maximal operator is \(L^p\)-bounded as \(p>1\).

Take \(\phi\) smooth equal to 1 near the compact polar set \(F\cap\overline{B_{T+1}}\), with arbitrarily small \(W^{r,p}\)-norm. Then \(S\phi\) is exactly 1 in a neighborhood within \(\Omega\) of \(F\cap\overline{B_T}\), since the smoothing radius is at most a quarter of the distance to \(F\). Thus \(v(1-S\phi)\) is a smooth test in \(\Omega\). The preceding product estimate bounds its difference from \(v\) in \(W^{l,p}(\mathbb R^n)\) by \(C_T\|\phi\|_{W^{r,p}}\): the test has a globally smooth zero extension and (v) is already smooth globally and the estimate need only be integrated over \(\Omega\), as polar \(F\) is Lebesgue-null. Let \(\phi\) be small enough for each \(R\), then send \(R\to\infty\), proving the required realization.

If a nonzero \(P\in\mathcal N(\Omega)\) vanishes \(\mu\)-almost everywhere, all these tests vanish \(\mu\)-almost everywhere, so their \(N_\mu\) norms tend to zero. Their distributional limit on \(\Omega\) is the nonzero polynomial \(P|_\Omega\). This proves necessity of condition 2 without requiring any norm bound on \(\mu\) at infinity.

## 4. Sufficiency and injectivity

Under the two conditions, every fixed ambient ball \(B\) admits a constant \(C_B\) with
\[
 \|u\|_{W^{l,p}(B)}\le C_B N_\mu(u)\quad(u\in C_c^\infty(\Omega)\text{ zero-extended}).
\]
Otherwise normalize a sequence to have left side 1 and \(N_\mu(u_j)\to0\). Let \(\Pi_B\) be the bounded polynomial moment projection on \(B\) onto degree \(<l\), formed from pairing \(u_j\) with a basis of polynomials and inverting their Gram matrix. Higher-order Poincaré gives \(u_j-\Pi_Bu_j\to0\) in \(W^{l,p}(B)\), so after a subsequence the polynomials converge to a nonzero \(P\). On any larger ball \(B'\), apply Poincaré first using \(\Pi_{B'}\), then compare polynomial projections on the smaller \(B\); finite-dimensional norm equivalence controls that comparison on \(B'\). This gives \(u_j\to P\) in \(W^{l,p}_{\rm loc}(\mathbb R^n)\). By §2, \(P\in\mathcal N(\Omega)\). Condition 1 and §1 yield a subsequence tending to \(P\) \(\mu\)-almost everywhere in \(\Omega\), whereas the weighted norms tend to zero. Thus \(P=0\) \(\mu\)-almost everywhere, contradicting condition 2. This proves the bound and extends the natural inclusion continuously into local Sobolev functions, hence into distributions.

Finally, a Cauchy sequence in \(N_\mu\) with zero distributional image converges locally in \(W^{l,p}\) to zero on \(\Omega\). Its global \(L^p\) derivative limit is therefore zero on \(\Omega\). By §1 and condition 1, a subsequence tends also to zero \(\mu\)-almost everywhere, so its \(L^p(\mu)\)-limit is zero (at \(p=\infty\), paired local uniform convergence and weighted essential-supremum convergence give the same conclusion). Both norm coordinates vanish, proving injectivity.
