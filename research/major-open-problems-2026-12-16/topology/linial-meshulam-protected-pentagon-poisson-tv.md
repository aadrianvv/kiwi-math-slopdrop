# Uniform Poisson total variation for the protected pentagon count

Fix \(d\ge2\) and sample each potential \(d\)-simplex independently with probability \(p\) in \(Y_d(n,p)\). A site consists of a \((d-2)\)-vertex cone \(A\) and a disjoint cyclically ordered set of five base vertices, up to rotation and reversal. Its private rows are \(A\cup\{u_i,u_{i+1}\}\); its five required top faces are \(A\cup\{u_i,u_{i+1},u_{i+2}\}\). The site is protected when the five required faces are present and all other top faces touching private rows are absent. Let \(P_n\) count these sites. This is the same site as in the [terminal torsion theorem](linial-meshulam-last-torsion-all-d.md), with the empty cone allowed here in \(d=2\).

**Theorem.** Uniformly in all \(p\in[0,1]\), for fixed \(d\),
\[
 d_{\mathrm{TV}}\!\left(\mathcal L(P_n),\operatorname{Pois}(\lambda_n)\right)
      =O_d(n^{-1}),\qquad
 \lambda_n=\mathbb E P_n
   =\frac{(n)_{d+3}}{10(d-2)!}\,p^5(1-p)^{5(n-d)-10}.
 \tag{1}
\]
In particular, whenever \(\lambda_n\to\infty\), the protected count centered at the exact mean and scaled by \(\sqrt{\lambda_n}\) is asymptotically standard normal. This theorem concerns the protected count alone, not the actual torsion in that entire range.

## 1. Dependence and conditional overlap counts

Write \(I_i\) for the event of protection at one site and \(q=\mathbb E I_i\). A site's status depends only on the union of the five private-row stars. If two sites share at most \(d-2\) old vertex labels, their determining top-face sets are disjoint: a common top face would contain one private \(d\)-row of each site, whose intersection would have size at least \(d-1\). Thus the dependence neighborhood \(B_i\) of sites sharing at least \(d-1\) old labels (including \(i\)) has \(O_d(n^4)\) members, and the full indicator family outside \(B_i\) is independent of \(I_i\). The forbidden count \(5(n-d)-10\) follows by counting the five private stars, subtracting the five consecutive pair cofaces and removing the five required faces. Hence \(q=p^5(1-p)^{5(n-d)-10}=O_d(n^{-5})\), uniformly in \(p\), by maximizing this expression or bounding \((1-p)^E\le e^{-Ep}\).

For distinct \(j\in B_i\), write \(k\) for the number of shared old labels, \(t\) for the number of shared required top faces, and \(r\) for the number of shared private rows. Incompatible pairs have joint probability zero. For compatible pairs the conditional probability of \(I_j\), given \(I_i\), is at most
\[
        p^{5-t}(1-p)^{(5-r)n-O_d(1)} .                          \tag{2}
\]
Indeed each new private row contributes \(n-d\) possible incident top faces. Any pair of distinct rows has at most one common top coface, so union coincidences among these finitely many rows and overlaps with the old private-row stars cost \(O_d(1)\). Discarding required faces also costs \(O_d(1)\). If \(r=5\) then the sites are identical: intersect the private rows to recover \(A\) (the base pentagon edges have empty common intersection), then recover the base cycle from those rows. If \(t=5\) the sites are also identical, as their private rows are exactly the shared facets of required faces. Both are excluded. Thus \(r\le4\), \(t\le4\), and (2) is \(O_d(n^{-(5-t)})\) uniformly in \(p\).

If \(t=0\) the neighborhood has \(k\ge d-1\). If \(1\le t\le4\), the \(t\) common top faces contain all \(d-2\) cone labels of \(j\) and at least \(t+1\) of its base labels: one consecutive triple has three, two distinct triples have at least four, and any three contain all five (each label is omitted by only two consecutive triples). Thus \(k\ge d-1+t\) in all cases. With \(i\) fixed, the number of possible \(j\) in any one overlap type with \(k\) shared labels is \(O_d(n^{d+3-k})\). Multiplying by (2) and summing the finitely many overlap types, we obtain
\[
       \sum_{j\in B_i,\ j\ne i}\Pr(I_j=1\mid I_i=1)
               =O_d(n^{-1}).                                   \tag{3}
\]

Apply [Arratia–Goldstein–Gordon, Theorem 1](https://doi.org/10.1214/aop/1176991491). Its outside-neighborhood term is zero. Its first term \(b_1\) is \(O_d(\lambda_n n^4q)=O_d(\lambda_n/n)\); its second \(b_2\) is \(O_d(\lambda_n/n)\) by (3). The total variation bound has the factor \(O(\min(1,\lambda_n^{-1}))\), proving (1), with the zero-mean case immediate. The normal limit follows from the Poisson central limit theorem, since centering and rescaling cannot increase total variation. Also the expected number of *ordered* jointly protected pairs with at least \(d-1\) shared labels is \(O_d(\lambda_n/n)\), independently of any torsion statement.

## 2. Why the exact centering matters

Put \(b=np\), \(\widetilde\lambda_n=n^{d-2}b^5e^{-5b}/[10(d-2)!]\). When \(\lambda_n\to\infty\) one necessarily has \(b=O_d(\log n)\), by the upper bound \(\lambda_n\le C_dn^{d-2} b^5 e^{-(5-O_d(1/n))b}\). For \(0<b=O_d(\log n)\), expanding the falling factorial and vacancy factor gives
\[
 \log\frac{\lambda_n}{\widetilde\lambda_n}
  =\frac{-\tfrac12(d+3)(d+2)+5(d+2)b-\tfrac52 b^2}{n}
       + O_d((1+b^3)n^{-2}).                                   \tag{4}
\]
Poisson Hellinger affinity is \(\exp[-(\sqrt{\lambda_n}-\sqrt{\widetilde\lambda_n})^2/2]\), so replacing the mean is valid in TV if \(\sqrt{\widetilde\lambda_n}(1+b^2)/n\to0\). This holds in the growing-degree regime \(b\to\infty\) for \(d=3,4\), since the ratio is \(O_d(n^{(d-4)/2} b^{9/2}e^{-5b/2})\). It is not automatic in higher dimensions. For any fixed \(d\ge5\), choosing \(b=\varepsilon\log n\) with \(0<5\varepsilon<d-4\) gives \(\lambda_n\to\infty\) but \(|\lambda_n-\widetilde\lambda_n|/\sqrt{\lambda_n}\to\infty\) by (4). The two Poisson laws then have total variation tending to one by Chebyshev on either side of the midpoint of their means. Also at \(d=4,b=1\), (4) gives an order-one nonzero shift when scaled by \(\sqrt{\lambda_n}\). Thus the terminal asymptotic mean may be used for bounded means but should not be used indiscriminately for growing-mean TV or CLT centering.

The dependence theorem and these mean calculations do not bound geometric validation failures or the number of nonpentagonal torsion carriers. Those must be controlled separately even if \(b\to\infty\).