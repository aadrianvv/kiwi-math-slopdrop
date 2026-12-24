# The random-point oracle needs exponentially many square-root-scale samples for volume

## Statement and relation to prior work

There are absolute constants \(c_0,c_1,c_2>0\) such that, for every sufficiently large \(n\), if an estimator receives at most \(\lfloor e^{c_0\sqrt n}\rfloor\) independent uniform points (exact coordinates) from an unknown centrally symmetric convex body \(K\subset\mathbb R^n\), with no membership, separation or density oracle, then some such \(K\) has
\[
 \mathbb P_{K}\{\operatorname{vol}(K)e^{-c_1\sqrt n}
       \le \widehat V\le \operatorname{vol}(K)e^{c_1\sqrt n}\}
 \le \tfrac12+e^{-c_2\sqrt n}.
\tag{1}
\]
Internal estimator randomization is allowed. All witnesses can be restricted to the known class \((n^{-1/4}/2)B_2^n\subset K\subset B_2^n\) centered at zero. In particular estimation within a factor of two at fixed success probability \(>1/2\) requires \(\exp(\Omega(\sqrt n))\) samples. For any fixed approximation factor, the same construction even gives worst-case success \(O(1/\sqrt n)\) at this sample budget.

This sharpens the lower-bound side of [Vempala's AIM Algorithmic Convex Geometry Problem 1, p. 1](https://aimath.org/WWN/convexgeometry/convexgeometry.pdf#page=1), also Lovász's random-point-oracle question recorded by [Eldan, arXiv:0903.2634v2, Theorems 1–2](https://arxiv.org/pdf/0903.2634#page=2). Eldan already proves a qualitative negative and a lower bound \(\exp(n^\epsilon)\) for an unspecified absolute \(\epsilon>0\), with a small-success guarantee. His §3 calibrates profiles on a stated shell \([1-n^{-0.99},1]\) by an envelope of cones. We use the same Poisson deletion and radial-profile strategy, but an explicit concave meridian realizes exact matched profiles on the wider shell of width \(\gamma/\sqrt n\), at the same exponent as the angular decorrelation. This is a stronger sample/accuracy exponent at fixed success, not a claim to supersede every small-success bound or determine the optimal general sample complexity. [Goyal–Rademacher, COLT 2009](https://www.cs.mcgill.ca/~colt2009/papers/030.pdf#page=5) already obtain a square-root exponential bound for the harder problem of learning the body in relative symmetric difference and distinguish it from volume estimation. The adjacent publicly indexed [box-threshold entry](https://www.unsolvedmath.com/problems?category=6&set=14) does not identify a general square-root-exponent volume lower bound. Targeted searches for the latter and later random-point-oracle references did not find an exact predecessor.

## 1. Exact convex deletion profiles at the critical shell width

Let \(B=B_2^n\), let \(\sigma\) be uniform probability on \(S^{n-1}\), and put
\[
 \Psi(t)=\sigma\{u:u_1>t\},\quad
 \delta=n^{-1/4},\quad w=\gamma/\sqrt n,\quad
 g_*=\Psi(\delta),\quad M=\delta w|\Psi'(\delta)|.
\]
Here \(\gamma>0\) is a sufficiently small absolute constant. For \(\beta\in[1/2,1]\) and \(U\in[0,1]\), prescribe
\[
 r=1-wU,\qquad g_\beta(U)=g_*+\beta M(-12 U+2U^2).
\tag{2}
\]
We construct a centrally symmetric rotationally invariant convex subset \(T_\beta\subset B\) whose deletion on every sphere of radius \(r=1-wU\) consists of the two axial caps of one-sided mass \(g_\beta(U)\). This includes the exact boundary-sphere threshold \(\delta\), independent of \(\beta\).

For \(t\in(0,1)\), the density \(-\Psi'(t)\) is proportional to \((1-t^2)^{(n-3)/2}\) and
\[
 \frac{d}{dt}\log|\Psi'(t)|=-\frac{(n-3)t}{1-t^2}.
\tag{3}
\]
On \([\delta,\delta+24\delta w]\), its ratio to \(|\Psi'(\delta)|\) is between \(9/10\) and \(1\) for \(\gamma\) sufficiently small and \(n\) large, since \(n\delta^2 w=\gamma\). Therefore the decrease of \(\Psi\) over this interval exceeds \(20M\): (2) is strictly positive and \(s(U)=\Psi^{-1}(g_\beta(U))\) exists there. Differentiating, \(g_\beta'\in[-12M,-4M]\), \(g_\beta''\in[2M,4M]\), and
\[
 4\delta w\le s'\le14\delta w,\qquad -5\delta w\le s''\le-\delta w .
\tag{4}
\]
For the second bound use \(s''=(g_\beta''-\Psi''(s)(s')^2)/\Psi'(s)\) and \(0\le\Psi''(s)(s')^2\le C\gamma M\) by (3). All estimates hold uniformly in \(\beta\).

Set \(x(U)=r s(U)\), \(y(U)=r\sqrt{1-s(U)^2}\). A prime below denotes differentiation in \(U\). From (4), for large \(n\),
\[
 \delta w\le x'\le14\delta w,\quad x''\le-\tfrac12\delta w,\quad
 -2w\le y'\le-w/2,\quad |y''|\le C\delta^2 w .
\]
Indeed \(x'=-ws+rs'\), \(x''=-2ws'+rs''\), and differentiating \(\sqrt{1-s^2}\) gives first and second derivatives \(O(\delta^2 w)\). Thus \(y''x'-y'x''<0\); the graph \(y=F_\beta(x)\) on \(x([0,1])\) is strictly concave and has slopes between \(-2/\delta\) and \(-1/(28\delta)\). Continue it affinely off both endpoints with the endpoint slopes to obtain a concave decreasing function on \([0,\infty)\). Since \(x(0)=\delta\) and \(F_\beta(\delta)=\sqrt{1-\delta^2}\), the left extension has \(F_\beta\ge1\) on \([0,\delta/2]\), and \(F_\beta(x)<0\) for \(x\ge60\delta\).

Use
\[
 T_\beta=\{(x,y)\in B: |y|\le F_\beta(|x|)\},\qquad
 x\in\mathbb R,\ y\in\mathbb R^{n-1}.
\tag{5}
\]
Composition of a concave nonincreasing function with absolute value is concave, so (5) is convex and contains \((\delta/2)B\). To verify the precise deletion profile, on the half-meridian of a sphere of radius \(r\in[1-w,1]\), compare \(F_\beta(x)\) to \(\sqrt{r^2-x^2}\). The former is at least the latter for \(x\le\delta/2\), is negative for \(x\ge60\delta\), and the difference is strictly decreasing between these thresholds: the circular graph there has slope \(O(\delta)\), whereas the slope of \(F_\beta\) is at most \(-1/(28\delta)\). Its unique crossing is the prescribed \(r s(U)=x(U)\). The region excluded on the sphere is therefore \(|x|/r>s(U)\), of mass \(2g_\beta(U)\). Denote the rotation of (5) about the line spanned by an arbitrary \(v\in S^{n-1}\) by \(T_{\beta,v}\) (the cut depends only on that line). Since \(T_{\beta,v}\) is convex and contains zero, its deleted directions at any radius at most one are a subset of the deleted directions at radius one. In particular, for \(z\in B\setminus\{0\}\) the set
\[
 D_{\beta,z}=\{v:z\notin T_{\beta,v}\}
\]
is contained in \(\{v:|v\cdot z/|z||>\delta\}\), with \(D_{\beta,0}=\varnothing\).

## 2. Poisson constructions and their volume concentration

Choose a small absolute \(\alpha>0\) with \(2\alpha<\gamma/2\), and put \(A=\alpha\sqrt n\). For each \(\beta\in[1/2,1]\) let \(\mathcal P_\beta\) be a Poisson process on \(S^{n-1}\) with intensity \(\Lambda_\beta\sigma\), where \(\Lambda_\beta=A/(2\beta g_*)\). Independently of future samples, choose the random body
\[
 K_\beta=B\cap\bigcap_{v\in\mathcal P_\beta}T_{\beta,v}.
\]
The process is finite almost surely for every \(n\); each resulting convex body is origin-symmetric and satisfies the inclusions in the theorem. The Poisson process is for choosing the body, not for choosing the observed sample count.

Write \(\mu\) for uniform probability on \(B\), \(V_\beta=\mu(K_\beta)\), and use
\[
 p_\beta(z)=\mathbb P(z\in K_\beta)=
 \exp[-\Lambda_\beta\sigma(D_{\beta,z})],\qquad
 Z_\beta=\int p_\beta\,d\mu=\mathbb E V_\beta,\qquad
 dQ_\beta=p_\beta\,d\mu/Z_\beta .
\]
These densities are radial, and \(e^{-2A}\le p_\beta\le1\), \(Z_\beta\ge e^{-2A}\). For pairs \(z,z'\neq0\) call the angle good if \(|\langle z/|z|,z'/|z'|\rangle|\le1/2\), also calling a pair with a zero point good. From the last containment in §1, in a good pair \(D_{\beta,z}\cap D_{\beta,z'}\) is contained in the union of at most four caps of threshold \((2/\sqrt3)\delta\): normalize the sum of signed unit vectors for each of the four choices of signs. By (3), translating the tail integral upward by \((2/\sqrt3-1)\delta\) shows
\[
 \Psi((2/\sqrt3)\delta)/\Psi(\delta)\le e^{-c n\delta^2}.
\]
Indeed on the interval of translation, the logarithmic slope of the density is at most \(-(n-3)\delta\). Thus uniformly in good pairs
\(\Lambda_\beta\sigma(D_{\beta,z}\cap D_{\beta,z'})\le e^{-c_3\sqrt n}\) for some \(c_3>0\), absorbing the factor \(O(A)\) for large \(n\). In all pairs this overlap intensity is at most \(2A\). Two independent radial samples from \(Q_\beta\), or from \(\mu\), have a bad angle with probability at most \(C e^{-cn}\) by the sphere-coordinate density used in (3).

The Poisson void formula gives the exact identity
\[
 \frac{\mathbb E V_\beta^2}{Z_\beta^2}-1
 =\int \big(e^{\Lambda_\beta\sigma(D_{\beta,z}\cap D_{\beta,z'})}-1\big)
          \,dQ_\beta(z)dQ_\beta(z').
\]
Its integrand on good angles is at most \(C e^{-c_3\sqrt n}\), and the contribution of other pairs is at most \(C e^{2A-cn}\). Therefore for some absolute \(b>0\), uniformly in \(\beta\),
\[
 \mathbb P(G_\beta^c)\le e^{-b\sqrt n},\qquad
 G_\beta=\{|V_\beta/Z_\beta-1|\le e^{-b\sqrt n}\},
\tag{6}
\]
by Chebyshev with \(b\) reduced as needed. This is relative concentration, not a comparison of the unnormalized inclusion densities alone.

## 3. The actual fixed-sample mixtures are indistinguishable

Let \(P_\beta^{(N)}\) be the law obtained by drawing \(K_\beta\) as above and then, conditional on that body, drawing exactly \(N\) independent uniform points in it. If a list \(z_1,\ldots,z_N\) has only good angles, inclusion–exclusion for the union of the deletion sets gives
\[
 \mathbb P(z_1,\ldots,z_N\in K_\beta)
 \le \left(\prod_{i=1}^N p_\beta(z_i)\right)
             \exp\!\big({N\choose2}e^{-c_3\sqrt n}\big).
\tag{7}
\]
On the good-volume event, the density of any observed pair under a fixed \(K_\beta\), relative to \(\mu^{\otimes2}\), is at most \(V_\beta^{-2}\le 4e^{4A}\). Thus the probability under the actual experiment that the body is not in \(G_\beta\) or the observed list has a bad angle is at most \(e^{-b\sqrt n}+C N^2e^{4A-cn}\).

Restrict the true mixture to good volumes and good observed angles to get a subprobability. Its density is
\(\mathbf 1_{\rm good\ angles}\mathbb E[\mathbf 1_{G_\beta}\mathbf 1_{\{z_i\in K_\beta\ \forall i\}}/V_\beta^N]\) relative to \(\mu^{\otimes N}\). On \(G_\beta\) use \(V_\beta^{-N}\le [Z_\beta(1-e^{-b\sqrt n})]^{-N}\); then (7) shows that this entire subprobability is bounded above by
\[
 (1-e^{-b\sqrt n})^{-N}\exp\!\big({N\choose2}e^{-c_3\sqrt n}\big)\,
 Q_\beta^{\otimes N}.
\]
For \(N\le e^{c_0\sqrt n}\) with \(c_0>0\) sufficiently small, the prefactor is \(1+O(e^{-c\sqrt n})\), and the removed mass is \(O(e^{-c\sqrt n})\). By applying the resulting one-sided domination to arbitrary events and their complements,
\[
 \|P_\beta^{(N)}-Q_\beta^{\otimes N}\|_{\rm TV}\le O(e^{-c\sqrt n}).
\tag{8}
\]
This argument does not condition the prior of the body by its volume or weight rare small bodies by their pointwise likelihoods.

For \(r=|z|=1-wU\) in the outer shell, (2) gives precisely
\[
 p_\beta(z)=\exp[-A/\beta-(AM/g_*)(-12U+2U^2)] .
\tag{9}
\]
Thus the ratio of \(p_{\beta_1}\) and \(p_{\beta_2}\) on the shell is \(e^{A/\beta_2-A/\beta_1}\). The inner ball has \(\mu\)-mass at most \(e^{-\gamma\sqrt n}\), and each \(Q_\beta\) assigns it at most \(e^{-(\gamma-2\alpha)\sqrt n}\). The conditional laws of all \(Q_\beta\) on the shell coincide by (9); hence
\(\|Q_{\beta_1}-Q_{\beta_2}\|_{\rm TV}\le C e^{-(\gamma-2\alpha)\sqrt n}\). The same calculation with the integrals on the shell gives uniformly
\[
 \frac{Z_{\beta_1}}{Z_{\beta_2}}
 = e^{A/\beta_2-A/\beta_1}\big(1+O(e^{-(\gamma-2\alpha)\sqrt n})\big).
\tag{10}
\]
By the product total variation bound and (8), the true \(P_\beta^{(N)}\) are pairwise within \(O(e^{-c\sqrt n})\) after making \(c_0\) smaller once more.

## 4. Estimator consequence

Take \(\beta=1,1/2\); their typical volumes have ratio \(e^A(1+O(e^{-c\sqrt n}))\). On the corresponding good-volume events in (6), successful multiplicative estimation at factor \(F=e^{A/4}\) would put the output in two disjoint deterministic intervals
\[
 \left[F^{-1}(1-e^{-b\sqrt n})Z_\beta\,\operatorname{vol}(B),\
       F(1+e^{-b\sqrt n})Z_\beta\,\operatorname{vol}(B)\right].
\]
The two sampling laws, including any independent estimator randomization, are within \(O(e^{-c\sqrt n})\) in total variation. Consequently the average success over the two priors is at most \(1/2+O(e^{-c\sqrt n})\), after adding the rare bad-volume events. This implies (1) with \(c_1=\alpha/4\) and smaller \(c_2\). Any stopping estimator using at most the stated sample count can be given the entire fixed list and ignore its unused suffix, so has the same lower bound.

For fixed approximation factor \(F\), instead choose parameters with \(A/\beta\) increasing from \(A\) to \(2A\) in steps \(2\log F+2\). This gives \(\asymp_F\sqrt n\) pairwise disjoint success intervals, over mutually indistinguishable input laws. The average success is at most the reciprocal of this number plus \(O(e^{-c\sqrt n})\), as claimed.

*Proof checked independently internally; not externally refereed. No claim of an optimal upper bound or an \(\exp(cn)\) lower bound.*
