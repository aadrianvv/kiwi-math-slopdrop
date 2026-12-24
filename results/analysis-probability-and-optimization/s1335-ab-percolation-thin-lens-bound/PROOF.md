# A lens-volume upper bound for the continuum AB percolation threshold

Research draft. For every fixed \(r>0\) and \(d≥2\), with notation as in Penrose, let \(\lambda_c=\lambda_c(2r)\). As \(\delta\downarrow0\) the \(B\)-intensity for continuum AB percolation satisfies
\[
  \mu_c(r,\lambda_c+\delta)\ \le C_{d,r}\,\delta^{-(d+1)/2}\log(1/\delta).
\tag{1}
\]
This improves Penrose's published upper exponent \(2d\). It does not match the logarithmic lower bound of Dereudre–Penrose; the true order is not asserted.

[Penrose, *Continuum AB percolation and AB random geometric graphs* (2014)](https://doi.org/10.1239/jap/1417528484), Theorem 1.1(ii) and the displayed bound in §2, proves \(\mu_c=O(\delta^{-2d}|\log\delta|)\). [Dereudre–Penrose, *On the critical threshold for continuum AB percolation* (2018 issue, 2019 online), (1.1)–(1.2)](https://arxiv.org/abs/1712.04737) records that upper bound and gives \(\mu_c\ge c\log(c/\delta)\). The model is a graph on the union of two independent homogeneous Poisson processes \(A_\lambda,B_\mu\) in \(\mathbb R^d\), with edges only between opposite types at Euclidean distance ≤r. The method below retains Penrose's scaling-and-discretization framework but replaces the older local independent correction by a uniform conditional probability estimate and uses the full near-tangency lens. Targeted searches for this exponent and later AB critical intensity bounds did not locate an exact antecedent.

## 1. Discretization with a near-critical reserve

Put \(\lambda=\lambda_c+\delta\), \(\nu=\lambda_c+\delta/2\), and choose \(s=2r(1-c\delta)\) with \(c>0\) fixed sufficiently small depending on \(d,r\). Then \(\nu>\lambda_c(s)=\lambda_c\,(2r/s)^d\) by scaling, with baseline \(\lambda_c=\lambda_c(2r)\). For example take \(c=(8d\lambda_c)^{-1}\) and use \((1-u)^{-d}\le1+2du\) for sufficiently small \(u\). Tile space by cubes of side \(\rho\asymp\delta\), with centers \(x_i\), and take \(\rho\) small enough that the center-to-corner distance \(h=\rho\sqrt d/2\) obeys \(h\le (2r-s)/8\). Write \(D=s+2h\), \(R=r-h\), and
\[
 L_{ij}=\overline B_R(x_i)\cap\overline B_R(x_j),\qquad i\ne j,\quad |x_i-x_j|\le D .
\]
This deterministic lens is contained in the radius-\(r\) balls of *all* points of both cubes. Its gap parameter \(\epsilon=2R-D=(2r-s)-4h\) is at least \((2r-s)/2\asymp\delta\), and
\[
  |L_{ij}|\ge c_0\delta^{(d+1)/2}.
\tag{2}
\]
Indeed, in coordinates centered at the pair midpoint, with the first axis along the line of centers, the cylinder of half-length \(\epsilon/4\) and transverse radius \(\sqrt{R\epsilon}/2\) lies in both balls: the axial distance to either center is at most \(R-\epsilon/4\), and \((R-\epsilon/4)^2+R\epsilon/4\le R^2\) for small \(\epsilon\). Since \(R\) is bounded away from zero, its volume gives (2).

The IID site process of open probability \(p_\nu=1-e^{-\nu\rho^d}\) on these centers percolates with adjacency range D. In fact identify it with the occupied cubes of an independent \(\nu\)-Poisson process and project an infinite Gilbert component at range s to its occupied cubes. Every consecutive pair of distinct cubes is adjacent at range D, and infinitely many cubes occur by local finiteness. The condition \(\nu>\lambda_c(s)\) gives such a component almost surely. No rate of supercritical crossings is used.

## 2. A uniform conditional thinning estimate

Write \(T_i=\mathbf1\{A_\lambda\text{ occupies cube }i\}\), IID Bernoulli with parameter \(p=1-e^{-\lambda\rho^d}\), independent of \(B_\mu\). Let \(F_i(B)=1\) if every lens \(L_{ij}\) above is occupied by \(B\), and \(X_i=T_i F_i(B_\mu)\). If adjacent \(X\)-open cubes choose one \(A\)-point apiece, there is a \(B\)-point within range r of both, so every path in the \(X\)-graph is realized by a path in the AB graph.

Fix any deterministic one of the lenses \(S=L_{ij}\). For every finite set \(W\) of cubes and every feasible pattern \(\xi\) of \(X_W\), we have
\[
 \mathbb P(B_\mu(S)=0\mid X_W=\xi)
 \le (1-p)^{-K}\, e^{-\mu|S|}
 \le C_0 e^{-\mu|S|},
 \qquad K\le C_{d,r}\rho^{-d}.
\tag{3}
\]
To prove this, fix the configuration of \(B_\mu\) off \(S\). The likelihood of the pattern for a given complete B configuration is
\[
 {\cal L}_\xi(B)
   =\prod_{j\in W:\xi_j=1}pF_j(B)\,
      \prod_{j\in W:\xi_j=0}\bigl(1-pF_j(B)\bigr).
\]
Replacing the empty configuration inside \(S\) by arbitrary points cannot decrease any factor with \(\xi_j=1\). If its value when empty is zero the desired product inequality is automatic. Each factor with \(\xi_j=0\) is in \([1-p,1]\), so its empty value is at most \((1-p)^{-1}\) times its new value. Only centers whose radius-R ball meets \(S\) can be affected, since \(F_j\) inspects \(B\) only in \(\overline B_R(x_j)\); all those centers lie within distance \(2r\) of one center of \(S\). There are at most \(K\le C_{d,r}\rho^{-d}\) such cubes. Thus for *every* configuration inside \(S\),
\(
{\cal L}_\xi(B|_{S^c})\le (1-p)^{-K}{\cal L}_\xi(B).
\)
Average under the independent inside/outside Poisson laws and multiply the empty likelihood by the unconditional void probability \(e^{-\mu|S|}\). This proves the first inequality of (3) after dividing by the positive pattern probability. The second follows from \((1-p)^{-K}=\exp(\lambda\rho^dK)\le C_0\), uniformly near \(\lambda_c\). The proof applies to arbitrary feasible finite patterns, not just ones typical under a given exploration or at common boundary conditions.

Since each \(F_i\) checks at most \(C_1\rho^{-d}\) lenses, (2)–(3) and independence of \(T_i\) from \(B_\mu\) and other \(T_j\) give, for every \(i\notin W\),
\[
 \mathbb P(X_i=1\mid X_W=\xi)
 \ge p\bigl(1-C_2\rho^{-d}\exp[-c_0\mu\delta^{(d+1)/2}]\bigr).
\tag{4}
\]
This remains uniform even for patterns with many zeros, where a simple unconditional high-density argument need not suffice.

## 3. Domination and conclusion

For small \(\delta\), \((p-p_\nu)/p\ge c_3\delta\), by the formulas for \(p,p_\nu\) and \(\lambda-\nu=\delta/2\). Choose \(\mu=C\delta^{-(d+1)/2}\log(1/\delta)\) in (4), with \(C\) large enough that \(c_0C>d+1\). Since \(\rho\asymp\delta\), the bracket defect is \(o(\delta)\); hence the right side is at least \(p_\nu\).

For completeness, enumerate the countable set of cubes. Generate \(X\) sequentially from its one-site conditional probabilities using independent uniforms, and at each index generate an IID comparison Bernoulli by thresholding the same uniform at \(p_\nu\). The uniform finite-pattern bound guarantees the comparison process lies below \(X\), so the latter percolates at adjacency range D. Its marginal law in this coupling is exactly the law of the retained process; therefore it percolates in the original construction as well. The representative \(A\)-points with the intervening occupied B lenses give an infinite AB component (different cubes use distinct \(A\)-points; B points may be shared). This proves (1).

The exponent \((d+1)/2\) here comes from the volume of the thinnest lens in the construction; it is not shown to be a lower bound or the exact exponent of the critical curve.