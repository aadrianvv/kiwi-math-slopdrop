# The exact flow formula and a sharp logarithmic signed-path relaxation bound

Research draft, 18 December 2026. Lead result: retaining signs while averaging the **path second moment** improves the sharp worst-case loss from two logarithms to one on uniform-stationary chains. This is different from averaging each signed commodity flow before taking its second moment, which is always exactly optimal.

## 1. Statement and prior scope

Let \(P\) be a finite irreducible reversible transition matrix, with stationary law \(\pi\) on \(n\ge2\) points. Write \(\tau=(1-\lambda_2(P))^{-1}\), using the second-largest eigenvalue, not the largest nontrivial modulus. For each undirected nonloop edge \(e\), put \(c_e=\pi_xP_{xy}\) for its endpoints, and choose an arbitrary edge orientation. For a simple directed traversal \(\gamma\), let \(a_\gamma\in\mathbb R^E\) have coordinate \(+c_e^{-1/2}\) or \(-c_e^{-1/2}\) according to the traversal relative to the chosen orientation, and zero on unused edges. Let \(\Gamma_{\mathrm{s}}\) be the infimum of
\[
 \left\|\frac12\sum_{x,y}\pi_x\pi_y
               \mathbb E[a_{\gamma_{xy}}a_{\gamma_{xy}}^{\mathsf T}]\right\|_{\rm op}
 \tag{1}
\]
over path laws connecting every pair; use the empty path on the diagonal. Orientation choices do not affect the norm.

**Theorem.** Writing \(\pi_*=\min_x\pi_x\) and
\(t=\lceil2\tau\log(2/\pi_*)\rceil\), one has
\[
 \tau\le\Gamma_{\mathrm{s}}\le \tau+t .
 \tag{2}
\]
In particular the sharp uniform order of \(\Gamma_{\mathrm{s}}/\tau\) over \(n\)-state reversible matrices with uniform \(\pi\) is \(\Theta(\log n)\): fixed-degree regular expanders witness the lower bound. The same reach of the upper bound holds whenever \(\pi_*\ge n^{-C}\) for fixed \(C\). No universal \(O(\log n)\) bound over arbitrary stationary weights is asserted. For simple random walk on the \(n\)-cycle (\(n\ge3\)) the exact value is
\[
 \Gamma_{\mathrm{s}}(C_n)=
 \max\left\{\frac1{1-\cos(2\pi/n)},
 \begin{cases}(n^2-1)/12,&n\ \text{odd},\\
               (n^2+2)/12,&n\ \text{even}.
 \end{cases}\right\}.
 \tag{3}
\]
The factor over \(\tau\) thus tends to \(\pi_{\rm circ}^2/6>1\), where \(\pi_{\rm circ}\) is the circular constant.

If instead the mean flow of each commodity is formed *before squaring*, the infimum is exactly \(\tau\), attained simultaneously by electrical flows. This supplies an exact flow-infimum formulation for [Aldous–Fill Open Problem 3.44](https://www.stat.berkeley.edu/~aldous/RWG/Book_Ralph/Ch3.S8.html) (also [the monograph, p. 111](https://www.stat.berkeley.edu/~aldous/RWG/book.pdf#page=111)); its linear-algebraic proof is just the simultaneous orthogonal projection underlying the classical Thomson principle. We do not claim new electrical network theory, nor that it makes the usual unsigned path congestion exact. For that latter path method, [Kahale's 1995 DIMACS report and 1996 IPCO paper](https://archive.dimacs.rutgers.edu/archive/TechnicalReports/abstracts/1995/95-41.html), with [1997 journal version](https://onlinelibrary.wiley.com/doi/abs/10.1002/%28SICI%291098-2418%28199712%2911%3A4%3C299%3A%3AAID-RSA2%3E3.0.CO%3B2-U), already give the optimized unsigned semidefinite bound and its sharp logarithm-squared loss. See also [Guattery–Leighton–Miller, §2](https://www.cs.cmu.edu/~glmiller/Publications/Papers/GuLeMiTech97.pdf#page=5) for the edge-length path-embedding version. The new part here is the cost (1), its logarithmic bound for uniform stationarity, and the explicit persistent signed covariance gap. Targeted searches on signed edge-incidence path embeddings, Kahale's extensions, and loop-erased comparative spectral bounds did not locate this signed second-moment result. The signed model is not a claim about absolute-value congestion.

## 2. Three ways of using the same paths

Let \(\nabla g(e)=\sqrt{c_e}(g(e^+)-g(e^-))\), and write \(\mathcal G=\operatorname{im}\nabla\) for the gradient space in Euclidean edge coordinates. Reversibility gives
\(\|\nabla g\|^2=\langle g,(I-P)g\rangle_\pi\). For every \(x\)-to-\(y\) path,
\[
 \langle a_\gamma,\nabla g\rangle=g(y)-g(x).
 \tag{4}
\]
Thus the compression of every matrix in (1) to \(\mathcal G\) has quadratic form \(\operatorname{Var}_\pi(g)\) on \(\nabla g\), and its norm is precisely \(\tau\) by the Poincaré variational principle. This proves the lower bound.

The average-before-square value is the infimum of
\[
 \left\|\frac12\sum_{x,y}\pi_x\pi_y
               \bar a_{xy}\bar a_{xy}^{\mathsf T}\right\|_{\rm op},
 \qquad \bar a_{xy}=\mathbb E a_{\gamma_{xy}}.
 \tag{5}
\]
The lower bound \(\tau\) is unchanged by (4). For equality, let \(a^*_{xy}\) be the orthogonal projection of any \(a_\gamma\) onto \(\mathcal G\); it is independent of the path by (4). In unnormalized flow coordinates, \(\sqrt{c_e}a^*_{xy}(e)\) is a unit electrical \(x\)-to-\(y\) flow: the divergence is the endpoint demand by (4), and the flow is conductance times a potential difference since \(a^*_{xy}\in\mathcal G\). Along each positive-flow arc that potential strictly increases (or decreases with the opposite overall sign convention), so its oriented support has no directed cycles. The usual elementary acyclic flow decomposition gives a distribution on simple \(x\)-to-\(y\) paths whose mean is \(a^*_{xy}\): follow positive-flow arcs to the sink, subtract the smallest flow on the chosen path, and repeat. Then the matrix in (5) vanishes on \(\mathcal G^\perp\), and its gradient compression has norm \(\tau\). Equivalently (5) can be minimized over all signed unit flows with the same divergences, where the same orthogonal projection gives the optimizer. Jensen gives the matrix inequality between (5) and (1) for any fixed routing, not equality in general.

In contrast, the usual matrix \(a_\gamma\mapsto |a_\gamma|\) drops signs **before** taking the path second moment. It bounds (1) from above, since \(|\langle a_\gamma,f\rangle|\le\langle |a_\gamma|,|f|\rangle\). Its Perron eigenvalue for fixed routing is the infimum over positive edge lengths \(\ell_e\) of the maximal weighted path congestion
\[
 \max_e\frac{1}{2c_e\ell_e}\sum_{x,y}\pi_x\pi_y
     \mathbb E\!\left[1_{\{e\in\gamma_{xy}\}}\sum_{e'\in\gamma_{xy}}\ell_{e'}\right];
\]
this is the Collatz–Wielandt formula with the positive vector \((\sqrt{c_e}\ell_e)_e\), and remains an infimum when the nonnegative matrix is reducible. Optimizing the unsigned scheme is Kahale's sharp \(O(\log^2 n)\) baseline, not the method proved below.

## 3. Stationary bridges and loop erasure

Use \(Q=(I+P)/2\). Its eigenvalues lie in \([0,1]\), with nonconstant maximum \(1-1/(2\tau)\). By the reversible spectral expansion and Cauchy–Schwarz,
\[
 \left|Q^t(x,y)/\pi_y-1\right|
 \le e^{-t/(2\tau)}\sqrt{(1/\pi_x-1)(1/\pi_y-1)}\le1/2 .
 \tag{6}
\]
Given \(x,y\), sample the time-\(t\) \(Q\)-bridge from \(x\) to \(y\), then take its chronological loop erasure. The output is a simple path in the original support. Reversal symmetry of the path distributions is unnecessary, but can be restored by averaging the two reversed laws, without altering (1).

Here loop erasure does not increase the second moment of any signed edge sum under a fixed bridge. To prove this, write the finite bridge as successive last-exit blocks. If the current retained vertex is \(v_i\) at time \(r_i\), let \(s_i\) be its last visit in the walk; the block from \(r_i\) to \(s_i\) is closed, and the next retained edge goes from \(v_i\) to the vertex at time \(s_i+1\), unless \(s_i=t\). The closed block cannot visit any earlier retained vertex. Reversing any one such block keeps the retained skeleton and each block's time interval unchanged: its endpoints stay put and its occurrences of all earlier or later retained vertices do not affect their designated last visits. Detailed balance preserves its path weight (the ratios of \(\pi\) telescope around the closed block). This is an involution on a conditioned fiber of retained skeleton and last-exit times. For an antisymmetric edge observable \(h(x,y)\) with value zero on holds, its sum on a reversed block changes sign. The conditional expected erased contribution is therefore zero for each block. The signed sum on the retained path is the conditional expectation of the signed sum on the full bridge. Jensen proves the second-moment assertion, including the case of an empty retained path.

Now split \(f=\nabla g+h\) orthogonally in \(\mathbb R^E\), with \(h\in\mathcal G^\perp\). The antisymmetric observable corresponding to \(h\) is \(\pm h_e/\sqrt{c_e}\) at a traversal of edge \(e\). Its conditional mean for a \(Q\)-step from any state is zero, by \(\mathcal G^\perp\) (the weighted divergence constraint). Its unconditional one-step second moment for a stationary \(Q\)-walk is \(\|h\|^2\): the two orientations have total probability \(c_e\). Hence the martingale sum over \(t\) steps has second moment \(t\|h\|^2\) under the stationary walk.

The joint endpoint law for that walk is \(\pi_xQ^t(x,y)\), which dominates \(\pi_x\pi_y/2\) by (6). Replacing it by \(\pi\otimes\pi\) in the nonnegative second-moment estimate costs at most 2, with the same conditional bridges. Loop erasure gives
\(\tfrac12\mathbb E_{\pi\otimes\pi}\langle h,a_{\gamma_{xy}}\rangle^2\le t\|h\|^2\).
The gradient part is exact by (4):
\(\tfrac12\mathbb E_{\pi\otimes\pi}\langle\nabla g,a_{\gamma_{xy}}\rangle^2=\operatorname{Var}_\pi(g)\le\tau\|\nabla g\|^2\).
By the \(L^2\) triangle and Cauchy–Schwarz inequalities, the full form is at most
\((\sqrt\tau\,\|\nabla g\|+\sqrt t\,\|h\|)^2\le(\tau+t)\|f\|^2\).
This proves (2).

## 4. Sharpness and exact cycle obstruction

For a \(d\)-regular graph with simple random walk, \(c_e=(nd)^{-1}\), so the trace of every matrix in (1) is \((nd/2)\mathbb E_{\pi\otimes\pi}|\gamma_{xy}|\). Dividing by the number \(nd/2\) of edges gives
\(\Gamma_{\mathrm{s}}\ge\mathbb E_{\pi\otimes\pi}d_G(x,y)\).
For a fixed \(d\ge3\), a ball of radius \(r\) has size \(O_d((d-1)^r)\), and hence this mean is \(\Omega_d(\log n)\). Take a fixed-degree regular expander family with \(\tau=O(1)\), e.g. from [Friedman's random regular spectral theorem](https://arxiv.org/abs/cs/0405020). This proves sharpness with (2). On the same examples the unsigned norm is at least the mean squared graph distance, by testing the constant unit edge vector; this is \(\Omega(\log^2 n)\), consistent with Kahale's result.

On the cycle take clockwise orientation, \(c_e=1/(2n)\). Its gradient space is the orthogonal complement of the constant unit edge vector \(z\). Any simple path of length \(l\) has \(|\langle z,a_\gamma\rangle|^2=2l^2\), so the Rayleigh value on \(z\) is at least \(\mathbb E_{\pi\otimes\pi}d_{C_n}(x,y)^2\). Choose shortest paths with the two equal routes split fairly when they occur. The resulting matrix commutes with all cyclic rotations, so the constant line is invariant and there is no cross block between it and \(\mathcal G\). On the line the norm is exactly the preceding mean squared distance, and on \(\mathcal G\) it is \(\tau\) by (4); this is optimal. The formulas in (3) follow by summing the squares of \(0,1,\ldots,\lfloor n/2\rfloor\) with the twofold distance multiplicities except for the possible diameter.
