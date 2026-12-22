# The exact exponential rate of Meckes's simplex-inclusion reversal factor

For a full-dimensional compact convex body \(K\subset\mathbb R^d\), let \(W(K)\) be the \(d\)-volume of the simplex spanned by \(d+1\) independent uniform points, and let \(\Sigma_K\) be the covariance of the uniform law. Let \(\mathcal C_d\) be one of the classes of all such bodies, origin-symmetric bodies, or unconditional bodies. Define
\[
 c_d=\sup_{K\subseteq L,\ K,L\in\mathcal C_d}\frac{\mathbb E W(K)}{\mathbb E W(L)},
 \qquad
 b_d=\sup_{K\subseteq L,\ K,L\in\mathcal C_d}\frac{\det\Sigma_K}{\det\Sigma_L}.
\]

**Theorem.** Uniformly for every convex body \(K\) of dimension \(d\),
\[
 \frac{\sqrt{\mathbb E W(K)^2}}{\mathbb E W(K)}
 \le \exp\big(C\log^2(2d)\big).
\]
Consequently in each of the three classes,
\[
 \boxed{\quad \lim_{d\to\infty}c_d^{\,1/d}
       =\lim_{d\to\infty}b_d^{\,1/(2d)}
       =\sup_{j\ge1} b_j^{\,1/(2j)}<\infty.\quad}                    \tag{1}
\]
The rightmost formula does not evaluate the numerical rate. For unconditional bodies it is strictly greater than \(1.0059\), by the explicit prototype in [the companion note](sylvester-symmetric-inclusion.md); for unrestricted bodies [Ferudun's prototype](https://eulersolve.org/papers/owr-15215-006/) already yields a higher bound \(1.01392\ldots\).

## 1. Scope and prior

Meckes's original unrestricted monotonicity question and its boundary-point criterion are in [Rademacher, Mathematika 58 (2012)](https://arxiv.org/abs/1008.3944); a quantitative formulation is recorded by Reitzner in [Oberwolfach Report 10/2017](https://ems.press/content/serial-article-files/46672?nt=1#page=21). Ferudun's October 15, 2026 unrefereed [preprint, Thm. 6.1 and Rem. 6.4](https://eulersolve.org/papers/owr-15215-006/paper.pdf?v=a021c9dbef4f#page=10) already proves exponential growth and the lower direction of (1) by a product argument. Its §7 Questions 1–2 explicitly leave open the existence of the exponential limit and the uniform subexponential comparison of first and second moments. The latter is a direct consequence of inserting Klartag's 2023 logarithmic Poincaré bound into Ferudun's conditional Gram–Schmidt comparison. Both questions as just specified follow; no priority is claimed for the product transfer, the Gram–Schmidt comparison, or the bare exponential growth theorem. No later source proving this consequence was located in the targeted search. The proof needs no claimed 2026 dimension-free KLS result.

## 2. Uniform comparison

Whiten and center the body by an invertible affine map. The moment ratio is unchanged. For the resulting isotropic log-concave \(X\), [Klartag, Theorem 1.2 and (1.5), 2023](https://arxiv.org/pdf/2303.14938#page=3) give a Poincaré constant \(P_d\le C_0\log(2d)\), in the normalization \(\operatorname{Var}f(X)\le P_d\,\mathbb E\|\nabla f(X)\|_2^2\). The one-dimensional case is immediate and can be absorbed into the constant.

For any orthogonal projection \(P\) of rank \(r\ge1\) and fixed \(a\in\mathbb R^d\), set \(Z=\|P(X-a)\|\). Then with \(s=\mathbb E Z^2=r+\|Pa\|^2\),
\[
 \mathbb E Z^4\le s^2+4P_ds
\]
by Poincaré applied to \(f(x)=\|P(x-a)\|^2\), for which \(\|\nabla f(x)\|^2=4f(x)\). This holds for every \(P,a\), irrespective of any future conditioning. Interpolating moments by Hölder,
\[
 \mathbb E Z\ge \frac{(\mathbb E Z^2)^{3/2}}{(\mathbb E Z^4)^{1/2}}
 \ge \frac{s}{\sqrt{s+4P_d}}\ge \frac{\sqrt r}{\sqrt{1+4P_d/r}}.      \tag{2}
\]
The final scalar function is increasing in \(s>0\).

Condition on the simplex's first point \(X_0=a\) and Gram–Schmidt the independent difference vectors \(X_i-a\), \(1\le i\le d\). At step \(i\) the projection in (2) is the complement of the span of the previous \(i-1\) vectors, where \(r=d-i+1\) almost surely by absolute continuity. The new \(X_i\) is still uniform on the whitened body, even given the earlier points. The bound (2) is deterministic in \(r\), so conditioning successively from the last factor gives
\[
 d!\,\mathbb E W(K)\ge \sqrt{d!}\prod_{r=1}^d(1+4P_d/r)^{-1/2}
\]
for the isotropic body. On the other hand, [Rademacher, Lemma 4](https://arxiv.org/abs/1008.3944) gives
\((d!)^2\mathbb E W(K)^2=(d+1)!\det\Sigma_K\).
Indeed the centered affine determinant expands as the alternating sum of its \(d+1\) minors; distinct minor cross terms vanish by conditioning on the point present in just one, and each squared minor has expectation \(d!\det\Sigma_K\) by expanding its determinant in permutations. Combining the formulas gives the explicit bound
\[
 \frac{\sqrt{\mathbb E W(K)^2}}{\mathbb E W(K)}
 \le \Theta_d:=\sqrt{d+1}\prod_{r=1}^d(1+4P_d/r)^{1/2}.
\]
Since \(\log(1+t)\le t\), \(\log\Theta_d\le\frac12\log(d+1)+2P_d(1+\log d)=O(\log^2(2d))\). This is uniform in \(K\). Even an older \(O(\sqrt d)\) Poincaré bound would have sufficed for \(o(d)\).

## 3. Supremum and limit

Cauchy–Schwarz and the comparison give pointwise
\[
 \Theta_d^{-1}\left(\frac{\det\Sigma_K}{\det\Sigma_L}\right)^{1/2}
 \le\frac{\mathbb E W(K)}{\mathbb E W(L)}
 \le\Theta_d\left(\frac{\det\Sigma_K}{\det\Sigma_L}\right)^{1/2}.
\]
Take suprema, and use that \(\Theta_d^{1/d}\to1\). Each class is closed under Cartesian products, and product uniform laws have covariance block diagonal. Thus \(b_{d+e}\ge b_d b_e\), using approximate maximizing pairs if necessary; also \(b_d\ge1\). Fekete's lemma proves (1).

For finiteness, the isotropic constant \(\mathcal L_K=(\det\Sigma_K)^{1/(2d)}|K|^{-1/d}\) is uniformly bounded above by [Klartag–Lehec, Affirmative Resolution of Bourgain's Slicing Problem](https://arxiv.org/abs/2412.15044). It is universally bounded below: in centered scalar-covariance position the ball of the same volume minimizes the integral of the squared radius; for the unit ball \(\mathcal L_{B_2^d}=|B_2^d|^{-1/d}/\sqrt{d+2}\), and \(|B_2^d|\le(2\pi e/d)^{d/2}\) follows by integrating the Gaussian \(e^{-d\|x\|^2/2}\). Since \(|K|\le |L|\), the covariance-determinant ratio to the \(1/(2d)\) power is at most \(\mathcal L_K/\mathcal L_L\), a universal constant. This argument also clarifies that no numeric optimal rate is asserted by (1).

**Optional later sharpening.** A verified dimension-free isotropic Poincaré theorem in the same normalization would replace the uniform \(\exp(O(\log^2d))\) factor by \(d^{O(1)}\); the older published bound used here is already enough for all assertions.
