# Isolated singularities for the equation printed in Maz’ya Problem 53

## Statement and exact scope

In [Maz’ya, *Seventy Five (Thousand) Unsolved Problems in Analysis and PDEs* (2018), §6.7, (6.7)–(6.8)](https://link.springer.com/content/pdf/10.1007%2Fs00020-018-2460-8.pdf#page=28), also in the [author-hosted version](https://users.mai.liu.se/vlama82/pdf/Problems2018l_0312.pdf#page=27), the equation is
\[
 \Delta u=-\frac{2u}{1+|u|^2}|\nabla u|^2,\qquad u:\Omega\subseteq\mathbb R^2\longrightarrow\mathbb R^2. \tag{1}
\]
The question asks whether the punctured-disk solution \(u=(\cos\log r,\sin\log r)\) describes the only possible isolated singularity. For (1) as printed the answer is no: there is an unbounded finite-energy weak solution with a different singularity, and even a bounded punctured-classical example of nonzero angular degree. By contrast, **every locally bounded \(W^{1,2}_{\rm loc}\) weak solution of (1) is smooth**. This regularity statement also holds with any fixed finite target dimension.

The distinction matters: the printed circulating map has \(|\nabla u|^2=r^{-2}\), so neither finite energy nor an \(L^1_{\rm loc}\) right-hand side at the origin. Moreover, the actual example [Frehse, Math. Z. 134 (1973), 229–230](https://doi.org/10.1007/BF01214096), as reproduced explicitly in [Petraszczuk (2025), equations (1.2)–(1.3)](https://link.springer.com/article/10.1007/s00209-025-03851-2#Sec1), contains a target-tangential term: its right-hand side is \(-2(u_1+u_2,u_2-u_1)|\nabla u|^2/(1+|u|^2)\) and its map is \((\sin\log\log(1/r),\cos\log\log(1/r))\). Petraszczuk's prescribed-singular-set result concerns that different system. The theorem below does not assert removability for it or settle a reinterpretation involving that system.

## 1. Finite-energy counterexample and radial classification

Set \(s=\log(1/r)\), \(F(y)=y+y^3/3\), and take \(q(s)=F^{-1}(s)\) on \(s>2\). Then \(u(x)=(q(s),0)\) solves (1) on the punctured disk since
\[
 q'=\frac{1}{1+q^2},\qquad
 q''=-\frac{2q}{1+q^2}(q')^2,\qquad
 \Delta u=\frac{(q'',0)}{r^2}.
\]
Now \(q(s)\sim(3s)^{1/3}\), \(q'=O(s^{-2/3})\), and \(q''=O(s^{-5/3})\). In polar coordinates the Dirichlet integral is \(2\pi\int_2^\infty(q')^2ds<\infty\), the \(L^2\) integral has the extra factor \(e^{-2s}\), and the norm of the right-hand side integrates as \(2\pi\int_2^\infty|q''|ds<\infty\). Integrating against compactly supported smooth tests in annuli with inner radius \(\varepsilon\), the boundary terms for the first Sobolev derivative are \(O(\varepsilon |q(\log(1/\varepsilon))|)\), and the boundary flux for the weak equation is \(O(q'(\log(1/\varepsilon)))\). Both vanish. Thus this is a standard \(W^{1,2}\) weak solution on the full disk with an isolated divergent value, unlike the bounded oscillation in (6.8).

For the bounded, punctured-classical interpretation, \(u(x)=x/|x|\) also solves (1), since \(|u|=1\), \(|\nabla u|^2=r^{-2}\), and \(\Delta u=-u/r^2\). Its degree on each source circle is one, whereas the map in (6.8) has degree zero. Neither of these two bounded punctured-classical models has finite energy.

More generally, every classical radial punctured solution with finite Dirichlet integral has a fixed target line unless it is constant. Indeed the radial equation for the vector \(q(s)\) gives two first integrals:
\[
 q\wedge q'=J,\qquad (1+|q|^2)^2|q'|^2=K .
\]
If \(J\ne0\), then \(|J|\le\sqrt K|q|/(1+|q|^2)\) forces \(|q|\) to be bounded, so \(|q'|^2\) has a positive lower bound for all large \(s\), a contradiction. If \(J=0\) and the solution is not constant, at any time with \(q\ne0\) the initial value and velocity lie on a line through zero. ODE uniqueness preserves this line. Writing \(q=e\,y\) for a fixed unit vector, \([(1+y^2)y']'=0\), and hence \(y+y^3/3=as+b\). For \(a\ne0\) these give precisely the cube-root logarithmic radial divergences. This is a radial classification, not a nonradial one.

## 2. Bounded finite-energy solutions are smooth

Work on an interior disk where \(|u|\le M\) almost everywhere and write \(a=1+|u|^2\), \(E(B)=\int_B|\nabla u|^2\). For target indices \(i,j\) define the currents
\[
 J^{ij}=u_i\nabla u_j-u_j\nabla u_i .
\]
Their divergence vanishes, since the right-hand side of (1) is parallel to \(u\). There is also a divergence equation
\[
 \operatorname{div}(a\nabla u_i)
   =-2\sum_j J^{ij}\cdot\nabla u_j. \tag{2}
\]
To justify the product rules in distributions, test (1) with \(u_i\varphi\), or \(a\varphi\), using uniformly bounded mollifications on the compact support of \(\varphi\) converging in \(W^{1,2}\) and almost everywhere. The right-hand side in (1) lies in \(L^1\), so dominated convergence applies. Explicitly, the divergence in (2) is \(-2u_i|\nabla u|^2+2\sum_j u_j\nabla u_j\cdot\nabla u_i\).

On every interior ball \(B_R\), the \(L^2\) divergence-free fields have stream functions \(v^{ij}\in W^{1,2}(B_R)\) with \(J^{ij}=\nabla^\perp v^{ij}\) and \(\|\nabla v^{ij}\|_2\le 2M\sqrt{E(B_R)}\). The ordinary zero-Dirichlet [Wente estimate, e.g. Laurain–Rivière (2014), Lemma 5](https://msp.org/apde/2014/7-1/apde-v7-n1-p.pdf#page=10) implies that the right-hand side of (2), as a functional on \(W^{1,2}_0(B_R)\) with the gradient norm, has norm at most \(C_M E(B_R)\). Here one applies Wente to the Laplace inverse of each Jacobian \(\nabla^\perp v^{ij}\cdot\nabla u_j\); no weighted version of Wente is assumed.

Let \(h_i\) be the scalar \(a\)-harmonic replacement with \(h_i-u_i\in W^{1,2}_0(B_R)\). Weighted energy minimization, \(1\le a\le 1+M^2\), gives \(E(h,B_R)\le C_M E(B_R)\). Test the difference equation with \(u_i-h_i\), using the \(W^{-1,2}\) bound just obtained and density. This gives
\[
 \|\nabla(u-h)\|_{L^2(B_R)}\le C_M E(B_R).
\]
De Giorgi–Nash interior Hölder regularity, Caccioppoli and Poincaré for the scalar coefficient \(a\) give constants \(C_M,\eta>0\) such that
\[
 E(h,B_{\theta R})\le C_M \theta^{2\eta} E(h,B_R)
 \qquad(0<\theta<1/4).
\]
Indeed the oscillation on \(B_{2\theta R}\) is at most \(C_M\theta^\eta(\fint_{B_R}|h-h_{B_R}|^2)^{1/2}\). Caccioppoli on that smaller ball has cost \((\theta R)^{-2}\) canceled by its area, and Poincaré gives \(\fint_{B_R}|h-h_{B_R}|^2\le C E(h,B_R)\) in dimension two. Thus
\[
 E(B_{\theta R})\le C_M\theta^{2\eta}E(B_R)+C_M E(B_R)^2 .
\]
Fix \(\theta\) sufficiently small, then take \(R\) small enough uniformly for all centers in each compact subdisk by absolute continuity of the integral, to make the right side at most \(E(B_R)/2\). Iteration and Morrey's lemma give a locally Hölder representative of \(u\).

For completeness, the Hölder solution bootstraps without an additional nonlinear regularity theorem. Let \(h^0\) now be the ordinary Laplace-harmonic replacement on \(B_R\). The maximum principle bounds \(\|u-h^0\|_\infty\) by \(C\operatorname{osc}_{B_R}u\). Testing (1) against \(u-h^0\) gives
\[
 \int_{B_R}|\nabla(u-h^0)|^2\le
 C(\operatorname{osc}_{B_R}u) E(B_R).
\]
Such bounded zero-trace tests are legitimate by bounded approximation in \(W^{1,2}_0\) and pointwise convergence, as before (truncate smooth zero-trace approximants and smooth the truncation if needed). Harmonic energy has the stronger decay \(E(h^0,B_{\theta R})\le C\theta^2 E(B_R)\). For any fixed \(1/2<\alpha<1\), first choose smaller fixed \(\theta\), then smaller radii so the Hölder oscillation is small, to get \(E(B_{\theta R})\le\theta^{2\alpha}E(B_R)\). In particular the absolute mass of the right-hand side of (1) on any local ball of radius \(r\) is \(O(r^{2\alpha})\), uniformly over local centers. The logarithmic Newton potential of a localized right-hand side has locally bounded gradient: bound the absolute kernel \(C/|x-y|\) by dyadic annuli and sum \(C\sum_{j\ge0}2^{-j(2\alpha-1)}\). The difference between \(u\) and this potential is harmonic on a smaller disk. Hence \(\nabla u\) is locally bounded. Local \(W^{2,p}\) estimates for the Laplacian, followed by Schauder estimates for the smooth nonlinearity, give smoothness.

If \(u\) is a bounded classical solution on a punctured disk with finite Dirichlet integral, the same result shows removability. First extend \(u\) and its weak equation across the puncture with logarithmic cutoffs supported away from it, tending to one and with gradients tending to zero in \(L^2\). The boundedness controls the cutoff error for the first derivative, the \(L^2\) gradient controls the cutoff error for the equation, and the absolute \(L^1\) right-hand side allows dominated convergence. The extension is thus a bounded \(W^{1,2}\) weak solution, and the interior theorem applies.
