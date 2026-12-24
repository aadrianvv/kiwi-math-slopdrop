# Every nonconstant smooth homogeneous phase has jointly sharp multiplier growth

Research manuscript. Independently checked internally; not externally refereed.

Independent alternative proof of the same theorem as the [earlier branch manuscript](PROOF.md). The spatial-shell test below differs from its angular-kernel proof; this is one result, not a separately ranked solve.

## 1. Exact conclusions and prior scope

Let \(n\ge2\), and let \(\Phi\in C^\infty(\mathbb R^n\setminus\{0\};\mathbb R)\) be nonconstant and homogeneous of degree zero. Define \(T_\lambda\) by the multiplier \(e^{i\lambda\Phi(\xi)}\). For \(p^*=\max\{p,p/(p-1)\}\),
\[
 \|T_\lambda\|_{L^p\to L^p}\asymp_{n,\Phi}
      (p^*-1)|\lambda|^{n|1/p-1/2|}
 \qquad(1<p<\infty,\quad \lambda\in\mathbb R,\quad |\lambda|\ge1).
 \tag{1}
\]
The constants are simultaneous in \(p,\lambda\). Also \(\|T_\lambda\|_{L^1\to L^{1,\infty}}\asymp_{n,\Phi}|\lambda|^{n/2}\). A constant phase gives a scalar multiple of the identity and is excluded.

This gives a negative answer to [Bulj, *Arch. Math.* 123 (2024), 75–86, closing Remark 1, PDF p. 8](https://arxiv.org/pdf/2308.10582#page=8), which asks whether any nonconstant degree-zero smooth phase in \(n\ge3\) can have zero liminf of the fixed-\(p\) normalized norm; it also gives the full higher-dimensional joint sharpness raised in Remark 2. Bulj's Theorems 2 and 3 include all Morse phases and all phases with a nondegenerate local extremum on the sphere for the time exponent with \(p\)-dependent constants. His Remark 2 already describes the all-phase joint conclusion in dimension two. [Bulj–Kovač, *Trans. AMS* 376 (2023), 4539–4567, Theorems 2(a), 2(b), 3](https://arxiv.org/pdf/2203.04035#page=4) give the universal upper bounds in (1) and at the weak endpoint, joint lower bounds for specific phases in even dimensions, and the exact two-dimensional Riesz-group result. [Stolyarov, arXiv:2203.04881, Proposition 1](https://arxiv.org/pdf/2203.04881) independently establishes fixed-\(p\) lower growth for a specific phase in each dimension by localized stationary phase. This is not a new solution of Maz'ya's fixed-\(p\) counterexample problem. Where the fixed-\(p\) lower bound was known, its \(p=3/2\) instance and Marcinkiewicz interpolation with the exact \(L^2\) norm already imply the weak-\((1,1)\) lower bound, so that endpoint is not an independent novelty for those phases. The [Riesz-specific pointwise kernel expansion](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/3354ebe13de0c252aa5e91e571d1fe92b492ba41/research/major-open-problems-2026-12-16/harmonic-analysis/riesz-group-joint-sharp-norms-all-dimensions.md) is not needed here.

## 2. An invertible Hessian occurs for every such phase

Write \(g=\nabla\Phi\) and \(H=Dg\). Homogeneity implies \(H(x)x=-g(x)\) and \(|g(x)|\le C/|x|\). Suppose for contradiction that the maximum rank is \(k<n\), and let \(O\) be its open locus. The rank is positive since \(\Phi\) is nonconstant on the connected punctured space and \(H(x)x=-g(x)\). There is \(x\in O\) with \(p=g(x)\ne0\): otherwise \(Dg=0\) on \(O\). Let \(K=\ker H(x)\), \(E=K^\perp\), and take nonzero \(v\in K\). The line \(x+tv\) misses the origin, since \(x\notin K\).

Here are the two elementary constant-rank facts controlling the entire line. They are the graph/Hessian form of the classical relative-nullity continuation mechanism (cf. [Ferus, *Michigan Math. J.* 18 (1971), 61–64](https://doi.org/10.1307/mmj/1029000589)); the argument below is internal and does not assume completeness of the punctured graph.

1. In a constant-rank chart, \(g\) takes values in a smooth local \(k\)-manifold \(S\) and is a submersion onto it. On any local fibre \(g^{-1}(p')\), the image of \(H\) is the fixed space \(T_{p'}S\); symmetry of \(H\) makes the kernel its fixed orthogonal complement. Hence each local connected fibre is an open piece of an affine plane parallel to that kernel (integrate its tangent vectors and use equal dimension). In particular, throughout the component \(J\) containing zero of \(\{t:x+tv\in O\}\), one has \(g(x+tv)=p\), \(\ker H(x+tv)=K\). Indeed these two conditions are open by the local affine description and closed relative to \(J\) by continuity and constant rank.
2. The inverse of \(H(x+tv)\) on \(E\) is an affine function of \(t\) on \(J\). To see this, fix the local target manifold \(S\) at \(x\), a smooth local section \(a(p')\) of \(g\) with \(a(p)=x\), and a smooth choice \(v(p')\in(T_{p'}S)^\perp\) with \(v(p)=v\) (project \(v\) onto that complement). For any fixed \(t\in J\), the whole compact segment from \(x\) to \(x+tv\) is in \(O\). For \(p'\) near \(p\), its perturbation \(a(p')+u v(p')\), \(u\) between \(0\) and \(t\), is also in \(O\). By fact 1, with the same open-and-closed argument along the perturbed segment, \(g(a(p')+t v(p'))=p'\). Differentiate at \(p'=p\), where \(T_pS=E\), and project away \(K\):
\[
 (H(x+tv)|_E)^{-1}
       =\pi_E\bigl(Da(p)+t\,Dv(p)\bigr)|_E .
 \tag{2}
\]
The chart at \(x\) is the same for all \(t\); only the permitted neighborhood of \(p\) can shrink when a fixed segment becomes longer.

If \(J\) had a finite endpoint, the line point there is not the origin. Continuity of \(H\) and (2) give an inverse on \(E\) at the endpoint, by taking limits in the matrix product identity, so its rank is still \(k\). Openness of \(O\) contradicts maximality of \(J\). Consequently the full line is regular and carries the same nonzero gradient \(p\), contrary to \(|g(x+tv)|\to0\). This proves that \(\det H\ne0\) somewhere. At any such point \(g\ne0\) as \(Hx=-g\). This argument uses no sign condition, Morse hypothesis, or finiteness of the critical set of the phase.

## 3. Spatial shell test: frequency selection without a multiplier-norm loss at \(p=1\)

It suffices to treat \(\lambda>0\) and \(p\le2\). Complex conjugation composed with the spatial reflection \(x\mapsto -x\) is an isometry on every \(L^p\) and intertwines \(T_\lambda,T_{-\lambda}\); adjoint duality then gives \(p>2\). Use ordinary Fourier phase \(e^{-ix\cdot\xi}\) and inverse factor \((2\pi)^{-n}\).

Take a sufficiently small frequency neighborhood \(U\) of an invertible-Hessian point \(\xi_0\) from §2. The map \(\xi\mapsto-\nabla\Phi(\xi)\) is a diffeomorphism on \(U\) onto its image, which contains \(y_0=-g(\xi_0)\ne0\). Choose a nonempty bounded open ball \(V\) compactly contained in that image so that \(0<\inf_{y\in V}|y|\le\sup_{y\in V}|y|<2\inf_{y\in V}|y|\). Let \(\xi(y)\) be the inverse, \(\psi(y)=\Phi(\xi(y))+y\cdot\xi(y)\), and fix \(a\ge0\), \(a\in C_c^\infty(V)\), not zero. Then \(\nabla_y\psi(y)=\xi(y)\). Choose \(\chi\in C_c^\infty(U)\) equal to one on a neighborhood of \(\{\xi(y):y\in\overline V\}\).

Fix one Schwartz function \(f\) with \(\widehat f\in C_c^\infty\) equal to one near zero, and choose \(D\ge1\) so that \(\widehat f(s\xi)=1\) for every \(0\le s\le1/D\) on \(\operatorname{supp}\chi\). For any \(R\ge D\lambda\) write \(s=\lambda/R\) and change frequency variables by this factor. By homogeneity,
\[
 T_\lambda f(Ry)=(2\pi)^{-n}s^n
         \int e^{i\lambda(\Phi(\xi)+y\cdot\xi)}\widehat f(s\xi)\,d\xi .
 \tag{3}
\]
Pair (3) in \(y\) against \(a(y)e^{-i\lambda\psi(y)}\), splitting the integrand into its \(\chi\) and \(1-\chi\) parts. On the first part \(\widehat f(s\xi)=1\), and uniform stationary phase in \(\xi\) applies because the unique stationary point in the patch is \(\xi(y)\), where the Hessian is nonsingular of constant signature \(\sigma\). After cancellation of the stationary phase \(e^{i\lambda\psi(y)}\), the leading integrated term before \((2\pi)^{-n}s^n\) is
\[
 (2\pi/\lambda)^{n/2}e^{i\pi\sigma/4}
       \int_V a(y)\,|\det H(\xi(y))|^{-1/2}\,dy,
\]
with error \(O(\lambda^{-n/2-1})\). The integral is strictly positive.

On the \(1-\chi\) part **integrate in \(y\) first**. Fubini is justified for every \(s>0\) by the compact frequency support of \(\widehat f(s\xi)\). For \(\xi\) in this part and \(y\in\operatorname{supp}a\), \(|\nabla_y(y\cdot\xi-\psi(y))|=|\xi-\xi(y)|\gtrsim 1+|\xi|\), since \(1-\chi\) is zero on a uniform neighborhood of the compact stationary frequency set. Repeated nonstationary integration by parts in \(y\) bounds the \(y\)-integral by \(C_N\lambda^{-N}(1+|\xi|)^{-N}\): the vector field \((\xi-\nabla\psi)/|\xi-\nabla\psi|^2\) and its needed \(y\)-derivatives are \(O_N((1+|\xi|)^{-1})\) on that compact support. Taking \(N>n+1\) and using \(|e^{i\lambda\Phi}|=1\), \(\sup|\widehat f|<\infty\), gives an error \(O_N(\lambda^{-N})\) before \((2\pi)^{-n}s^n\), uniformly even as \(R\to\infty\). Thus there exist \(c>0\) and \(\lambda_0\ge1\), independent of \(R,p\), with
\[
 \left|\int_V T_\lambda f(Ry)\,a(y)e^{-i\lambda\psi(y)}\,dy\right|
       \ge c\,s^n\lambda^{-n/2}
       =c\,\lambda^{n/2}R^{-n}
 \qquad(\lambda\ge\lambda_0,\ R\ge D\lambda).
 \tag{4}
\]
Unlike a zero-homogeneous frequency cutoff of the original operator, the bounded spatial test here incurs no additional factor in \(p\). It also prevents cancellations from all unrelated or degenerate stationary branches without any assumption on them.

## 4. Summing disjoint shells gives the joint lower bound

The test in (4) has uniformly bounded \(L^{p'}(V)\) for \(1<p\le2\). Hölder and change of variables imply
\[
 \int_{RV}|T_\lambda f|^p\ge c_1^p\,\lambda^{np/2} R^{-n(p-1)}.
\]
The sets \(2^jD\lambda V\), \(j=0,1,\ldots\), are disjoint by choice of \(V\). Sum the geometric series and use \(\sup_{1\le p\le2}\|f\|_p<\infty\) to obtain
\[
 \|T_\lambda\|_{p\to p}\gtrsim_{n,\Phi}
 \lambda^{n(1/p-1/2)}(1-2^{-n(p-1)})^{-1/p}
 \gtrsim_{n,\Phi}\lambda^{n(1/p-1/2)}(p-1)^{-1}.
\]
The uniform comparison uses \(1-2^{-n(p-1)}\le n\log 2\,(p-1)\) and the positive infimum of \((p-1)^{1-1/p}\) for \(1<p\le2\). For the weak lower bound at large \(\lambda\), the same test at \(R=D\lambda\) gives \(\|T_\lambda f(R\,\cdot)\|_{L^1(V)}\gtrsim\lambda^{-n/2}\); unitarity bounds the \(L^2(V)\) norm by \(R^{-n/2}\|f\|_2\). Discarding values below a sufficiently small fixed multiple of \(\lambda^{-n/2}\), at least half the \(L^1\) lower bound remains. Cauchy–Schwarz then forces that superlevel set to have \(y\)-measure bounded below independently of \(\lambda\). Scaling to \(x=Ry\) proves the weak lower bound. Alternatively, interpolate the weak norm with the \(L^2\) isometry and use the \(p=3/2\) case of (1).

For \(1\le\lambda\le\lambda_0\), the angular kernel of \(T_\lambda\) is uniformly \(C^1\) and depends continuously on \(\lambda\): apply a dyadic annular partition to the smooth degree-zero multiplier, and sum its inverse Fourier series away from the spatial origin using the geometric small-scale bound and uniform Schwartz decay of each rescaled annular inverse. Its homogeneity is degree \(-n\). The angular kernel is never identically zero: otherwise the distribution kernel is supported at zero, hence its bounded polynomial multiplier is constant, which contradicts nonconstancy and continuity of \(\Phi\) on the connected sphere for nonzero \(\lambda\). The angular maximum therefore has a positive minimum on this compact time interval, and the uniform gradient gives a cap of uniformly positive area at each \(\lambda\). Testing on a fixed nonnegative smooth unit-ball bump of integral one preserves half that pointwise tail lower bound \(c r^{-n}\) on a slightly smaller cap beyond one fixed radius: the pointwise kernel error is at most \(C r^{-n-1}\) by the uniform gradient. Integration over the cap tail gives the lower bound \(c(p-1)^{-1}\) uniformly in \(1<p\le2\), and one fixed shell gives the weak lower bound. Since time lies in a fixed compact interval, the time powers in (1) are absorbed in the constants. This completes the lower inequalities; Bulj–Kovač's Theorem 2(a) supplies the matching upper inequalities.
