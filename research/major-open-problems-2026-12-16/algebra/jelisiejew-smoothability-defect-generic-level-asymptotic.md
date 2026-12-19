# Sharp smoothability defect for generic homogeneous level schemes

Research companion, 19 December 2026 UTC, to the quadratic-family answer to [Jelisiejew's Problem XXXV](https://arxiv.org/pdf/2307.08777v2#page=14). The problem asks how much longer a containing smoothable finite scheme may have to be. This note treats generic homogeneous **level** schemes in any fixed socle degree at least three, including generic Gorenstein schemes. It concerns containment of the indicated embedded local scheme, not merely the existence of some smoothable scheme pairing to a single homogeneous polynomial.

Fix \(e\ge3\), work over \(\mathbb C\), and let \(1\le s=s(n)=o(n)\). Put \(S=\mathbb C[x_1,\ldots,x_n]\), \(N_j=\dim S_j=\binom{n+j-1}{j}\) and \(T=N_e\). Let \(W\) be a general \(s\)-plane in \(S_e^*\). Extend its functionals to \(S\) by setting them zero on the other degrees and let
\[
 I_W=\{p\in S:\ F(pq)=0\ \text{for all }F\in W,\ q\in S\},\qquad
 \Gamma_W=\operatorname{Spec}S/I_W .
\]
This is the homogeneous level scheme of inverse-system space \(W\), with socle degree \(e\) and type \(s\). Write \(b_{\min}(\Gamma_W)\) for the least length of a smoothable finite scheme in \(\mathbb A^n\) containing it, \(d=\deg\Gamma_W\), and \(\delta=b_{\min}-d\). Then
\[
 \left\lceil\frac{sT}{n+s}\right\rceil
 \ \le\ b_{\min}(\Gamma_W)\ \le\ s\left\lceil\frac{T}{n}\right\rceil+O_e(s n^{e-2}),
 \qquad
 \delta\sim b_{\min}(\Gamma_W)\sim\frac{s}{e!}n^{e-1}.                       \tag{1}
\]
The lower bound holds for every \(1\le s\le T\) on a nonempty Zariski open and does not require characteristic zero. The matching asymptotic is only asserted for fixed \(e\ge3\), \(s=o(n)\), over \(\mathbb C\).

## 1. Compressed length and incidence lower bound

The classical compressed profile is \(h_j=\min(N_j,sN_{e-j})\) for \(0\le j\le e\) (see [Iarrobino 1984, §3.4](https://doi.org/10.1090/S0002-9947-1984-0748843-4)). To recall why it holds, the map \(S_j\to(S_{e-j}^*)^s\) uses the pairings \((p,q)\mapsto F_a(pq)\) for an ordered basis \(F_a\) of \(W\). For any fixed \(j\), choose \(R=\min(N_j,sN_{e-j})\) general points of \(\mathbb A^n\) and split them into \(s\) blocks of size at most \(N_{e-j}\). For this rank witness let each \(F_a\) be the sum of the degree-\(e\) evaluations at the points in its block. Degree-\(j\) evaluations onto all \(R\) coordinates are surjective, and the degree-\((e-j)\) evaluations in each block are independent, since the nondegenerate Veronese spans its entire degree-dual space. The pairing map factors through these two maps and has rank \(R\). Openness, and intersection with the locus of independent \(F_a\), gives all the ranks simultaneously. The socle is concentrated in degree \(e\): a nonzero class of lower homogeneous degree has a nonzero pairing with a positive-degree monomial, and so is not annihilated by all \(x_i\).

For the lower bound fix a cover of length \(b\) with ideal \(J\). Containment means \(J\subset I_W\). Since \(J\) is an ideal, this is equivalent to \(F(J)=0\) for every \(F\in W\): test also on all products \(pq\). Thus \(W\) lies in the intersection of \(S_e^*\) with the \(b\)-dimensional dual \((S/J)^*\) pulled back to \(S^*\). That fiber of possibilities for \(W\) has dimension at most \(s(b-s)\), and is empty if the intersection has dimension less than \(s\). Length-\(b\) smoothable covers have dimension at most \(nb\), the dimension of their component. To realize the incidence by finite-dimensional vector spaces, it suffices to use punctual covers at zero: the component there of any smoothable cover is smoothable by lifting special-fiber idempotents over a complete smoothing DVR and retaining its summand. All such punctual ideals contain \((x_1,\ldots,x_n)^b\), so use the universal algebra map on \(S_{\le\max(e,b)}\), stratify by the intersection rank, and take its relative Grassmannians. The image dimension is at most \(nb+s(b-s)\). The Grassmannian of \(W\)'s has dimension \(s(T-s)\). Exclude the finitely many lengths with \((n+s)b<sT\); the union of their closures is proper. This proves the lower bound.

## 2. Turning separate homogeneous decompositions into one local smoothable cover

For \(v\in\mathbb C^n\) denote by \(D_j(v)\in S_j^*\) the exact evaluation \(g\mapsto g(v)\) on homogeneous degree \(j\). In the ordinary differential apolar convention \(\langle x^\alpha,y^\beta\rangle=\alpha!\,\mathbf 1_{\alpha=\beta}\), this is \((\sum_i v_i y_i)^j/j!\); equivalently it is \(\sum_{|\alpha|=j}v^\alpha y^{[\alpha]}\) in divided powers. Thus the usual Veronese decompositions are precisely sums of scalar multiples of these \(D_j(v)\).

Set \(r=\lceil T/n\rceil\). By [Alexander–Hirschowitz 1995, in the secant formulation of Brambilla–Ottaviani Theorems 1.1–1.2](https://arxiv.org/pdf/math/0701409#page=2), a general \(F\in S_e^*\) is a sum \(\sum_{i=1}^{r} c_i D_e(v_i)\) for all sufficiently large \(n\). In the theorem's projective convention, apart from quadrics, only \((\dim\mathbb P,e,r)=(2,4,5),(3,4,9),(4,3,7),(4,4,14)\) are exceptions; none affects the regime here. The locus of actual such sums contains an open set by constructibility, not merely by density of limiting sums. A general \(W\) has an ordered basis \(F_1,\ldots,F_s\) in that open set because the independent-tuples-to-Grassmannian map is a locally trivial \(\mathrm{GL}_s\)-bundle and hence open.

For one such expression, consider \(\sum_i c_i\operatorname{ev}_{uv_i}\), on the polynomial ring over \(\mathbb C[[u]]\); its degree-\(j\) moment before the factor \(u^j\) is \(G_j=\sum_i c_iD_j(v_i)\). We will cancel each \(G_j\) for \(j<e\), without changing the others or \(G_e=F\). Any \(G_j\) is a linear combination of \(O_e(n^{j-1})\) evaluations of degree \(j\) for \(j\ge2\). For \(j=2\) use diagonalization of a symmetric quadratic form. For \(j\ge3\), Alexander–Hirschowitz supplies the generic bound; twice it is an upper bound for **every** form because a nonempty open set of actual generic-size sums and its reflection through any given form intersect in the irreducible affine space. Degrees one and zero use at most one direction each, chosen nonzero even in degree zero.

For every term \(cD_j(w)\) in a correction with \(w\ne0\), choose \(e+1\) distinct nonzero scalars \(t_0,\ldots,t_e\) and the unique weights satisfying
\[
             \sum_{\ell=0}^e \lambda_\ell t_\ell^a
                         = c\,\mathbf 1_{a=j}\qquad(0\le a\le e).
\]
The combination \(\sum_\ell\lambda_\ell\operatorname{ev}_{ut_\ell w}\) contributes exactly \(u^j cD_j(w)\) through degree \(e\) and no other moment there. Taking the corrections with the negative coefficients of \(G_j\), the full combination, divided by \(u^e\), takes integral values and has limiting functional exactly \(F\), zero on all other degrees. The count of correction points is \(O_e(n^{e-2})\) for one \(F\). Repeat for all \(s\) basis vectors. All unscaled points may be taken distinct: individually rescale the initial directions \(v_i\), changing \(c_i\) by the inverse \(e\)-th power of that rescaling before constructing the corrections, and choose each new scalar sample away from the finite set of already used points on its line. This gives one cloud of size at most \(s r+O_e(s n^{e-2})\).

Take the image \(\mathcal A\) of \(\mathbb C[[u]][x_1,\ldots,x_n]\) under evaluation at all these scaled points in the product of \(\mathbb C[[u]]\)'s. It is finite free over the DVR, with generic rank the full number of points by distinctness. It is a flat embedded smoothing, supported at zero in the special fiber: each coordinate satisfies the monic product of its linear coordinate factors, which specializes to a power of that coordinate. The divided evaluation combinations take integral values on \(\mathcal A\), since their polynomial numerators vanish in degrees below \(e\), so descend to special-fiber duals. They give each \(F_a\) in that dual. By the ideal test of §1, the special scheme contains \(\Gamma_W\). This proves the upper bound in (1).

## 3. Equivalent scales in the actual length

When \(e=2k+1\), eventually \(d=(s+1)\binom{n+k}{k}\) because \(s=o(n)\); when \(e=2k\), eventually \(d=N_k+(s+1)\binom{n+k-1}{k-1}\sim n^k/k!\). In both cases \(d=o(s n^{e-1})\), so (1) gives
\[
 \delta \sim
 \begin{cases}
  \dfrac{s(k!)^2}{(s+1)^2(2k+1)!}\,d^2, & e=2k+1,\\[6pt]
  \dfrac{s(k!)^{\,2-1/k}}{(2k)!}\,d^{\,2-1/k}, & e=2k .
 \end{cases}
\]
In particular a general homogeneous Gorenstein cubic, \(s=1,e=3\), has \(\delta=d^2/24+O(d)\). This is a geometric scheme-containment statement about the fixed-degree families above. It does not assert a global bound for arbitrary finite schemes.
