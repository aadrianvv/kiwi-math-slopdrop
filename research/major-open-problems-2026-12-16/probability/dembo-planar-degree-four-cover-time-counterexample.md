# A degree-four planar cover-time counterexample with an exact limit

**Theorem.** For every fixed integer \(b\ge 0\) there is an explicit sequence of finite connected simple planar graphs \(G_{n,b}\) of maximum degree exactly four, with \(|V(G_{n,b})|\to\infty\), such that
\[
 \lim_{n\to\infty}
 \frac{t_{\rm cov}(G_{n,b})}{|V(G_{n,b})|(\log |V(G_{n,b})|)^2}
 =\frac{b+3}{b+2}\,\frac{\sqrt2}{2\pi}.                                      \tag{1}
\]
The walk here is the discrete-time simple random walk and \(t_{\rm cov}\) is the worst-start expected time to visit all vertices. In particular with one leaf per subdivided edge (\(b=1\)), the limit is \(2\sqrt2/(3\pi)<1/\pi\). This gives a negative answer to degree-four [Dembo, Saint-Flour 2003 lectures, Open Problem 2, printed p.9](https://nzdr.ru/data/media/biblio/kolxoz/M/Mln/Dembo%20A.%2C%20Funaki%20T.%20Lectures%20on%20Probability%20Theory%20and%20Statistics.%20Ecole%20d%23Ete%20de%20Probabilites%20de%20Saint-Flour%20XXXIII%20-%202003%20%28LNM1869%2C%20Springer%2C%202005%29%28ISBN%203540260692%29%28288s%29_Mln_.pdf#page=17) and [Dembo, ICM 2006, Open Problem 4.1, printed p.547](https://www.mathunion.org/fileadmin/ICM/Proceedings/ICM2006.3/ICM2006.3.ocr.pdf#page=557). The conjecture already appears in [Dembo–Peres–Rosen–Zeitouni, July 2001 arXiv v1, §9 item 2, p.28](https://arxiv.org/pdf/math/0107191v1#page=28) and [published 2004 §9 item 3, p.462](https://annals.math.princeton.edu/wp-content/uploads/annals-v160-n2-p02.pdf#page=30), in a broader conjecture for several maximum degrees. We do not determine the true infimum over planar graphs.

## 1. Simple planar construction and its Gaussian trace

Start from the square lattice torus \(T_n=(\mathbb Z/(2n))^2\), for \(n\ge 4\), and quotient the grid by the involution \(v\mapsto-v\). Its quotient surface is the double of a square. Explicitly choose the representative with first coordinate in \([0,n]\); on each of the two ends of this cylinder, the second coordinate is identified with its negative. Cutting the cylinder at second coordinates \(0,n\) gives two copies of \([0,n]^2\) glued along their entire boundaries (reflect the second-coordinate parametrization in one copy). This surface is a sphere, and the graph is embedded in it.

The four fixed vertices are \(F=\{0,n\}^2\). There is no quotient loop, because identifying \(v\) with \(v+e\) for a unit coordinate step \(e\) would give \(2v=-e\bmod 2n\), impossible by parity. Two different neighbors \(v+e,v+f\) can be identified only if \(2v=-e-f\bmod 2n\). Perpendicular \(e,f\) are impossible by parity; opposite \(e,f\) give exactly the fixed vertices, where the corresponding incident edges themselves are paired. Consequently the graph is simple, the four fixed points have degree two, and every other vertex has degree four. Each edge has precisely two lifts: a fixed unoriented edge would have either two adjacent fixed endpoints (impossible) or exchanged endpoints (a loop). The quotient has \(2n^2+2\) vertices and \(2n^2\) edges in each coordinate direction.

Subdivide each horizontal edge with one new vertex, and from each such vertex hang a pendant path of length \(b\) (no path when \(b=0\)). The edges remain unit-weighted; the embedding extends and the maximum degree remains four. If \(N=|V(G_{n,b})|\), then
\[
 N=2(b+2)n^2+2,\qquad |E(G_{n,b})|=2(b+3)n^2.                              \tag{2}
\]
Pin the graph Gaussian free field at the orbit of \(o=(0,0)\), using the conductance normalization in which the variance of a difference is the effective resistance. The restriction to original vertices is the pinned field of the quotient with horizontal conductance \(c_1=1/2\) and vertical conductance \(c_2=1\). This is series reduction and removal of pendant branches, or follows by Gaussian integration of their energy. Conditional on the original endpoints, the subdivision value is their arithmetic mean plus an independent \(N(0,1/2)\), and successive vertices on its pendant path add independent \(N(0,1)\) increments. For fixed \(b\) the conditioned noise at any new vertex has variance at most \(b+1/2\), with a law independent of the endpoints. Therefore the expected maximum of the whole graph differs from that on the original vertices by between \(0\) and \(O_b(\sqrt{\log n})\): use the endpoint maximum plus the maximum of \(O_b(n^2)\) centered Gaussian noises.

Use the same conductances on \(T_n\), and let \(\xi\) be its mean-zero conductance GFF, of covariance \(G_n(v-w)=(-L)^\dagger(v,w)\), where \(L f(v)=\sum_{w\sim v}c_{vw}(f(w)-f(v))\) acts relative to counting measure. Then the quotient pinned field is
\[
 \eta_{[v]}=\zeta_v-\zeta_o,\qquad
 \zeta_v=\frac{\xi_v+\xi_{-v}}{\sqrt2},\qquad
 \operatorname{Cov}(\zeta_v,\zeta_w)=G_n(v-w)+G_n(v+w).                      \tag{3}
\]
Indeed orthogonal projection onto the even subspace commutes with the torus Laplacian. Multiplying the projected field by \(\sqrt2\) divides its energy exponent by two; this compensates exactly for the two lifts of every quotient edge. The resulting density is that of the quotient GFF in the section of zero orbit-weighted sum. Subtracting \(\zeta_o\) is a linear constant-Jacobian change to the pinned section and preserves energy. It also leaves the expected maximum unchanged because \(\mathbb E\zeta_o=0\).

## 2. Uniform anisotropic torus Green asymptotics

For any two fixed positive coordinate conductances, put \(g=(2\pi\sqrt{c_1c_2})^{-1}\). If \(|w|_T\) is Euclidean distance of the closest lattice representative to zero, then uniformly in \(w\)
\[
 G_n(w)=g\log\frac{n}{1+|w|_T}+O(1).                                       \tag{4}
\]
Here is a direct normalization and uniformity proof. The one-coordinate infinite-lattice continuous-time kernel of jump rate \(c\) in each direction is
\[
 q^{c}_t(k)=(2\pi)^{-1}\int_{-\pi}^{\pi} e^{-2ct(1-\cos s)-iks}\,ds .
\]
For \(t\ge1\), uniformly in \(k\), comparison in the integrand with the Fourier Gaussian gives
\[
 q^{c}_t(k)= \frac{e^{-k^2/(4ct)}}{\sqrt{4\pi ct}}+O(t^{-3/2}).
\]
In fact the integrand difference near zero is bounded by \(Ct|s|^4e^{-c' ts^2}\), and the rest of the two integrals is exponentially small. The elementary off-diagonal bound
\[
 q^{c}_t(k)\le C(1+t)^{-1/2}
 \exp[-c'\min\{k^2/(1+t),|k|\}]
\]
holds for all \(t\ge0\). Split the two half-time convolutions according to whether the first or the second displacement has magnitude at least \(|k|/2\); bound the other kernel by the Fourier diagonal bound and the displacement tail by Chernoff with parameter a sufficiently small constant times \(\min\{|k|/(1+t),1\}\). The exponential moment is \(\exp(2ct(\cosh u-1))\) at time \(t\).

The two-coordinate infinite kernel is the product. For \(w\in[-n,n]^2\), the nonprincipal lifts \(w+2nz\), \(z\ne0\), have maximum coordinate magnitude at least \(n|z|_\infty\). For \(0\le t\le n^2\) their sum is bounded by
\[
 \frac{C}{1+t}\exp[-c'\min\{n^2/(1+t),n\}].
\]
This follows by summing \(O(j)\) lifts with \(|z|_\infty=j\), each with exponent bounded above by \(-c'j\min\{n^2/(1+t),n\}\). Its time integral is bounded: use \(t+1\le n\) first, then substitute \(u=n^2/(t+1)\). For \(t\ge n^2\), the mean-zero torus kernel has absolute value at most \(Cn^{-2}e^{-c't/n^2}\), by the Fourier eigenvalues \(4\sum_i c_i\sin^2(\pi k_i/(2n))\ge c'|k|^2/n^2\) for closest centered frequencies. Thus integrating the torus kernel minus its stationary term, the principal-lift approximation and the time tails give
\[
 G_n(w)=\int_1^{n^2}\frac{g}{2t}
 e^{-(w_1^2/(4c_1)+w_2^2/(4c_2))/t}\,dt+O(1).
\]
When \(1\le |w|\le n\), split the integral at \(|w|^2\): the lower part is bounded by substitution and, on the upper part, replacing the exponential by \(1\) costs \(O(|w|^2\int_{|w|^2}^\infty t^{-2}dt)=O(1)\). When \(|w|\ge n\), both the integral and the putative logarithmic term are bounded; \(w=0\) is immediate. This proves (4).

## 3. Exact leading expected Gaussian maximum

For \(c_1=1/2,c_2=1\), henceforth \(g=\sqrt2/(2\pi)\). Equation (3) gives variance \(G_n(0)+G_n(2v)\). We have \(|2v|_T=2d_T(v,F)\), where \(d_T\) is Euclidean torus distance. For a fixed integer \(m\), let \(\epsilon=1/m\). On a band
\[
 n^\alpha\le 1+d_T(v,F)\le n^{\alpha+\epsilon}
 \quad(\alpha=0,\epsilon,\ldots,1-\epsilon),
\]
there are at most \(C n^{2(\alpha+\epsilon)}\) vertices and their variances are at most \(g(2-\alpha)\log n+C\), by (4). These bands cover the torus for all sufficiently large \(n\). Since \((\alpha+\epsilon)(2-\alpha)\le1+2\epsilon\), the Gaussian tail union bound shows, for any fixed \(\delta>0\) and sufficiently small fixed \(\epsilon\), that \(\Pr(\max_v\zeta_v>(2\sqrt g+\delta)\log n)=O(n^{-c_\delta})\) for some \(c_\delta>0\). Also \(\mathbb E[(\max_v\zeta_v)_+^2]=O((\log n)^2)\) by the same union bound using just \(O(n^2)\) sites and variance \(O(\log n)\). Therefore \(\limsup\mathbb E\max\zeta_v/\log n\le2\sqrt g\). This treatment of the four fixed-point neighborhoods is needed: the diagonal variance at each corner is twice the bulk logarithmic variance.

For the matching lower, take a fixed macroscopic square \(A_n\) of side \(n/4+O(1)\) with both coordinates between \(n/4\) and \(n/2\). For \(v,w\in A_n\), \(|v+w|_T\ge cn\), so by (3)–(4) the covariance of \(\zeta\) there differs by \(O(1)\), uniformly in all pairs, from the covariance of \(\sqrt{g/g_0}\,\xi^0\) on the same square, where \(\xi^0\) is the mean-zero isotropic torus GFF and \(g_0=1/(2\pi)\). Adding independent centered Gaussians of sufficiently large fixed variance to \(\zeta\) dominates the increment variances of the reference field. Sudakov–Fernique and the bound on the maximum of those independent noises yield
\[
 \mathbb E\max_{A_n}\zeta\ \ge\
 \sqrt{g/g_0}\,\mathbb E\max_{A_n}\xi^0-O(\sqrt{\log n}).                    \tag{5}
\]
Only a bounded number of translates of \(A_n\) cover \(T_n\). The expectation of the maximum on each is the same by translation invariance, and each maximum has an upper Gaussian concentration tail with variance proxy \(\max_v\operatorname{Var}(\xi^0_v)=O(\log n)\). A finite union and integration therefore bound the full expected torus maximum by the patch expected maximum plus \(O(\sqrt{\log n})\).

For completeness, the full isotropic expected maximum is \((2\sqrt{g_0}+o(1))\log n\), using [DPRZ, Theorem 1.1, p.434](https://annals.math.princeton.edu/wp-content/uploads/annals-v160-n2-p02.pdf#page=2) and [Ding, Theorem 1.1](https://arxiv.org/pdf/1103.4402#page=2). The first gives the discrete torus cover limit \(4(2n\log(2n))^2/\pi\) in probability at its leading scale. It also yields the expected limit: a deterministic time block of a sufficiently large constant times \(n^2\log^2n\) covers with probability at least \(1/2\) for all large \(n\), uniformly over starts by transitivity, so the Markov property gives geometric tails over such blocks and uniform integrability. By (4) and the resistance–commute identity its largest expected hitting time is \(O(n^2\log n)\), so Ding applies, with \(2(2n)^2\) edges; pinning does not change the expected maximum. This gives the stated isotropic coefficient. Equation (5), the preceding upper bound and §1 now give
\[
 \mathbb E\max_{x\in V(G_{n,b})}\eta_x
 =(2\sqrt g+o(1))\log n.                                                    \tag{6}
\]

## 4. Transfer to actual expected cover and priority

All variance differences on \(G_{n,b}\) are \(O_b(\log n)\), as seen from (3)–(4) and the conditional Gaussian construction in §1 (subtracting the common pinned value does not affect a difference). Thus the resistance–commute identity gives \(t_{\rm hit}=O_b(N\log n)\). The lower cover estimate \(t_{\rm cov}\gtrsim N(\log N)^2\) follows either from [Jonasson–Schramm, Theorem 1.1](https://arxiv.org/pdf/math/0002034#page=2) or from [Ding–Lee–Peres, Theorem 1.1](https://annals.math.princeton.edu/2012/175-3/p08) and (6). In particular the hypothesis of Ding's sharp bounded-degree transfer holds. In discrete time it gives \(t_{\rm cov}=(1+o(1))|E|(\mathbb E\max \eta)^2\). Inserting (2), (6), and \(\log N\sim 2\log n\) proves (1).

The idea behind the violation is that the local pendant vertices reduce the ratio of edges to vertices but contribute no series conductance and only a bounded-variance local fluctuation to the free field. Both subdivision and decoration are part of the unweighted planar graph; neither a weighted trace nor a torus is offered as the counterexample. Worst starting point is enough, and hence the same upper counterexample also works if a fixed or a stationary start is intended (indeed maximal differences between starting expectations are \(O(t_{\rm hit})\)).

[Jonasson–Schramm (2000)](https://arxiv.org/abs/math/0002034) proved only positive bounds depending on the degree. [Mendonça (2011)](https://arxiv.org/pdf/1106.4227#page=1) gave numerical evidence against the broader degree-dependent formula via the honeycomb toroidal lattice (\(d=3\)); the square case was reported borderline/compatible, and no maximum-degree-four planar counterexample is given there. The July 2001 arXiv and 2004 journal §9 formulations already conjecture the degree-four constant; Dembo's individually posed later versions quoted above make expectation explicit. These sources and targeted searches for a degree-four decorated planar counterexample reveal no exact earlier theorem, but that is not a comprehensive or external novelty certification. Formula (1) does not identify the optimal planar constant or give an assertion about the regular planar subclass.
