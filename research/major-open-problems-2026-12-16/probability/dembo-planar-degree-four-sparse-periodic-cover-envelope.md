# Sparse periodic decorations lower Dembo's degree-four upper envelope to \(1/(2\pi)\)

**Theorem.** For every fixed odd positive integer \(L\) and fixed integer \(b\ge0\), there are connected simple planar graphs of maximum degree exactly four with
\[
  \frac{t_{\rm cov}}{|V|(\log |V|)^2}
  \longrightarrow
  \frac{2L+b+1}{L+b+1}\,
  \frac{\sqrt{1+1/L}}{2\pi}.                                                \tag{1}
\]
Here \(t_{\rm cov}\) is the worst-start expected discrete simple random walk cover time. Thus the liminf over the full degree-four planar class in [Dembo's Open Problem 4.1](https://www.mathunion.org/fileadmin/ICM/Proceedings/ICM2006.3/ICM2006.3.ocr.pdf#page=557) is at most \(1/(2\pi)\). This is an upper bound, not an optimality claim. It is an exact spread-out version of the fixed-decoration witness; \(L=1\) gives its limit formula.

## Construction and counts

Take the \(2n\) square torus with \(n\to\infty\) through multiples of \(L\). The horizontal edges between columns \(i,i+1\) with \(i=(L-1)/2\bmod L\) form a class preserved by the inversion \(v\mapsto-v\), since the index becomes \(-i-1\). Take the same simple planar pillow quotient as in [the main degree-four note](dembo-planar-degree-four-cover-time-counterexample.md), subdivide just the edges in this class, and hang a pendant path of fixed length \(b\) from each subdivision. The counts (all quotient edge orbits have size two) are
\[
 N=2n^2+2+(b+1)2n^2/L,\qquad
 |E|=4n^2+(b+1)2n^2/L.
\]
The graph is simple, planar and of maximum degree four exactly. Its weighted Gaussian trace on old sites is the quotient of the torus with vertical conductance one and horizontal conductances \(c_i\) of period \(L\), equal to \(1/2\) on the subdivided column class and one elsewhere.

## Uniform periodic Green coefficient

For the unquotiented torus just described, the mean-zero GFF covariance is
\[
 G_n(v,w)=g_L\log\frac{n}{1+d_T(v,w)}+O_L(1),\qquad
 g_L=\frac{\sqrt{1+1/L}}{2\pi},                                            \tag{2}
\]
uniformly in both sites, with Euclidean torus distance \(d_T\). We give details, since the nontransitive periodic diagonal cannot simply be replaced by the homogeneous diagonal.

Use horizontal cell and residue coordinates \(x=Lk+a\), \(0\le a<L\), and retain the vertical coordinate \(y\). Fourier transform in \(k,y\) on the rectangular torus of periods \(2n/L,2n\), with variables \(\theta,\psi\). In Fourier block \((\theta,\psi)\) the Laplacian is \(B(\theta)+2(1-\cos\psi)I\), where the positive horizontal Hermitian matrix is specified by the quadratic form
\[
 z^*B(\theta)z
 =\sum_{a=0}^{L-2} c_a|z_{a+1}-z_a|^2
   +c_{L-1}|e^{i\theta}z_0-z_{L-1}|^2 .
\]
This includes \(L=1\) with its one wrap bond. At \(\theta=0\) the zero eigenvalue is simple, with unit eigenvector with all entries \(L^{-1/2}\). The form is positive definite at each \(\theta\ne0\bmod2\pi\), since any zero-energy vector would be constant along the chain and also agree with its phase rotation at the wrap. Hence the only small band is the simple eigenvalue \(\lambda_0(\theta)\) near zero; its spectral projection has entries \(L^{-1}+O_L(|\theta|)\). These statements also follow directly by the Riesz spectral projection on a small fixed circle around the simple zero, and this yields an analytic eigenvalue and a differentiable normalized eigenvector there.

Put \(s=\sum_{a=0}^{L-1} c_a^{-1}=L+1\). The quadratic coefficient of \(\lambda_0\) is \(q=(Ls)^{-1}\). In fact a differentiable normalized eigenvector can be written \(z_a=L^{-1/2}(1+\theta w_a+O_L(\theta^2))\). The first-order complex differences in the form are \(w_{a+1}-w_a\), except at the wrap the difference is \(w_0+i-w_{L-1}\). Their sum is \(i\); therefore the squared weighted norm of the differences is at least \(1/s\) by Cauchy–Schwarz. This gives the quadratic lower coefficient \(1/(Ls)\). Conversely take first-order differences \(i c_a^{-1}/s\) (summing to \(i\)), by choosing the \(w_a\) successively and satisfying the wrap; these differences give the matching Rayleigh quotient, and normalizing the trial vector does not alter its leading coefficient. Since \(B(-\theta)=\overline{B(\theta)}\), \(\lambda_0\) is even, so \(\lambda_0(\theta)=q\theta^2+O_L(\theta^4)\).

The low-eigenvalue part of the block Green multiplier thus differs entrywise from
\[
 \frac{1/L}{2q(1-\cos\theta)+2(1-\cos\psi)}
\]
by \(O_L(1+|(\theta,\psi)|^{-1})\) when the frequency is small and nonzero: the spectral projection error contributes \(O_L(|\theta|/(\theta^2+\psi^2))\), and the eigenvalue error contributes \(O_L(\theta^4/(\theta^2+\psi^2)^2)\). The higher spectrum has bounded inverse there, and away from zero the whole inverse is bounded by compactness, including possible intersections of nonzero bands. The pseudoinverse at zero only leaves a bounded multiplier on the orthogonal complement of the constant vector. The normalized sum of the comparison errors is \(O_L(1)\); the rectangular frequency grid has bounded aspect at fixed \(L\), and the shell \(j/n\le|(\theta,\psi)|<(j+1)/n\) contains \(O_L(j+1)\) points, sufficient for summability of the \(1/|\cdot|\) singularity in two dimensions.

The reference multiplier is \(1/L\) times the centered scalar Green multiplier for cell conductances \(q,1\). Its uniform logarithmic coefficient is \(1/(2\pi L\sqrt q)\), by the scalar torus estimate in [the degree-four note](dembo-planar-degree-four-cover-time-counterexample.md) and [the degree-three/six note](dembo-peres-rosen-zeitouni-planar-cover-constants-all-posed-degrees.md) (its heat-kernel proof applies without change to periods with fixed bounded aspect; the time split remains \(n^2\)). Distances measured in the cell quotient and original torus, after adding 1, differ by bounded factors depending on \(L\), since \(x=Lk+a\). The logarithms therefore differ only by \(O_L(1)\). This proves (2) with the stated coefficient.

## Cover transfer and the order of limits

The inversion commutes with the periodic Laplacian. Passing to the even sector and multiplying by \(\sqrt2\) gives the weighted quotient field up to the pinned common value, precisely as in the main degree-four proof. Now its covariance is \(G_n(v,w)+G_n(v,-w)\); the image term is correctly located by (2), and the near-corner variance bands and macroscopic-patch comparison give the same leading expected maximum \(2\sqrt{g_L}\log n\). Conditional Gaussian noises on the new vertices change the expected maximum by at most \(O_{L,b}(\sqrt{\log n})\), and maximal resistance is \(O_{L,b}(\log n)\). Consequently Ding's bounded-degree transfer (its small-hitting hypothesis follows from the resistance bound and the Ding–Lee–Peres lower bound) gives \(t_{\rm cov}=(1+o(1))|E|\,4g_L(\log n)^2\). The ratio of edges to vertices gives (1).

For each fixed odd \(L\), take the infimum of (1)'s constants over fixed \(b\) to get the upper bound \(g_L\) on the class liminf. Only then take \(L\to\infty\); no triangular-array uniformity is being asserted. The resulting bound is \(1/(2\pi)\). We have not proved any matching lower bound or result restricted to all vertices having degree four. No exact earlier sparse-decoration upper construction was found in the priority searches for the main degree-four conjecture.
