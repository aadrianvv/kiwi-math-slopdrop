# A logarithmic enhancement for the small minimum of sheet line local times
Research companion to the exact power-exponent theorem; no matching logarithmic upper bound is claimed. In the notation of that theorem, for every fixed \(k\ge1\),
\[
 \Pr\{\inf_{\mathbf s\in[1,2]^k}L_1^0(\mathbf s)<\epsilon\}
 \ \ge\ c_k\epsilon(\log(1/\epsilon))^{2k}\qquad(\epsilon\downarrow0).
\]
In particular a constant times \(\epsilon\) is not the prefactor even in the original planar sheet. The original source is [Khoshnevisan's Open Problem 5, June 2001 slides, PDF p. 12](https://www.math.utah.edu/~davar/transparencies/SPS.pdf#page=12); [Khoshnevisan–Révész–Shi, Ann. IHP 40 (2004), Theorem 3.3](https://doi.org/10.1016/j.anihpb.2003.10.001) give their subpower upper bound, and the slides use a single line for the elementary lower bound. Focused searches found no exact predecessor of the logarithmic lower enhancement.

Write \(r=\log(1/\epsilon)\), \(U^{\mathbf s}_t=W(\mathbf s,t)/\sqrt{\prod_i s_i}\), and \(t_0=\epsilon^2\). For each line let \(E_{\mathbf s}\) be the event that the standard Brownian line \(U^{\mathbf s}\) has zero local time at most \(\epsilon/2\) by time \(t_0\), \(U^{\mathbf s}_{t_0}\ge\epsilon\), and stays strictly positive on \([t_0,1]\). Its probability is bounded above and below by positive constants times \(\epsilon\), uniformly in \(\mathbf s\). Indeed the early event has a constant positive probability by Brownian scaling and the joint positive density of Brownian value and local time at any fixed unit time. For the lower bound apply the one-dimensional reflection formula for persistence from \(\epsilon\); for the upper bound apply its bound \(C x\) from a positive value \(x=U^{\mathbf s}_{t_0}\), whose positive part has mean \(O(\epsilon)\). On \(E_{\mathbf s}\) the line occupation density at zero is at most \((\prod_i s_i)^{-1/2}\epsilon/2<\epsilon\).

For two distinct lines the correlation of their Brownian noises is \(\rho=\prod_i\sqrt{\min(s_i,s_i')/\max(s_i,s_i')}\in(0,1)\). Dropping both early constraints, condition on the time-\(t_0\) positions. Whitening the two correlated Brownian motions maps their common positive quadrant to a wedge of opening \(\gamma=\arccos(-\rho)\in[\pi/2,\pi)\). The whitened starting vector at time \(t_0\) has centered normal law of covariance \(t_0 I_2\). If \(p=\pi/\gamma\in(1,2]\), Brownian survival in that wedge to time \(1-t_0\), at starting distance \(a\), is at most \(C a^p\), uniformly over these openings and \(\epsilon\le1/2\). To check uniformity, reduce by scaling to duration 1 and use the [Bañuelos–Smits Dirichlet wedge kernel, Lemma 1 and (2.2)](https://link.springer.com/content/pdf/10.1007/s004400050111.pdf#page=4). The angular eigenvalues have square roots \(np\), and the normalized sine eigenfunctions have norms bounded uniformly in \(\gamma\). After integrating over endpoint angle, the absolute radial contribution for the \(n\)-th term is bounded by a fixed constant times
\[
 e^{-a^2/2}\int_0^\infty b\,e^{-b^2/2}I_{np}(ab)\,db .
\]
For \(a\le1/2\), the defining Bessel series gives
\(I_\nu(ab)\le (ab/2)^\nu e^{a^2b^2/4}/\Gamma(\nu+1)\); the displayed integral is at most \(C a^\nu\Gamma(1+\nu/2)/\Gamma(1+\nu)\le C'a^\nu\) for \(\nu\ge1\). Summing the resulting geometric tail gives \(C a^p\); for \(a>1/2\) the trivial bound does so as well. The whitening and this estimate, integrated over the Gaussian starting vector, give
\[
 \Pr(E_{\mathbf s}\cap E_{\mathbf s'})
 \le C\epsilon^p
 \le C\epsilon\exp[-c_k r\|\mathbf s-\mathbf s'\|_\infty^{1/2}].
\]
The last step uses \(p-1\ge \arccos(\rho)/\pi\ge c\sqrt{1-\rho}\) and \(1-\rho\ge c_k\|\mathbf s-\mathbf s'\|_\infty\) on the compact parameter box. There is no inverse-covariance loss as the lines coalesce: the initial Gaussian vector is whitened by exactly the same map as its future increments.

Use a rectangular parameter mesh of spacing comparable to \(r^{-2}\) with \(N\asymp r^{2k}\) points. For any one grid point, the sum of pair bounds over distinct other grid points is at most \(C_k\epsilon\sum_{j\in\mathbb Z^k\setminus\{0\}}\exp(-c_k\|j\|_\infty^{1/2})\le C'_k\epsilon\). The count \(Z\) of good event occurrences consequently satisfies \(EZ\ge cN\epsilon,\ EZ^2\le C_kN\epsilon\). The second moment bound gives \(\Pr(Z>0)\ge c_kN\epsilon\). As one good line suffices, this proves the claimed enhancement.