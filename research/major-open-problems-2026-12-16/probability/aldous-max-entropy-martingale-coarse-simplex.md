# Coarse-lattice Shannon optimizers on every fixed simplex

Research draft, 18 December 2026. Independently checked internally; not externally peer reviewed. Companion to the [scalar coarse-grid entropy phase](aldous-max-entropy-martingale-joint-coarse-grid.md). The original [Aldous discrete model](https://www.stat.berkeley.edu/~aldous/Research/OP/ent-MG.pdf) has two outcomes. This theorem treats its direct multinomial Shannon-entropy analogue, not the solution of another continuous variational problem.

Let \(q\ge2\) be fixed. On the probability simplex \(\Delta_{q-1}\) use the lattice \(\Delta_{q-1}\cap N^{-1}\mathbb Z^q\). Start from \(x^{(N)}\to x\) and require the state at discrete time \(T\) to be a simplex vertex. Among all such martingales maximize joint Shannon path entropy. Write \(E_{N,T}(x^{(N)})\) for the maximum raw entropy. Suppose \(N,T\to\infty\) and \(T/N^2\to\infty\).

**Theorem.** After linear interpolation and time rescaling to \([0,1]\), the maximizing paths converge in law to the scaled neutral multinomial Wright–Fisher martingale, with predictable covariance matrix rate
\[
                    \frac{\operatorname{diag}(X_t)-X_t X_t^\top}{1-t}.
 \tag{1}
\]
Coordinates are absorbed on reaching zero, and the process reaches a simplex vertex strictly before \(t=1\) almost surely. Let \(v(y)=1-\sum_i y_i^2\). The entropy has the sharp expansion
\[
 \frac{E_{N,T}(x^{(N)})}{N^2}
   -\frac{v(x^{(N)})}{2}\log\frac{T}{N^2}
 \ \longrightarrow\
 \sum_{i=1}^{q}x_i^2\log x_i+\frac{3+\log2}{2}\,v(x)
 \tag{2}
\]
with the usual zero-atom convention. The leading coefficient uses the actual lattice start. For equal limiting probabilities the constant on the right is \(\frac{3+\log2}{2}(1-1/q)-\frac{\log q}{q}\).

[Backhoff–Wang–Zhang, *Exciting games and Monge–Ampère equations*](https://arxiv.org/abs/2412.01995) treat a different continuous-time entropy optimization on simplices. [Backhoff–Zhang, *Reciprocal Specific Relative Entropy between Continuous Martingales*, §3](https://arxiv.org/html/2602.14776#S3) obtain the scaled neutral Wright–Fisher optimizer for their one-dimensional reciprocal objective; their closing discussion does not claim the analogous optimizer for their multidimensional objective. The theorem here is about the coarse **lattice Shannon optimizer** and does not identify that multidimensional continuous objective. Focused searches found no earlier simplex lattice theorem of this scope.

## 1. Comparison values and the multiplier on a face

Let \(e_m(y)\) be the remaining optimal raw entropy for \(m\) unrestricted jumps followed by the final categorical jump to the vertices. At the last jump its distribution is forced to have probabilities \(y_i\); its entropy is at most \(\log q\). Entropy chain rule gives the same Bellman recursion and the same relative entropy identity as in the scalar proof, now with vector mean constraints. If \(y_i=0\), every permitted output still has \(i\)-th coordinate zero, by nonnegativity and the martingale constraint. Thus the entire calculation can use the relative interior of the current active face, or the deterministic law at a vertex.

Let \(f_N\) be zero at 0 and 1 with grid second differences
\[
 \frac{N^2}{2}\,[f_N(z+1/N)+f_N(z-1/N)-2f_N(z)]
                      =\log(z/\sqrt2),\quad z=1/N,\ldots,1-1/N .
\]
It is concave, nonnegative and uniformly Lipschitz, since the decrement of its grid slopes is bounded by \(2N^{-1}\sum_{j=1}^{N-1}|\log(j/(N\sqrt2))|\), and their average is zero. The logarithmic Riemann sums converge by truncating a small endpoint strip and using the monotone-sum bound there. Integrating the slopes and using the zero endpoints gives uniform convergence to
\[
            f(z)=z^2\log z+\tfrac{3+\log2}{2}(z-z^2).
\]
Also \(\sum_i f_N(y_i)\le C_q v(y)\): bound the term of the largest coordinate by \(C(1-\max_i y_i)\), the remaining terms by \(C\sum_{i\ne i_*}y_i\), and use \(v(y)\ge1-\max_i y_i\).

For \(m\ge N^2\) use comparison value
\[
 h_m(y)=N^2\left\{ \tfrac12 v(y)\log(m/N^2)+\sum_i f_N(y_i)\right\},
 \qquad p=N^2/m .
 \tag{3}
\]
Write the integer jump vector as \(J=N(Y-y)\) so \(\sum_i J_i=0\). Tilt the value weights first by the centered differences of the individual separable coordinate functions in (3), to cancel their linear parts. At a nonvertex, each active coordinate has both individual neighboring arguments in \([0,1]\), and every nearest transfer \(\pm(e_i-e_j)\) between active coordinates is an allowed jump. The relative weight at \(J=0\) is 1. At each nearest signed transfer \(i\leftrightarrow j\) it is exactly \(p y_i y_j/2\). More generally separable concavity, the one-coordinate centered difference inequality from the scalar proof, and the exact quadratic part give
\[
                w_J\le p^{\|J\|^2/2}
                          \prod_{i:\,J_i\ne0}(y_i/\sqrt2)^{|J_i|}.
 \tag{4}
\]
Any other nonzero integer vector with sum zero has squared norm at least four.

The correcting mean tilt \(e^{b\cdot J}\) can be chosen with \(\max_i b_i-\min_i b_i=O_q(p)\), **uniformly in all faces**, as follows. Work on the active coordinates and impose \(\sum_i y_i b_i=0\), using invariance under adding a common constant. Minimize \(Z(b)=\sum_J w_Je^{b\cdot J}\) on the compact range slice \(\max b-\min b\le R\) with \(R=C_q p\) and \(p\) small. The total contribution to \(\partial_i Z\) from non-nearest jumps is at most \(C'_q p^2 y_i\) in modulus: every such nonzero-coordinate term includes \(y_i\) in (4), \(|b|\le R\le1\), and the remaining lattice sum with squared norms at least four is uniformly summable. At a maximum \(b_i\), its nearest contribution is
\[
        p y_i\sum_{j\ne i}y_j\sinh(b_i-b_j)\ \ge\ p y_i b_i,
\]
since each difference is nonnegative and the weighted mean is zero. At a minimum the reverse inequality holds. If a constrained minimizer had range \(R\), either the maximal coordinate is at least \(R/2\) or the minimal one at most \(-R/2\). In the first case all maximal coordinates have strictly positive derivative for \(C_q>2C'_q\); reducing all of them slightly compresses the range and lowers \(Z\). In the second case raise all minimal coordinates for the same contradiction. Subtracting a common constant afterward restores the gauge without changing range or \(Z\). Thus the minimizer is interior to the range constraint. Its gradient vanishes: constrained stationarity says it is a multiple of \((y_i)\), and shift invariance says its coordinate sum is zero. This is precisely the correcting mean-zero tilt, and strict convexity modulo constants follows from the nearest transfers. This argument does not divide the error by a fixed positive distance to a face.

Let \(\widetilde q_{m,y}\) be this reference optimizer with input weight \(h_m\). At a vertex take the deterministic law. Uniformly for small \(p=N^2/m\), (4) and the correcting tilt yield
\[
\begin{split}
 |\mathcal T_N^{\rm raw} h_m(y)-h_{m+1}(y)|&\le C_q p^2,\\
 P_{\rm ref}(J\ne0)&\ge c_q p\,v(y),\\
 E_{\rm ref}[JJ^\top]&=p(\operatorname{diag}y-yy^\top)+O_q(p^2),\\
 E_{\rm ref}[\|J\|^4 e^{c_q\|J\|^2}\mathbf1_{\{J\ne0\}}]&\le C_q p .
 \tag{5}
\end{split}
\]
Indeed the normalizer is \(1+p\sum_{i<j}y_i y_j+O_q(p^2)=1+p v/2+O_q(p^2)\). The nearest terms also give the move lower bound (cosh is at least one). Higher jumps contribute \(O_q(p^2)\) to the covariance, and the nearest terms give \(p\sum_{i<j}y_i y_j(e_i-e_j)(e_i-e_j)^\top\), equal to the matrix displayed. The first line compares the log normalizer to the deterministic increment \(N^2(v/2)\log(1+1/m)\). These conclusions apply also to arbitrary lower-dimensional faces without changing constants except through \(q\).

## 2. Entropy budget and disappearance of the cut error

Cut at \(m_0=\lceil M N^2\rceil\) for fixed large \(M\) as in the scalar coarse-grid proof. The sum of the first errors in (5) is \(O_q(N^2/M)\). At \(m_0\) the values \(e_{m_0}, h_{m_0}\) are uniformly \(O_{q,M}(N^2)\); more precisely, for small \(v=v(y)>0\),
\[
 N^{-2}e_{m_0}(y)\le v\log(1/v)+C_{q,M}v+(\log q)/N^2,
 \qquad N^{-2}|h_{m_0}(y)|\le C_{q,M}v .
 \tag{6}
\]
Use the entropy bound \(H(J)\le\lambda E\|J\|^2+\log\sum_{J\in\mathbb Z^q}e^{-\lambda\|J\|^2}\) with \(\lambda=\log(1/v)\); the fixed total expected squared integer jump length is \(N^2 v\) because the terminal squared Euclidean norm is one. The second estimate follows from the bound on \(\sum_i f_N(y_i)\). Both vanish at vertices, and \(\lambda=1\) gives the crude bound away from small \(v\).

Use the reference transitions up to the cut, then any nonnegative raw-entropy continuation. This lower-bounds the true initial value by the comparison initial value minus \(O_{q,M}(N^2)\). The relative-entropy identity along the true optimizer, telescoped up to the cut, then gives crude expected aggregate relative entropy \(O_{q,M}(N^2)\). Along the reference it is zero. On either path apply a fixed negative tilt to the move indicator in the conditional entropy variational inequality; by the move lower bound in (5), the expected number of moves plus a constant times the aggregate relative entropy bounds below a positive constant times
\(\sum_{m\ge m_0} (N^2/m)E v(X_{\rm pre,m})\).
The move count in expectation is at most the total expected squared integer jump length, hence at most \(N^2\). Expected \(v\) is nonincreasing along either martingale. The harmonic sum diverges as \(T/(M N^2)\to\infty\), so both paths have \(E v(X_{\rm cut})\to0\).

Consequently (6) makes both cut values \(o(N^2)\) in expectation. Repeating the two telescopes improves the aggregate entropy error to \(O_q(N^2/M)+o(N^2)\), and sandwiches the true initial value within the same error of \(h_{T-1}\). Sending \(M\to\infty\) proves (2) and an \(o(N^2)\) conditional relative entropy budget on every fixed time interval before 1. The reference kernels on those intervals do not depend on \(M\).

## 3. The multinomial law

For each matrix entry \(J_iJ_j\), the last line of (5) bounds the centered reference log-mgf for small tilts by \(C_q p\lambda^2\). The conditional entropy inequality therefore controls the corresponding moment difference from the reference by \(C_q(\sqrt{p D}+D)\), where \(D\) is the step's relative entropy. A positive fixed small tilt on the tail also bounds \(E[\|J\|^2\mathbf1_{\{\|J\|>\epsilon N\}}]\) by \(C_q(D+p e^{-c\epsilon^2N^2})\). Before \(1-\delta\), the sum of \(p\)'s is \(O_\delta(N^2)\) and the sum of \(p^2\)'s is \(o(N^2)\). Dividing by \(N^2\), summing and applying Cauchy–Schwarz to the \(o(N^2)\) budget proves the matrix bracket approximation (1) and Lindeberg. The bounded-martingale tightness and Taylor-generator argument of the scalar theorem now give the law on each compact time interval before 1.

For uniqueness, on the time scale \(s=-\log(1-t)\), the generator has covariance \(\operatorname{diag}x-xx^\top\) and maps polynomials of degree at most \(k\) into that same finite-dimensional space. Conditional moments therefore solve finite linear systems, and on the compact simplex moments determine the conditional laws. To see finite absorption on this time scale, on any active face with \(r\ge2\) positive coordinates the function \(-\sum_i x_i\log x_i\) has generator \(-(r-1)/2\). Stop first before any positive coordinate gets below a small cutoff and use nonnegativity to bound the mean time to reach a lower-dimensional face; monotone passage removes the cutoff. A zero coordinate cannot resurrect in a nonnegative martingale. Iterating through at most \(q-1\) faces gives finite time to a vertex almost surely. Finally, the terminal bound \(E[\sup_{s\ge t}\|X_s-X_t\|^2]\le 4E v(X_t)\) on the lattice grid and the limiting absorption prove convergence on the whole closed time interval, by the same terminal argument as in the base proof.