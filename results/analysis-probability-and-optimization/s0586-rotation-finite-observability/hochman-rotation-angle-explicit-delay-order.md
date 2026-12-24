# A finite-word delay-order algorithm for the angle of a smooth-coded irrational rotation

[Michael Hochman, *What can we learn by observing a stationary process?*, p. 2, second problem](https://math.huji.ac.il/~mhochman/problems/estimation-from-samples.pdf#page=2) asks about finite observability of the spectrum for an analytic observation of an irrational rotation. The following gives an explicit polynomial-time-in-word-length rule with a deterministic accuracy bound after an unspecified finite burn-in, for every \(C^1\) observable. A separate compactness proof permits every Hölder observable but provides neither a finite search algorithm nor this error bound.

**Theorem.** There is a Borel finite-word rule \(A_n:(\mathbb R^d)^n\to[0,1/2]\), for each fixed output dimension \(d\ge1\), with this property. Let \(f:\mathbb T\to\mathbb R^d\) be nonconstant \(C^1\), and observe \(z_i=f(\theta+i\alpha)\) with \(\alpha\) irrational. Let \(r\) be the order of the finite group of global translation periods of \(f\), and set \(\beta=r\alpha\bmod1\). For all sufficiently large \(n\), uniformly over the starting phase \(\theta\),
\[
 \left|A_n(z_0,\ldots,z_{n-1})-\|\beta\|_{\mathbb T}\right|
 \le \frac{1}{2(\lfloor n/2\rfloor-1)}.
\]
If the word is constant, the algorithm outputs zero. The angle \(\beta\) up to sign generates the eigenvalue group of the observed system. It equals \(\alpha\) up to sign if the observation generates the full base rotation. The statement covers complex-valued observations by using \(d=2\).

### 1. What is identifiable

The global period group \(\{t:f(x+t)=f(x)\ \forall x\}\) is a closed subgroup of \(\mathbb T\). If it is infinite it is dense, making \(f\) constant by continuity. Thus its order is \(r<\infty\) and \(f(x)=g(rx)\) for a \(C^1\) observation \(g\) having no nonzero period, so the word is \(g(r\theta+i\beta)\). We may work with \((g,\beta)\) and write \(g=f,\beta=\alpha\) in the proof. The resulting observed system is indeed isomorphic to the quotient rotation: if two phases give the same infinite word, density of their common irrational step and continuity make their difference a global period, so they coincide. The continuous injective coding into the infinite sequence space has a measurable inverse on its image (in fact a homeomorphism onto the compact image). The Fourier eigenvalues of this circle rotation are precisely \(e^{2\pi i k\beta}\), \(k\in\mathbb Z\), whose irrational generator is unique up to sign.

The base \(\alpha\) before quotienting cannot be recovered in general: \(f(t)=e^{4\pi it}+2e^{8\pi it}\) with angle \(\alpha\) gives the same stationary law as \(g(t)=e^{2\pi it}+2e^{4\pi it}\) with angle \(2\alpha\). Both are analytic and neither is a single monomial. Thus a literal aspiration to recover a nongenerating observation's larger base rotation is false; its intrinsic spectrum is distinguishable and is the target here.

### 2. Uniform local and nonlocal geometry as the delay length grows

For integer \(m\ge1\) consider the real Hilbert-space delay curve
\[
 F_m(t)=m^{-1/2}\bigl(g(t),g(t+\beta),\ldots,g(t+(m-1)\beta)\bigr).
\]
By uniform ergodic averages for irrational rotations,
\[
 |F_m'(t)|^2 = m^{-1}\sum_{j<m}|g'(t+j\beta)|^2
      \longrightarrow \int_{\mathbb T}|g'|^2>0
\]
uniformly in \(t\). Here \(\int |g'|^2>0\) since \(g\) is nonconstant \(C^1\). One can obtain uniform ergodic averages directly by trigonometric approximation and the geometric-sum identity. Also, uniformly over \(m\), the derivative magnitude is at most \(\|g'\|_\infty\) and its modulus of continuity is at most the modulus of \(g'\): apply these bounds coordinatewise in the normalized Euclidean sum. Consequently for a sufficiently small fixed \(0<\delta<1/4\) there is a fixed \(c>0\) such that, for all sufficiently large \(m\), every \(t\), and all real \(|v|,|w|\le\delta\),
\[
 \langle F_m'(t+v),F_m'(t+w)\rangle\ge c. \tag{1}
\]
Indeed both derivatives are uniformly close to \(F_m'(t)\) and the latter has uniformly positive squared norm. Equation (1) also gives two local facts with no reliance on ambient dimension:
- Squared distance from \(F_m(t)\) along \(F_m(t+h)\) increases strictly as \(|h|\) increases on each separate side \(0<h\le\delta\) or \(-\delta\le h<0\). Differentiate: the derivative in \(h\) is \(2\int_0^h\langle F_m'(t+v),F_m'(t+h)\rangle dv\), of the sign of \(h\).
- For \(0<|h|,|k|\le\delta\), the inner product \(\langle F_m(t+h)-F_m(t),F_m(t+k)-F_m(t)\rangle\) has sign \(hk\), by integrating (1) twice.

For the nonlocal fact, at separation \(h\in\mathbb T\) the squared distance is
\[
 m^{-1}\sum_{j<m}|g(t+j\beta)-g(t+h+j\beta)|^2
 \longrightarrow \int_{\mathbb T}|g(u)-g(u+h)|^2\,du .
\]
This convergence is uniform in \(t,h\): the family of continuous integrands indexed by \(h\) is compact in the uniform norm, so use a finite uniform net and the contraction bound for ergodic averages. The limit is continuous in \(h\), and is positive for every \(h\ne0\) since \(g\) has no nonzero period. Therefore for all large \(m\) every pair of phases with distance at least \(\delta\) has a delay-vector distance bounded below by a fixed positive \(\eta\). This and the local strict monotonicity show that all these delay curves are embeddings, with local angle and separation constants uniform even though the delay length increases.

### 3. The finite algorithm and its accuracy

Take \(p=\lfloor n/2\rfloor\), \(m=n-p+1\), and use all \(p\) observed \(m\)-vectors \(v_i=m^{-1/2}(z_i,\ldots,z_{i+m-1})\), \(0\le i<p\). For admissible samples \(v_i=F_m(t+i\beta)\). At each point \(v_i\) choose its nearest other point \(v_j\) (among distances to different indices), then choose the nearest point \(v_k\) subject to
\[
 \langle v_k-v_i,\,v_j-v_i\rangle<0. \tag{2}
\]
Use deterministic index tie-breaking. If the word is constant, \(p<3\), or some step fails or does not yield a single cycle with the same two assigned neighbors at each vertex, output zero. These are finite Euclidean operations, hence define a Borel rule on arbitrary words, using at most \(O(n^3)\) real arithmetic operations for fixed \(d\).

The orbit sample of \(p\) phases has largest circular gap tending to zero as \(p\to\infty\), since the forward orbit is dense; the largest gap is independent of the start phase. Therefore the two genuine circular neighbors of every phase both lie within distance \(<\delta\) and have delay-vector distances \(<\eta\) for large \(n\), using the uniform upper speed bound. Any temporally unrelated point at circular distance \(\ge\delta\) cannot be selected in either step, due to the strict bound \(\eta\). Among the local points, strict monotonicity makes the nearest the true neighbor on one side. Condition (2) holds locally precisely on the opposite side by the inner-product sign property, and its closest point is likewise the true neighbor there. Thus the two selections recover the correct cyclic order, up to reversal, for all sufficiently large \(n\), uniformly in start phase.

Traverse the cycle from index \(0\), using either orientation, and let \(r_i\) be the rank of index \(i\) in this order, with \(r_0=0\). In the true positive orientation these are the ranks of the distinct fractional parts \(\{i\beta\}\); in reversed orientation they are the ranks of \(\{i(1-\beta)\}\). Put
\[
 B=\#\{0\le i<p-1:r_{i+1}<r_i\},\qquad
 \widehat\gamma=(B+\tfrac12)/(p-1),\qquad A_n=\min(\widehat\gamma,1-\widehat\gamma).
\]
A rank drop is exactly a wrap past the origin between successive rotations. Hence \(B=\lfloor(p-1)\gamma\rfloor\) for \(\gamma=\beta\) or \(1-\beta\) according to the chosen orientation. Midpoint estimation of this enclosing interval incurs at most \(1/(2(p-1))\), and folding the interval by \(\gamma\mapsto\min(\gamma,1-\gamma)\) is 1-Lipschitz. This proves the deterministic error bound. The burn-in may depend on the actual observation and irrational angle; there is no universal burn-in or robustness-to-noise assertion.

### 4. Closest exact priority

Delay-coordinate embedding as a method is classical, e.g. [Takens 1981](https://doi.org/10.1007/BFb0091924) on generic smooth systems/observables. The closest period-recovery antecedent is [Rupniewski, *Period and signal reconstruction from the curve of trains of samples*, IET Signal Processing 16 (2022), Theorem 3.3 and §5](https://doi.org/10.1049/sil2.12086). It already recovers a rotation frequency from an embedded sample-train curve and gives **finite sample-train estimates**, not merely uniqueness from an infinite curve; §5 takes the correct order of sample-trains along a fixed covering embedding as supplied by a curve reconstruction method, with numerical \(n^{-1}\) convergence for randomly started trains. The distinct features proved here are a single rule from one consecutive finite orbit word, with no supplied admissible delay dimension, no pre-specified ordering or regularity constants, and a deterministic inverse-length error after exact local neighbor recovery in uniformly controlled growing delay dimensions. The result is not a claim of novelty for delay embeddings, reading rotation numbers from an already known order, or finitely estimating frequencies under all earlier sampling models. We do not resolve Hochman's separate unrestricted question for arbitrary measurable codings.
