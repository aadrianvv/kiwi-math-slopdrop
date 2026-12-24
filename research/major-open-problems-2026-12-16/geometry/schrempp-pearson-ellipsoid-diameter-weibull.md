# The Weibull diameter law for Pearson II ellipsoids with several major axes

Let \(d\ge3\), \(2\le k\le d\), and \(\beta>-1\). Let \(A=\operatorname{diag}(1,\ldots,1,a_{k+1},\ldots,a_d)\) with \(0<a_j<1\) for \(j>k\). Sample \(X_i=AZ_i\), where the \(Z_i\) are independent with density
\[
  f(z)=c_{d,\beta}(1-|z|^2)^\beta{\bf1}_{|z|<1},\qquad
  c_{d,\beta}=\frac{\Gamma(d/2+\beta+1)}{\pi^{d/2}\Gamma(\beta+1)}.
\]
Write \(M_n=\max_{i<j}|X_i-X_j|\). With
\[
  \alpha=d-\frac{k}{2}+\frac32+2\beta,\qquad
  C_A=\frac{2^{d+2\beta}\Gamma(d/2+\beta+1)^2}
     {\sqrt{\pi}\,\Gamma(k/2)\Gamma(\alpha+1)
             \prod_{j>k}\sqrt{1-a_j^2}},
  \tag{1}
\]
the exact weak limit is
\[
  \mathbb P\{n^{2/\alpha}(2-M_n)>t\}
        \ \longrightarrow\ \exp(-C_A t^\alpha/2),\qquad t\ge0.
  \tag{2}
\]
For a largest semiaxis \(h\) other than one, apply (2) to \((2h-M_n)/h\) and to the ratios of the semiaxes to \(h\). The theorem does not include the one-major-axis case.

**Original and priority.** [Schrempp, *Extremes* (2019), author's preprint §6 opening and §6.2](https://arxiv.org/pdf/1709.03706#page=20), explicitly asks whether the largest interpoint distance has a limit distribution for Pearson Type II sampling when \(2\le k<d\), and gives bounds rather than the limit. [Henze–Jammalamadaka, June 2026, Theorem 1.1 and Lemma 2.3](https://arxiv.org/pdf/2606.29036#page=2) already solve the uniform \(\beta=0\) case, with the same power and an integral for the parameter; their work and Henze's rotational-ellipsoid theorem are credited. The case \(k=d\) is the already studied radially symmetric ball case (e.g. Lao's result cited on [Schrempp p. 23](https://arxiv.org/pdf/1709.03706#page=23)). The new scope is all nonuniform parameters \(-1<\beta\ne0\) for every \(2\le k<d\), including boundary-singular densities, and the closed gamma-product evaluation of the pair parameter, which also evaluates the known uniform integral. A targeted search for the full weighted remaining range did not find an earlier solution.

## 1. Boundary convolution for Pearson II points in a ball

Let \(R=|Z_1-Z_2|\). The difference vector is rotationally invariant, so its uniform direction \(U\) is independent of \(R\). Put \(p_0=(d+3)/2+2\beta>0\). We first prove
\[
 \mathbb P\{2-R\le t\}\sim C_0 t^{p_0},\qquad
 C_0=\frac{2^{d+2\beta}\Gamma(d/2+\beta+1)^2}
            {\sqrt\pi\,\Gamma(d/2)\Gamma(p_0+1)} .
 \tag{3}
\]

For the convolution density at \(r e_d\), \(r=2-t\), parameterize the overlap by \(x=(w,r/2+b)\) with \(w\in\mathbb R^{d-1}\), \(H=\sqrt{1-|w|^2}\), and \(|b|\le L=H-r/2\). The tangential domain is \(|w|^2\le s_t=1-r^2/4=t+O(t^2)\). The two radial factors are
\[
  1-|x|^2=(L-b)(H+r/2+b),\qquad
  1-|x-r e_d|^2=(L+b)(H+r/2-b).
\]
The product of the last factors tends uniformly to \(4\) on the overlap, while \(L=(s_t-|w|^2)/(H+r/2)\) with \(H+r/2\to2\) uniformly. These multiplicative comparisons remain uniform for negative \(\beta\), before integration. The \(b\)-integral of \((L^2-b^2)^\beta\) is \(B(1/2,\beta+1)L^{2\beta+1}\). The subsequent integral in \(w\), after dividing by \(\sqrt{s_t}\), uses
\[
 \int_{|w|<1}(1-|w|^2)^{2\beta+1}\,dw
     =\frac{\pi^{(d-1)/2}\Gamma(2\beta+2)}{\Gamma(p_0)}.
\]
Both integrations are finite for every \(\beta>-1\). It follows by duplication that the convolution density at \(r e_d\) is asymptotic to
\(c_{d,\beta}^2 2^{2\beta}\pi^{(d-1)/2}\Gamma(\beta+1)^2
    t^{p_0-1}/\Gamma(p_0)\).
Integrate in \(r\) with the spherical Jacobian \(|S^{d-1}|r^{d-1}\) and \(p_0>0\). This gives (3), without a uniform-pointwise approximation at a grazing boundary where the weights might be singular.

## 2. Ellipsoidal contraction and the exact pair constant

Set \(q=d-k\). For \(q>0\) let \(V\) be the last \(q\) coordinates of \(U\), whose density on the unit \(q\)-ball is
\[
  \frac{\Gamma(d/2)}{\pi^{q/2}\Gamma(k/2)}
                  (1-|v|^2)^{k/2-1}.
\]
It follows from the uniform spherical projection formula, or normalized independent Gaussian coordinates. Let \(c_j=1-a_j^2>0\), \(h(V)=|AU|=\sqrt{1-\sum_{j>k}c_j V_j^2}\). The pair \(X_1,X_2\) has distance \(R h(V)\), so its deficit is
\[
  2-Rh(V)=h(V)(2-R)+2(1-h(V)).
\]
If that deficit is at most \(\epsilon\), necessarily \(V=O_A(\sqrt\epsilon)\), \(h(V)=1+O_A(\epsilon)\), and \(2(1-h(V))=\sum c_j V_j^2+O(|V|^4)\). Conditional on \(V\), apply the independent tail (3) at the nonnegative threshold \((\epsilon-2(1-h(V)))/h(V)\). Substitute \(V=\sqrt\epsilon\,w\). The bounded integration domain and uniform relative estimate in (3) for all sufficiently small positive thresholds give dominated convergence, including the zero threshold by continuity. The pair probability is asymptotic to
\[
 C_0\,\epsilon^{p_0+q/2}
 \frac{\Gamma(d/2)}{\pi^{q/2}\Gamma(k/2)}
 \int_{\sum c_jw_j^2<1}\left(1-\sum c_jw_j^2\right)^{p_0}\,dw
 = C_A\epsilon^\alpha.
 \tag{4}
\]
Here the last integral is \(\pi^{q/2}\Gamma(p_0+1)/[\Gamma(p_0+q/2+1)\prod\sqrt{c_j}]\), and \(\alpha=p_0+q/2\). For \(q=0\), (4) is directly (3). In particular the \(\beta=0\) specialization evaluates the \(K_A\) of the cited 2026 Lemma 2.3, which is the same two-point asymptotic coefficient.

## 3. Shared-point control and the maximum

Put \(\chi=\beta+(d+1)/2\). For any fixed \(z\) in the unit ball,
\[
  \mathbb P\{|A(z-Z_i)|\ge2-\epsilon\}\le C_{d,\beta}\epsilon^\chi .
  \tag{5}
\]
Indeed \(\|A\|\le1\), and \(|z-Z_i|\ge2-\epsilon\) implies \(|z|,|Z_i|\ge1-\epsilon\) and spherical angular distance \(O(\sqrt\epsilon)\) between \(Z_i/|Z_i|\) and \(-z/|z|\); use the cosine law and \(|z|+|Z_i|\le2\). The two independent radial and angular factors have probabilities \(O(\epsilon^{\beta+1})\) and \(O(\epsilon^{(d-1)/2})\). This proof of (5) covers negative as well as positive \(\beta\).

With \(\epsilon=t n^{-2/\alpha}\) for fixed \(t>0\), count the unordered pairs with deficit at most \(\epsilon\). By (4) their expected count tends to \(C_A t^\alpha/2\). In the usual Chen–Stein dependency graph for pair indicators, disjoint pairs are independent. The product term is \(O(n^3\epsilon^{2\alpha})=O(n^{-1})\), and the shared-index term is \(O(n^3\epsilon^{\alpha+\chi})=O(n\epsilon^\chi)\), by conditioning on the common point and using (5) for one partner. Since \(2\chi-\alpha=(k-1)/2>0\), this tends to zero. The count thus converges to the corresponding Poisson law; its zero-count probability proves (2). The \(t=0\) statement is immediate by continuity and absolute continuity of the samples.
