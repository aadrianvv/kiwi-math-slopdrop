# A real Schwartz orthonormal wavelet with unbounded Fourier support

*Research draft, 17 December 2026. Negative answer to Bownik–Rzeszotnik Problem 3.6; priority provisional.*

**Theorem.** There is a real-valued \(\psi\in\mathcal S(\mathbb R)\) such that
\[
  \bigl\{2^{j/2}\psi(2^j x-k):j,k\in\mathbb Z\bigr\}
\]
is an orthonormal basis of \(L^2(\mathbb R)\) and \(\operatorname{supp}\widehat\psi\) is unbounded in both directions. The wavelet comes from a multiresolution analysis with a real Schwartz scaling function, whose Fourier support is also unbounded.

The construction leaves a flat zero on the doubling orbit \(\{1/3,2/3\}\) of period two and permits approaches from both sides. The flat zero gives rapid decay uniformly, but does not force a finite frequency cutoff.

## 1. Smooth quadrature-mirror filter

Use the Fourier convention \(\widehat f(\xi)=\int_{\mathbb R}f(x)e^{-2\pi ix\xi}\,dx\). Fix \(a=7/20\in(1/3,2/5)\), \(L=1/2-a\), \(b=1/6\), \(u=1/5\), and \(\delta=1/100\). For \(\alpha<\beta\) write
\[
  \Theta_{\alpha,\beta}(x)=
  \frac{\chi(x-\alpha)}{\chi(x-\alpha)+\chi(\beta-x)},\qquad
  \chi(x)=
  \begin{cases}e^{-1/x},&x>0,\\0,&x\le0.\end{cases}
\]
The denominator is always positive. For \(0\le t\le1/4\) set
\[
  \theta(t)=\frac{\pi}{4}\,
     \Theta_{L,u}(t)\,\Theta_{0,\delta^2}((t-b)^2).
\]
This is smooth, zero on \([0,L]\), flat and zero at the isolated point \(b\), positive on \((L,1/4]\setminus\{b\}\), and constant \(\pi/4\) near \(1/4\). Define \(m(t)=\cos\theta(t)\) for \(0\le t\le1/4\) and \(m(t)=\sin\theta(1/2-t)\) for \(1/4\le t\le1/2\), then extend \(m\) evenly and with period one. The definitions agree smoothly at \(1/4\) and near the reflection seams \(0,1/2\). We have \(0\le m\le1\), \(m=1\) near \(0\), and
\[
  m(t)^2+m(t+1/2)^2=1.
\]
On \([0,1)\) the set where \(m>0\) is
\[
  \big([0,a)\cup(1-a,1)\big)\setminus\{1/3,2/3\}.
  \tag{1}
\]
Every zero of \(m\) is flat, in particular \(1/3\) and \(2/3\). Moreover \(m\ge 1/\sqrt2\) on \([-1/4,1/4]\), so the usual Cohen nonvanishing condition holds on the fundamental set \([-1/2,1/2]\): every \(\xi/2^j\), \(\xi\) in this set and \(j\ge1\), has \(m(\xi/2^j)>0\).

Put
\[
  \Phi(\xi)=\prod_{j\ge1}m(2^{-j}\xi),\quad
  m_1(t)=e^{2\pi it}m(t+1/2),\quad
  \Psi(\xi)=m_1(\xi/2)\Phi(\xi/2).
  \tag{2}
\]
The product is locally finite because \(m=1\) near \(0\), and \(\Phi\) is real, even, and smooth. The dual symmetry \(m_1(-t)=\overline{m_1(t)}\) makes \(\Psi\) Hermitian, giving real inverse Fourier transforms.

## 2. All derivatives decay rapidly

By evenness it suffices to bound the derivatives of \(\Phi\) for large positive \(\xi\). Choose the integer \(J\ge2\) with \(s_0=2^{-J}\xi\in[a/2,a)\); then \(2^{-J}\asymp \xi^{-1}\). If any factor of \(\Phi\) vanishes at \(\xi\), it is flat there by construction and consequently all derivatives of \(\Phi\) vanish there. Otherwise \(s_l=\{2^l s_0\}\), \(0\le l\le J-1\), all lie in the positivity set (1).

The first iterate \(2s_0\) is in \([a,2a)\), so (1) forces \(s_1\in(1-a,2a)\). More generally, a lower-arm point \(s\in(a/2,a)\) has its next allowed iterate in \((1-a,2a)\); from an upper-arm point \(s\in(1-a,2a)\), the next value \(2s-1\) satisfies
\[
  a/2<1-2a<2s-1<4a-1<1-a.
\]
If allowed, it is therefore in \((a/2,a)\). These strict inequalities use \(a<2/5\); endpoints which would kill a factor are excluded. Hence the iterates alternate. Writing \(s_0=1/3+h\), it follows that \(s_l\) equals \(1/3+2^l h\) for even \(l\) and \(2/3+2^l h\) for odd \(l\), as ordinary numbers in \([0,1)\). In particular \(|h|\le 2^{-(J-1)}\).

For each \(r,N\ge0\), the flatness at \(1/3\) gives \(|m^{(r)}(s_0)|\le C_{r,N}|h|^N\). Factor \(m(2^{-J}\xi)\) out of \(\Phi\). All derivatives of any fixed order of the product of the other factors are bounded by constants independent of \(\xi,J\). Indeed \(\|m\|_\infty\le1\) and the derivative of order \(v\ge1\) of a factor has norm at most \(2^{-jv}\|m^{(v)}\|_\infty\); the Leibniz sums are bounded using \(\sum_{j\ge1}2^{-j}<\infty\). The products are locally finite, and these bounds do not depend on the number of factors. Applying Leibniz once more to the omitted factor, every fixed derivative of \(\Phi\) is \(O_{r,N}(2^{-JN})=O_{r,N}(\xi^{-N})\) for arbitrary \(N\). Thus \(\Phi\) and, by (2), \(\Psi\) are both Schwartz. This includes all support boundaries, where the argument at a vanishing factor applies.

## 3. Orthonormality and completeness, directly

For clarity, here is a direct verification instead of invoking the standard low-pass filter construction. Write \(\phi=\mathcal F^{-1}\Phi\) and \(\psi=\mathcal F^{-1}\Psi\). The continuous periodization \(P(t)=\sum_{k\in\mathbb Z}|\Phi(t+k)|^2\) satisfies
\[
  P(t)=m(t/2)^2P(t/2)+m((t+1)/2)^2P((t+1)/2)
\]
by even/odd splitting and the refinement \(\Phi(2x)=m(x)\Phi(x)\). These weights sum to one. Also \(P(0)=1\): \(\Phi(0)=1\), while every nonzero integer argument has a dyadic factor congruent to \(1/2\) modulo one. Take a global maximum or minimum of \(P\), with a representative \(t\in[-1/2,1/2]\). Since \(m(t/2)>0\) there, the same extremum occurs at \(t/2\), and then at all forward halvings. Continuity gives the extremum at \(0\). Thus \(P=1\), and Parseval on the torus shows that the integer translates of \(\phi\) are orthonormal.

Let \(V_j\) be the closed span of \(2^{j/2}\phi(2^j\cdot-k)\), \(k\in\mathbb Z\). The refinement equation makes \(V_j\subset V_{j+1}\). The Fourier model of \(V_1\) consists of the functions \(\Phi(\xi/2)F(\xi/2)\) for one-periodic \(F\in L^2([0,1])\), with squared norm \(2\|F\|_2^2\) by \(P=1\). In this model \(V_0\) uses \(F(t)=m(t)A(2t)\), where \(A\) is one-periodic, and the translates of \(\psi\) span the space using \(F(t)=m_1(t)B(2t)\). For \(t\in[0,1/2]\) the two columns
\[
  \begin{pmatrix}m(t)\\m(t+1/2)\end{pmatrix},
  \qquad
  e^{2\pi it}\begin{pmatrix}m(t+1/2)\\-m(t)\end{pmatrix}
\]
constitute an orthonormal basis of \(\mathbb C^2\). Consequently, every \(F\) has a unique such decomposition and its squared norm in the \(V_1\) model is \(\|A\|_2^2+\|B\|_2^2\). Thus the integer translates of \(\psi\) are an orthonormal basis of \(V_1\ominus V_0\).

The union of the \(V_j\) is dense and their intersection is zero. To check these last conditions directly, for \(f\) of compact Fourier support let \(Q_j\) be the orthogonal projection onto \(V_j\). A Fourier-series expansion of the coefficients in its orthonormal translated basis gives
\[
\|Q_j f\|^2
 =2^j\int_{-1/2}^{1/2}\bigg|\sum_{k\in\mathbb Z}
  \widehat f(2^j(t+k))\,\overline{\Phi(t+k)}\bigg|^2\,dt.
\]
For \(j\to+\infty\) only \(k=0\) remains on the centered torus and the resulting integral converges to \(\|f\|^2\), since \(\Phi(0)=1\). For \(j\to-\infty\), restrict first to \(f\) whose compact Fourier support lies away from zero, a dense class. At most \(O_f(1+2^{-j})\) summands occur for each \(t\), while \(|\Phi(t+k)|=O_{f,M}(2^{jM})\) for these summands, for every \(M\). Cauchy–Schwarz and the integral of the sum of \(|\widehat f(2^j(t+k))|^2\) give \(\|Q_j f\|^2=O_{f,M}((1+2^{-j})2^{2jM})\|f\|^2\to0\), taking \(M\ge1\). Density and contraction give the two projection limits on all of \(L^2\). Dilating the orthogonal decomposition of \(V_1\) now gives the asserted orthonormal wavelet basis.

## 4. There are nonzero frequencies at arbitrarily large scales

For even positive integers \(J\) put \(x_J=2^J/3+\delta\). At the \(J\)th factor of \(\Phi(x_J)\) the argument is \(1/3+2^{-J}\delta\). Its first \(J-1\) doubling iterates modulo one are \(1/3+2^{l-J}\delta\) or \(2/3+2^{l-J}\delta\) according to parity, strictly inside the corresponding positivity arms in (1) since \(\delta<a-1/3\). Factors after the \(J\)th have positive argument less than \(1/4\). Hence \(\Phi(x_J)>0\). Since \(J\) is even, \(\{x_J\}=1/3+\delta\) and \(m(x_J+1/2)>0\), so
\[
  \Psi(2x_J)=m_1(x_J)\Phi(x_J)\ne0.
\]
The frequencies \(2x_J\) tend to infinity and \(\Psi\) is continuous, so this means positive-measure nonzero pieces arbitrarily far out, not just values on a null set. Hermitian symmetry gives unbounded support also to the left.

## 5. Prior scope

- [Bownik–Rzeszotnik, *Open problems in wavelet theory*, Problem 3.6, arXiv:1905.08230, PDF p.13](https://arxiv.org/pdf/1905.08230#page=13) asks whether the Fourier transform of an orthonormal Schwartz wavelet is necessarily compactly supported. The same question appears as item 1 on [Bownik's Winter 2003 course sheet, p.2](https://pages.uoregon.edu/mbownik/teach/umich/hw3.650w03.pdf#page=2). This construction answers that exact question negatively, not the separate arbitrary-dilation Meyer-existence Problem 3.5.
- Quadrature-mirror filter construction, refinement, and orthogonal splitting are standard multiresolution tools, used here with a mask that is positive on both sides of a flat zero at each point of a periodic doubling orbit; no claim of inventing filter-based wavelets. The classical Schwartz Meyer wavelet is band-limited. Known minimal-frequency-support wavelets with unbounded measure-theoretic support do not supply Schwartz examples: their Fourier magnitudes are indicators, so a nonzero such magnitude cannot be continuous on the connected line.
- Targeted searches for Schwartz orthonormal wavelets with noncompact or unbounded Fourier support (including non-MRA constructions) and for updates to Problem 3.6 located no equivalent construction. This priority assessment is separate from the proof above.
