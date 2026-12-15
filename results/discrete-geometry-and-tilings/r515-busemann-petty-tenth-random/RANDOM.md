# Exact area contraction onto most planes of fixed codimension

> **Verification campaign (2026-12):** VERIFIED (internal review) — [report](../../../review/reports/r515.md). This is not peer review or formal verification.

Research manuscript. [Proof and literature review](../../../review/reports/r515.md).

## 1. Scope

Let \(K=-K\subset\mathbb R^n\) be a convex body, viewed as the unit ball of a norm. A linear projection \(P\) onto a \(k\)-plane \(L\) is **area contracting** if for every \(k\)-plane \(M\)
\[
       |\det(P|_M)|\,|K\cap M|_k\le |K\cap L|_k .
 \tag{1}
\]
Here the determinant is taken from \(M\) to \(L\) in Euclidean orthonormal bases. This is contraction of Busemann–Hausdorff \(k\)-area: the density on \(M\) relative to Euclidean volume is \(\kappa_k/|K\cap M|_k\), where \(\kappa_k\) denotes Euclidean unit-ball volume. In particular the pullback of either oriented normalized volume form on \(L\) is a decomposable calibration. It gives the supporting linear functional at the corresponding simple \(k\)-vector in [Busemann–Petty (1956), Problem 10, pp. 93–94](https://journals.msp.org/mscand/article/download/2869/2868/2900#page=6). This concerns the volumes of **sections**, not a requirement that the projection of the entire unit ball have volume at most \(|K\cap L|_k\).

**Theorem.** Fix a positive integer \(r\). Put \(k=n-r\), and put \(K\) in isotropic position, meaning that its uniform probability law has covariance \(I_n\). With probability \(1-o(1)\) for a Haar random \(k\)-plane \(L\), there is a linear projection \(P\) onto \(L\) satisfying (1), strictly for every \(M\ne L\). The error probability is uniform over \(K\) as \(n\to\infty\).

Thus the inequality is exact, simultaneously against all competitors for each successful target. The conclusion is partial: it need not cover every target plane for the same body. The result does not assert a global norm extension for arbitrary norms, nor address a proportional range of codimensions.

For background, Busemann's theorem gives area-contracting projections for hyperplanes; see [De Pauw–Vasilyev, Theorem 5.5](https://www.numdam.org/item/10.5802/aif.3550.pdf#page=26). [Burago–Ivanov (2012), Theorem 1](https://arxiv.org/pdf/1204.1543#page=3) proved convex extension in area dimension two, which need not use a single projection. [Vasilyev, Theorems 1–2](https://arxiv.org/pdf/2203.17160v4#page=5) gives two-dimensional counterexamples to projection contraction at specified planes, and proves convex extension in real codimension two for complex normed spaces. [Goel’s December 2026 paper on three-dimensional area in \(L_p\)](https://hexagonmath.org/2612.00934v1) concerns a fixed area dimension and specified space classes. The exact cube ceiling in his [companion paper, Theorem 2.3](https://hexagonmath.org/pdf/2612.01097v1#page=8) concerns the ratio of the central section volume to the minimum volume of a projection of the **whole** cube. The same theorem obtains simple-covector pullback calibrations at the named diagonal and octahedral-product cube planes, despite that ceiling. Neither result is an estimate of the Haar proportion of planes satisfying (1) for arbitrary bodies. [Eldan–Klartag](https://arxiv.org/abs/0708.2513) already give pointwise Gaussian approximations of typical low-dimensional marginals. The argument below controls perturbations chosen after the normal frame, as needed for exact contraction. Its Gaussian perturbation of polynomial slots is of the same type as in the work on the seventh problem; details are included. All constants may depend on fixed \(r\) and indicated fixed auxiliary parameters, not on \(K\) or \(n\).

## 2. Normal frames and analytic preliminaries

Write \(X\) for a uniform point in \(K\), \(\mu\) for its law, and
\(\varphi(y)=\mathbb E e^{i\langle y,X\rangle}\), real by symmetry. For a real \(r\times n\) matrix \(S\) of full row rank, \(p_S\) denotes the density of \(SX\), continuous in the interior of its support. By linear coarea
\[
            p_S(0)=\frac{|K\cap\ker S|_{n-r}}
                              {|K|\sqrt{\det(SS^{\mathsf T})}} .
\]
Take \(E\) with orthonormal rows and \(L=\ker E\). We seek a right inverse \(W\) of \(E\), of size \(n\times r\), such that
\[
                |\det(SW)|\,p_S(0)\le p_E(0)
                           \quad\text{for every full-rank }S .
 \tag{2}
\]
Indeed, put \(P=I-WE\). For \(S\) with orthonormal rows and \(M=\ker S\), one has \(|\det(P|_M)|=|\det(SW)|\). To see this, complete an orthonormal basis matrix \(B_M\) for \(M\) by the columns of \(W\) and take absolute determinants. In coordinates adapted to \(M\) the result is \(|\det(SW)|\); replacing \(B_M\) by \(PB_M\) does not change the determinant, and in coordinates adapted to \(L\) the result is \(|\det(P|_M)|\) since \(EW=I\). This proves the assertion. Left row operations by an invertible matrix on \(S\) leave the product in (2) unchanged.

We recall some estimates used throughout.

* Fixed-dimensional isotropic even log-concave densities are bounded above and bounded below on a common neighborhood of zero, and are uniformly Lipschitz on a smaller such neighborhood. These bounds persist when the covariance eigenvalues are uniformly bounded above and below. Here is one proof in fixed dimension \(d\). Write \(M\) for the maximum at zero and \(B\) for the symmetric \(M/e\) superlevel body (taking closure). Outside \(B\), the density is at most \(M e^{-\|x\|_B}\), by log-concavity on rays. Integration and the bound inside give \(M|B|\asymp_d1\), and the second moments in each direction \(u\) are comparable to \(h_B(u)^2\): for the lower bound use a half-scale copy of the nonnegative half of \(B\) towards a support point. The stated comparability follows by the covariance bounds and concavity of the logarithm. In particular in dimension one
\(\mathbb E|\langle v,X\rangle|^j\le C^j j!\) for unit \(v\).
* We use [Klartag's Poincaré bound](https://arxiv.org/pdf/2303.14938#page=3) in the form \({\rm Var}\,g(X)\le C\log(en)\,\mathbb E|\nabla g(X)|^2\), and [Klartag–Lehec's slicing bound](https://arxiv.org/pdf/2412.15044#page=3), giving \(|K|\ge c^n\). Also \(K\subset C n B_2^n\), since a fraction bounded below of the volume has projection at least \(h_K(u)/n\) in direction \(u\): contract the nonnegative half towards a support point by ratio \(1-1/n\), then use isotropy.
* Tensor norms are Hilbert–Schmidt unless indicated. If \(Y\) is a centered random vector with covariance \(F\le C I\), Poincaré constant \(P\) and one-dimensional moments bounded by \(C^j j!\), we will apply the polynomial estimate below. No lower covariance bound on \(Y\) is needed.

## 3. A random-direction polynomial estimate

Suppose \(P\le C\log(en)\) in the preceding assumptions. For \(j\ge1\) and vectors \(v_i\) in the unit ball define
\[
 T_j(v_1,\ldots,v_j)=
   \mathbb E\!\left[Y\prod_i\langle v_i,Y\rangle\right]
     -\sum_i Fv_i\ \mathbb E\!\prod_{l\ne i}\langle v_l,Y\rangle .
\]
If \(\theta\) is uniform on the sphere and \(B\) is deterministic of operator norm at most 2, then for absolute constants \(c_0,c_1>0\)
\[
 \mathbb E_\theta\sup_{|v_i|\le1}
       |\langle\theta,B T_j(v_1,\ldots,v_j)\rangle|
          \le n^{-c_1},
       \quad 1\le j\le c_0\log n/\log\log n .
 \tag{3}
\]
This holds uniformly with the fixed constants in the assumptions.

To prove it write \(D_j=(Cj)^{Cj}\), allowing adjustment of the absolute \(C\). The image has radius at most \(D_j\) by testing against a unit vector and using Hölder. With one argument free, the squared Hilbert–Schmidt norm is at most \(D_j\log(en)\). Indeed the moment term combined with the correction for that argument is
\(\mathbb E[(YY^{\mathsf T}-F)\prod_{l\ne i}\langle v_l,Y\rangle]\). Test against a matrix of Hilbert–Schmidt norm one and apply Poincaré to the quadratic form (the gradient has bounded second moment); the remaining terms have rank at most one each. With \(b\ge2\) arguments free the squared tensor norm, including output, is at most \(D_j n^{(b+1)/2}\). For the moment term this follows by contracting two independent copies with one another in the \(b+1\) free indices. For \(Y'\) independent with the same law, conditioning and the one-dimensional estimates give
\(\mathbb E|\langle Y,Y'\rangle|^{2(b+1)}\le D_j n^{b+1}\); use Cauchy–Schwarz for the remaining factors. In a correction for a free argument one uses \(b-1\) free indices in the moment term instead, and \(\|F\|_{\rm HS}^2\le Cn\); a correction for a fixed argument has \(b\) free indices and a bounded vector.

Perturb the \(j\) inputs independently by Gaussian vectors of covariance \(s^2 I\), \(s^2=n^{-7/8}\). The expected squared displacement of \(BT_j\) is at most
\[
 D_j\left(s^2\log(en)+\sum_{b=2}^j s^{2b} n^{(b+1)/2}\right)
                     \le D_j n^{-1/4}.
\]
Terms from different nonempty subsets of perturbed slots are orthogonal in \(L^2\); the binomial factors are absorbed in \(D_j\). Choose \(c_0\) small enough that \(D_j\le n^{1/64}\). The preimage of the ball of radius \(n^{-1/16}\) about any given output therefore has probability at least \(1/2\) for these Gaussians centered at the inputs. Under the centered Gaussian law on all slots the same probability is at least \(\tfrac14\exp(-j/s^2)\), by Cauchy–Schwarz and the second moment of the shifted likelihood ratio. The map is multilinear on the whole product space. Disjointness gives a \(4n^{-1/16}\)-net for the image of the product of unit balls with at most \(4\exp(j n^{7/8})\) points. Take the Gaussian maximum over the net, divide by the mean standard Gaussian length and add the net radius. The result is at most \(C D_j\sqrt j\, n^{-1/16}+4n^{-1/16}\), proving (3).

A first consequence is the following form of joint Gaussian approximation. For Haar orthonormal rows \(E\) of size \(r\times n\), uniformly over all orthonormal rows \(H\) of the same size perpendicular to the rows of \(E\),
\[
 d_{\rm BL}\big({\cal L}(EX,HX),\,
               N(0,I_r)\otimes{\cal L}(HX)\big)
                  \longrightarrow0\quad\text{in probability over }E .
 \tag{4}
\]
The metric is bounded-Lipschitz distance. Apply (3) with \(Y=X,B=I\) to each row of \(E\) and every fixed degree. If (4) failed, diagonal extraction would give deterministic failing frames along which all these row errors tend to zero. Select corresponding \(H\) and pass to a weak limit of the joint laws, using isotropy and fixed dimension. Moments converge and determine the limiting law by the uniform one-dimensional exponential tails. Testing with \(v_i\) chosen from the rows gives Gaussian integration by parts on every monomial in the first \(r\) coordinates, including mixed monomials with the last \(r\), because \(F=I\) and all rows are orthonormal. The constant test follows by centering. Induction on first-coordinate degrees gives exactly the moments of a standard Gaussian independent of the limiting last \(r\) coordinates, a contradiction.

## 4. Fourier decay with a bounded adversarial shift

We claim that for each fixed \(A>0\), with \(\theta\) uniform on the sphere,
\[
  \mathbb E_\theta\sup_{|v|\le A} |\varphi(t\theta+v)|
        \le C_A\left(e^{-c t^2}+n^{-c_2}(1+t^2)\right),
                       \qquad t\ge0,
 \tag{5}
\]
for some \(c_2>0\). This is useful through a small power of the dimension. In §5 we use a different estimate at higher frequencies.

### 4.1. Conditional process

Use the Föllmer process, or equivalently a Brownian bridge to \(X\), and write \(Y_s\) for its coordinate process, \(0\le s\le1\). We give the facts needed about this representation. Tilt Wiener measure by \(d\mu/d\gamma_n\) at the endpoint, where \(\gamma_n\) is standard Gaussian. The endpoint \(Y_1=X\) then has law \(\mu\), and \(Y_s\) has law \(sX+\sqrt{s(1-s)}G\) with \(G\) independent standard Gaussian. Given the path up to \(s\), the conditional law of \(X\) is proportional to
\[
            \exp\!\left(\frac{Y_s\cdot x}{1-s}
                         -\frac{s|x|^2}{2(1-s)}\right)d\mu(x).
 \tag{6}
\]
Denote conditional expectation by \(\mathbb E_s\) and put
\[
    M_s=\mathbb E_s X,\qquad U_s=(X-M_s)/\sqrt{1-s},
    \qquad F_s=\mathbb E_s U_s U_s^{\mathsf T},\qquad
    Z_s(v)=\mathbb E_s e^{i v\cdot X}.
\]
For \(s<1\), under the tilted law and for a Brownian motion \(B_s\) in the path filtration,
\[
 dM_s=F_s\,dB_s,\qquad
 dZ_s(v)=b_s(v)\cdot dB_s,\qquad
 b_s(v)=\frac{\mathbb E_s[U_s e^{iv\cdot X}]}{\sqrt{1-s}} .
 \tag{7}
\]
Indeed the density process is the backward heat convolution of the endpoint tilt. Girsanov's theorem gives the Brownian part of \(Y_s\), and differentiation of the conditional expectation in (6) gives the displayed diffusion coefficients. The drift terms vanish by the martingale property. All these steps may first be taken on compact intervals inside \([0,1)\); compact support makes all conditional differentiations there legitimate. The two martingales converge in \(L^2\) at 1. This use of the standard Föllmer representation is related to [Eldan–Mikulincer, §§2–3](https://arxiv.org/abs/1903.07140).

We use only \(1/2\le s<1\) hereafter. By (6) the conditional law of \(U_s\) is \(s\)-strongly log-concave. Thus \(F_s\le2I\), its Poincaré constant is at most 2, and its unit projections have absolute moments of order \(j\) at most \((C\sqrt j)^j\). These follow from the Brascamp–Lieb variance inequality (also for the exponential tilts of the law, giving the subgaussian bound by twice integrating the second derivative of the log-mgf). The inequality for a Gaussian restricted to a convex body follows as usual by convex potential approximation.

### 4.2. Two replacements

First, for some absolute \(c_3>0\), uniformly in \(s\),
\[
 \mathbb E_\theta\mathbb E\sup_{|v|\le A}
   \left|\theta^{\mathsf T}F_s
        \big(b_s(v)-i F_s v Z_s(v)\big)\right|
                     \le C_A n^{-c_3}.
 \tag{8}
\]
Here and in all such expectations \(\theta\) is independent of the process. Condition on \(Y_s\); expand the exponential in \(U_s\), factoring out \(e^{iv\cdot M_s}\). The vector in parentheses divided by this phase is
\[
     \sum_{j\ge1}\frac{i^j(1-s)^{(j-1)/2}}{j!}
                    T_j(v,\ldots,v)
\]
for the conditional centered random vector \(U_s\) of covariance \(F_s\). Apply (3) with \(B=F_s\) conditionally for \(j\le c_0\log n/\log\log n\). The remaining terms, including their coefficients, have norm at most \((C A/\sqrt j)^j\), by the conditional subgaussian moments, testing the output in any unit direction. Their sum is at most \(C_A n^{-c_3}\) for sufficiently small \(c_3>0\). This also justifies the expansion.

Second, put \(C_s=\mathbb E F_s^2\), \(D_s=F_s^2-C_s\). We will need
\[
 \mathbb E_\theta\sup_{|v|\le1}\mathbb E|\theta^{\mathsf T}D_s v|
          \le C\left(\frac{\log(en)}{n(1-s)}\right)^{1/4}.
 \tag{9}
\]
For any deterministic matrix \(Q\) of Hilbert–Schmidt norm one,
\[
        {\rm Var}\,{\rm tr}(QF_s^2)\le C\log(en)/(1-s).
\]
Indeed the derivative of \(F_s\) in a unit spatial direction \(a\) at \(Y_s\) is
\((1-s)^{-1/2}\mathbb E_s[U_s U_s^{\mathsf T}\langle a,U_s\rangle]\), by (6). Its Hilbert–Schmidt norm is at most \(C(1-s)^{-1/2}\): test the third moment against a unit matrix, use conditional Poincaré on the quadratic form and Cauchy–Schwarz. Since \(\|F_s\|_{\rm op}\le2\), this bounds the gradient of the scalar trace up to a constant. The law of \(Y_s\) has Poincaré constant at most \(C\log(en)\) by its representation above and tensorization. This proves the variance bound.

For \(Q_\theta=\mathbb E[D_s\theta\theta^{\mathsf T}D_s]\) the supremum inside (9) is at most \(({\rm tr}\,Q_\theta^2)^{1/4}\) by Cauchy–Schwarz. Using an independent copy \(D_s'\), the spherical fourth moment gives
\[
 \begin{split}
 \mathbb E_\theta{\rm tr}\,Q_\theta^2
      &=\mathbb E_{\theta,D_s,D_s'}(\theta^{\mathsf T}D_s D_s'\theta)^2\\
      &\le n^{-2}\mathbb E\left[({\rm tr}\,D_sD_s')^2
                          +2\|D_s D_s'\|_{\rm HS}^2\right]
       \le \frac{C\log(en)}{n(1-s)} .
 \end{split}
\]
For the trace use the variance bound with the other matrix frozen, and for the remaining factors use the uniform operator bounds. Jensen proves (9). Note that the supremum in (9) is **outside** the path expectation.

### 4.3. Damping over the terminal time interval

There is a fixed positive terminal covariance mass:
\[
             {\rm tr}\int_{1/2}^1 C_s\,ds
                       =\mathbb E|X-M_{1/2}|^2\ge c n .
 \tag{10}
\]
The equality follows from (7). For the lower bound, conditioning on \(Y_{1/2}\) is equivalent to observing \(X+G\). By the entropy chain rule
\[
 h(X\,|\,X+G)=\log |K|+h(G)-h(X+G)\ge-Cn
\]
using \(|K|\ge c^n\) and the Gaussian upper bound on differential entropy at covariance \(2I\). For each posterior the Gaussian entropy upper bound in terms of its average variance, then Jensen, give
\(h(X\,|\,X+G)\le(n/2)\log(2\pi e\,\mathbb E|X-M_{1/2}|^2/n)\), as required.

For \(U(s)=\mathbb E[e^{it\theta\cdot M_s}Z_s(v)]\), Itô's formula and (7) yield
\[
 U'(s)=-\left(\tfrac12 t^2\theta^{\mathsf T} C_s\theta
                  +t\theta^{\mathsf T} C_s v\right)U(s)
                        +{\cal E}_s(t,\theta,v) .
\]
The first term comes from the quadratic variation of the exponential and the second from the cross variation with \(Z_s\); in the latter \(i\,t\) multiplies \(i F_s v Z_s\) after (8). Equations (8)–(9) imply
\[
      \int_{1/2}^1\mathbb E_\theta\sup_{|v|\le A}
                          |{\cal E}_s|\,ds
                 \le C_A (t+t^2)n^{-c_2}.
\]
Indeed (9) controls also \(v=\theta\) for each fixed \(\theta\). In both terms the remaining path multipliers have modulus at most one, so no supremum inside the path expectation is required for (9).

Since \(0\le C_s\le4I\), the coefficient in parentheses is at least
\(\tfrac14 t^2\theta^{\mathsf T} C_s\theta-C A^2\).
By (10) and the spherical second and fourth moments, outside a set of directions of probability \(O(1/n)\), \(\theta^{\mathsf T}(\int_{1/2}^1 C_s\,ds)\theta\ge c\). Solving the scalar differential equation up to 1 therefore bounds the homogeneous contribution by \(C_A e^{-ct^2}\) off that set and by \(C_A\) everywhere. The propagator on the error term is bounded by \(C_A\) on all subintervals. Since \(U(1)=\varphi(t\theta+v)\), this proves (5).

## 5. Integrability of the shifted Fourier tails

For fixed \(A\ge0\), set
\[
  H_A(y)=\sup_{|v|\le A}
      \left(|\varphi(y+v)|+|\nabla\varphi(y+v)|
                           +\|\nabla^2\varphi(y+v)\|_{\rm op}\right).
\]
We prove
\[
          \lim_{M\to\infty}\limsup_{n\to\infty}
          \mathbb E_\theta\int_M^\infty t^{r+2} H_A(t\theta)\,dt=0 .
 \tag{11}
\]
All estimates are uniform in the isotropic body. First, all directional derivatives of order \(j\) of \(\varphi\) on real lines in unit directions are bounded in absolute value by \(C^j j!\), by §2. In particular \(H_A\le C\). If the supremum of \(|\varphi|\) in the ball of radius \(A+1\) at \(y\) is \(d\), then
\[
                              H_A(y)\le C d^{1/3}.
 \tag{12}
\]
Use symmetric first and second differences in each unit direction with step \(d^{1/3}\) and the third derivative bound; use a limit for \(d=0\). By (5), Jensen and (12), the portion of (11) up to \(n^\delta\) has the required limit for sufficiently small fixed \(\delta>0\), say \(\delta(r+5)<c_2/4\).

For larger frequencies we show, for arbitrary fixed \(N\), that for \(G\) standard Gaussian
\[
       \mathbb E_G H_A(tG/\sqrt n)\le C_{A,N}t^{-N}
                            \qquad(t\ge n^\delta/2)
 \tag{13}
\]
in all sufficiently large dimensions.

We first handle the supremum of \(|\varphi|\) over shifts of a small absolute radius \(a>0\). Let \(Y\) be an independent copy of \(X\). By Gaussian integration and \(|X|,|Y|\le C n\), for \(j\ge0\) and \(t\le C_0\sqrt n\),
\[
 \begin{split}
 \mathbb E_G\|\nabla^j\varphi(tG/\sqrt n)\|_{\rm HS}^2
 &=\mathbb E_{X,Y}\left[\langle X,Y\rangle^j
                    e^{-t^2|X-Y|^2/(2n)}\right]\\
 &\le C(C n)^{2j} e^{-c t^2}.
 \end{split}
\]
For the last bound use \(\mathbb P(|X-Y|\le c_*\sqrt n)\le 2^{-n}\) at sufficiently small fixed \(c_*\), by the density bound; \(c\) may depend on \(C_0\). For \(t>C_0\sqrt n\), bounding the Gaussian density by its maximum and using Plancherel gives instead
\[
       \mathbb E_G\|\nabla^j\varphi(tG/\sqrt n)\|_{\rm HS}^2
                  \le (C n)^{2j}(C\sqrt n/t)^n .
\]
Indeed the Fourier-side integral divided by \((2\pi)^n\) is \(\int_K |x|^{2j}dx/|K|^2\). Choose \(C_0\) greater than twice the constant inside the last parenthesis.

Take \(a>0\) so small that the real-line Taylor remainder through order \(l-1\) at shifts of length at most \(a\) is at most \(2^{-l}\). For any prescribed power \(N'\) take \(l=\lceil C_{N'}\log t\rceil\). The expected supremum on this small ball is bounded by \(2^{-l}\) plus the sum of the \(l\) expected derivative norms just bounded, weighted by \(a^j/j!\). This is \(O(t^{-N'})\) for \(t\ge n^\delta/2\) in large dimension: up to \(C_0\sqrt n\), \(\exp(O_{N'}(\log t\log n))\) is absorbed by \(e^{-c t^2/2}\); beyond that endpoint, the logarithm of the bound has a negative term \(-(n/2)\log(t/(C\sqrt n))\) dominating \(O_{N'}(\log t\log n)\) uniformly, including at the endpoint.

To extend to shifts up to \(A+1\), there are constants \(C_A,b_A>0\) such that the supremum there is at most \(C_A d_0^{b_A}\) if the small-ball supremum is \(d_0\). Here are details to ensure dimension-independent continuation. Along any ray let a length-\(a\) interval have supremum \(d_1\). Interpolate at \(l\ge2\) equispaced nodes in that interval. On the next length-\(a\) interval the sum of absolute Lagrange coefficients is at most \((4e)^{l-1}\), by the spacing \(a/(l-1)\), numerator distances at most \(2a\), and the binomial sum. The interpolation error is at most \((2Ca)^l\) by the derivative bound. Decrease \(a\) so \(2Ca\le1/2\). Choosing \(l\) a small positive multiple of \(\log(1/d_1)\), rounded up and at least two, gives a bound \(C d_1^{b}\) for an absolute \(b>0\); if \(d_1=0\) let \(l\to\infty\). Iterate a fixed number of steps. Together with Jensen and (12), the arbitrary-power small-ball bound proves (13).

Finally, \(|G|/\sqrt n\) belongs to \([1/2,2]\) with probability tending to 1 and is independent of its direction. On this event change the integration variable by that factor in the integral from \(n^\delta\) to infinity in (11). It is then bounded by \(C_r\int_{n^\delta/2}^\infty t^{r+2}H_A(tG/\sqrt n)\,dt\). Integrate and apply (13) with \(N>r+4\) to finish (11).

## 6. Passage to good frames and a local upper bound

For a frame \(E\) and \(A\ge0\) define
\[
     I_{A,M}(E)=\int_{|z|\ge M}(1+|z|^2) H_A(E^{\mathsf T}z)\,dz,
                            \qquad z\in\mathbb R^r.
\]
By Haar invariance and (11), \(\lim_{M\to\infty}\limsup_n \mathbb E_E I_{A,M}(E)=0\). Suppose, seeking a contradiction, that the theorem fails on a sequence with failure probabilities bounded below by \(\eta>0\). We can select deterministic failing frames after passage to a subsequence such that (4) holds with error tending to zero and, for every fixed nonnegative integer \(A\),
\[
                  \lim_{M\to\infty}\limsup_n I_{A,M}(E)=0 .
 \tag{14}
\]
Indeed for each integer pair \(A,j\), \(j\ge1\), choose \(M_{A,j}\) so \(I_{A,M_{A,j}}>1/j\) has probability at most \(\eta 2^{-A-j-4}\) for all sufficiently large dimensions. Enforce successively longer finite lists along with (4) by diagonal selection and the union bound. The events are measurable; in particular existence of the strict calibrated projections in our proof can be tested by the explicit Fourier-defined choice below whenever the integrals converge, or one may use completion of Haar measure and the analytic-set projection theorem for the existential assertion. In the latter argument strictness away from the target is a countable family of strict maxima on compact sets excluding neighborhoods of the target.

We now work along any such selected sequence, suppressing dimension indices. Write \(b_r=(2\pi)^{-r/2}\). Uniformly in matrices \(F\) of size \(r\times n\) with \(FE^{\mathsf T}=0\), \(\|F\|_{\rm HS}\to0\), we will show
\[
        p_{E+F}(0)\le p_E(0)+{\cal L}_E(F)-c_r\|F\|_{\rm HS}^2 ,
                 \qquad \|{\cal L}_E\|=o(1),\qquad p_E(0)\to b_r .
 \tag{15}
\]
The inequality here means it holds eventually on every sequence of nonzero perturbations tending to zero. Define the linear functional
\[
        {\cal L}_E(F)=(2\pi)^{-r}\int_{\mathbb R^r}
          \nabla\varphi(E^{\mathsf T}z)\cdot F^{\mathsf T} z\,dz .
\]
For large dimensions the needed integrals without shifts are finite and uniformly bounded by (14) and \(H_0\le C\). Inversion gives the integral of \(\varphi(E^{\mathsf T}z)\) with the same prefactor for \(p_E(0)\). Equation (4) gives convergence of this last integral to \(b_r\) and of the linear functional to zero in norm. To see the latter, for unit Hilbert–Schmidt perturbations \(D\) with \(DE^{\mathsf T}=0\), write \(D=B H\) for orthonormal rows \(H\) perpendicular to \(E\), padding to \(r\) rows. Along any subsequence pass further so \(B\) converges and \(HX\) has a limiting law. Then (4) gives independence of the limiting \(EX\) and \(HX\); passage to first and second moments against bounded continuous functions is valid by fixed-dimensional exponential tails. Thus the first derivative integrand tends to zero for fixed \(z\). Use (14) for the tails. The same argument for unit \(D\) proves, for fixed \(z\),
\[
 \nabla^2\varphi(E^{\mathsf T}z)[D^{\mathsf T}z,D^{\mathsf T}z]
     =-e^{-|z|^2/2}|D^{\mathsf T}z|^2+o(1),
 \tag{16}
\]
using the covariance of \(HX\). The limit calculation is uniform over the choices of \(D\) by the subsequence argument.

We need an **upper** estimate for \(p_{E+F}(0)\) even if the Fourier transform on this perturbed plane is not integrable. For any even log-concave projection density \(p_*\) in dimension \(r\) of covariance between \(I\) and \(2I\),
\[
             p_*(0)\le 2p_*(y)-p_*(2y)+C_r |y|^2 .
 \tag{17}
\]
Near zero log-concavity gives \(p_*(0)\le p_*(y)^2/p_*(2y)\); the difference from \(2p_*(y)-p_*(2y)\) is at most \(C_r|y|^2\) by the uniform local estimates of §2. Outside that neighborhood use boundedness and increase \(C_r\). Densities can be taken in their usual log-concave versions; only almost-everywhere validity in \(y\) is needed.

Fix an even nonnegative Schwartz probability density \(\psi\) on \(\mathbb R^r\) whose Fourier transform is supported in the unit ball, obtained by squaring and normalizing a real Schwartz function of half that bandwidth. Write
\[
                w(y)=2\widehat\psi(y)-\widehat\psi(2y).
\]
It is bounded, supported in the unit ball, and \(|w(y)-1|\le C\min(|y|,|y|^2)\). Put \(l=\|F\|_{\rm HS}>0\), \(D=F/l\), and \(h=l/A\) for a fixed positive integer \(A\) to be chosen large. The covariance of \((E+F)X\) is \(I+FF^{\mathsf T}\). Integrate (17) against the law with density \(h^{-r}\psi(y/h)\); by Fourier inversion for the smoothing kernels,
\[
        p_{E+F}(0)\le (2\pi)^{-r}\int w(hz)
                 \varphi(E^{\mathsf T}z+F^{\mathsf T}z)\,dz+C_r h^2 .
 \tag{18}
\]
Taylor-expand the integrand in \(F\) to first order with integral second derivative remainder. For the constant term, removing \(w\) costs at most \(C h^2\) by (14) with \(A=0\) in that estimate. For the linear term, removing \(w\) costs at most \(C lh\), by its linear bound. Both constants are independent of the chosen smoothing parameter \(A\). In the remainder, divided by \(l^2\), the integrand before the prefactor is
\[
 w(hz)\int_0^1(1-s)
  \nabla^2\varphi(E^{\mathsf T}z+sF^{\mathsf T}z)
                  [D^{\mathsf T}z,D^{\mathsf T}z]\,ds .
\]
Throughout the support of \(w(hz)\), \(|F^{\mathsf T}z|\le A\). Thus (14) handles the tails **uniformly over all perturbations and all their intermediate shifts**. On bounded sets the shift in (16) changes the expression by \(o(1)\) by the bounded directional third moments, also valid for mixed derivatives by Hölder. By (16) and dominated convergence on those sets, then (14), the integral including its prefactor equals
\[
        -\tfrac12(2\pi)^{-r}\int e^{-|z|^2/2}
                   |D^{\mathsf T}z|^2 dz +o(1)=-b_r/2+o(1).
\]
Here \(\|D\|_{\rm HS}=1\); variation of \(D\) is harmless by the subsequence argument. Choose \(A\) large enough that the \(O(h^2+lh)\) errors are at most \(b_r l^2/8\), and then take large dimension. This proves (15), for example with \(c_r=b_r/4\).

## 7. The exact calibration

Choose the \(n\times r\) matrix \(B_E\) determined by
\[
         E B_E=0,\qquad
         {\rm tr}(F B_E)=-{\cal L}_E(F)/p_E(0)
                \quad(FE^{\mathsf T}=0).
\]
This is just the Hilbert–Schmidt representation of a linear functional on the indicated subspace; \(\|B_E\|_{\rm HS}=o(1)\). Set
\[
                          W=E^{\mathsf T}+B_E .
\]
Then \(EW=I\). For \(S=E+F\) as in (15),
\[
          \det(SW)=\det(I+F B_E)
                    =1-{\cal L}_E(F)/p_E(0)+o(\|F\|_{\rm HS}^2),
\]
positive for small perturbations, by expansion in fixed size \(r\). Multiply by (15). The linear terms cancel and the resulting strict upper bound is less than \(p_E(0)\) for all sufficiently large dimensions along any such sequence.

To conclude globally, suppose there are competitors violating strictness in (2) for arbitrarily large dimensions of the selected sequence. Choose them with orthonormal rows by the row invariance of (2), with \(\ker S\ne\ker E\). Pass to a subsequence with \(SE^{\mathsf T}\to P_0\). If \(P_0\) is singular then \(\det(SW)\to0\), while \(p_S(0)\le C_r\) by isotropy, impossible by (15). Otherwise change rows by \((SE^{\mathsf T})^{-1}\) to obtain
\[
         (SE^{\mathsf T})^{-1}S=E+F,\qquad FE^{\mathsf T}=0,
                 \qquad F\ne0,\qquad \|F\|_{\rm HS}\le C
\]
along the sequence. The case \(\|F\|_{\rm HS}\to0\) has just been excluded. Thus after extraction we have \(F=B H\) as before, \(B\to B_0\ne0\), and \(HX\) converges in law to some \(V\) with covariance \(I\). By (4), \((E+F)X\) converges in law to \(G_r+B_0 V\), where \(G_r\) is standard Gaussian independent of \(V\). The marginal densities at zero converge by the common local Lipschitz bound from §2, for example by averaging over a fixed small ball and then sending its radius to zero. Hence
\[
      p_{E+F}(0)\ \longrightarrow\
                         b_r\,\mathbb E e^{-|B_0 V|^2/2}< b_r .
\]
The strictness follows from the covariance and \(B_0\ne0\). But \(\det((E+F)W)\to1\), again a contradiction.

The chosen \(W\) therefore satisfies (2) strictly for every competing plane for all sufficiently large dimensions in the selected sequence. This contradicts the selection of failing frames. By §2 it gives the required projection, proving the theorem.
