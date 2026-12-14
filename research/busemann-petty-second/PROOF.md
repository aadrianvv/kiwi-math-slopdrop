# The second Busemann–Petty minimization under signed permutations

Research draft. Proposed proof, pending independent review. The primary result uses the sharp symmetric slicing theorem in [the one-block draft](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/da0284ecf24f032ef8fa660d3462309145ba77f8/research/sharp-cube-free-axis/PROOF.md), including its finite certificate. It is a dependence on another proposed proof.

## 1. The functional and result

For a convex body \(K=-K\subset\mathbb R^n\) define
\[
 {\cal B}(K)=|K|^{1-n}\int_{S^{n-1}}|K\cap u^\perp|_{n-1}^{\,n}\,d\sigma(u),
\]
where \(\sigma\) is uniform **probability**, so this is the [Busemann–Petty (1956) Problem 2](https://doi.org/10.7146/math.scand.a-10457) functional divided by the area of \(S^{n-1}\). Equivalently \({\cal B}(K)=|IK|/(\kappa_n |K|^{n-1})\), where \(IK\) is the intersection body and \(\kappa_n\) is unit-ball volume. This affine-invariant minimization asks for the reverse extremum from Busemann's classical upper bound. Here affine invariance means linear invariance with the symmetry center fixed: \(I(TK)=|\det T|T^{-t} IK\), by the section transformation formula.

A 1-symmetric body is invariant under coordinate sign changes and permutations. Let \(Q_n=[-1/2,1/2]^n\).

**Theorem 1.** As \(n\to\infty\),
\[
 \boxed{\quad\inf_{K\ {\rm 1\text{-}symmetric}}{\cal B}(K)
     \ \sim\ {\cal B}(Q_n)
     \ \sim\ e^{-9/20}\left(\frac6\pi\right)^{n/2}.\quad}        \tag{1}
\]
The equivalences are for the full functional, not its \(n\)-th root. We do not claim the exact finite-dimensional optimizer, or this lower bound without the symmetry hypothesis.

The correction factor is sensitive to fluctuations of the Euclidean radius. We prove the following rigidity statement, of independent interest.

**Theorem 2.** For \(X\) uniform in a volume-one 1-symmetric body write \(L^2=\mathbb E X_1^2\), so \(L\) is its isotropic constant. For arbitrary sequences of such bodies, if
\[
              1-\sqrt{12}\,L=o(n^{-1/2}),
\]
then
\[
             \frac{12|X|^2-n}{\sqrt n}
                           \ \Longrightarrow\ N(0,4/5).
 \tag{2}
\]
The scale is sharp: replacing little-oh by big-oh is false, even after centering at the actual expectation. No independence between the coordinates of \(X\) is assumed.

For orientation, the upper example uses the known cube section expansion in [Adamczak–Pivovarov–Simanjuntak, Theorem 3.5](https://arxiv.org/pdf/2206.14311#page=7). To take the growing \(n\)-th moments we control atypical directions separately. For the lower bound, sharp slicing plus a single Jensen estimate would get the exponential base but lose a constant factor. We recover it by conditioning on coordinates while tracking the remaining volume, conditional variance, and cumulative entropy losses.

## 2. One-dimensional input

For an even log-concave density \(p\) of variance \(\tau^2>0\) put \(x=12\tau^2\). Write \(H=-\int p\log p\) and \(H_{1+u}=-u^{-1}\log\int p^{1+u}\). For integers \(k\ge10\),
\[
 d=H_{1+2/k}-\tfrac12\log x \ \ge\ 0.                   \tag{3}
\]
Indeed \(H_{1+2/k}\ge H_{6/5}\) by moment convexity, and [Białobrzeski–Nayar, Theorem 1](https://arxiv.org/pdf/2108.10100#page=2) gives (3) at \(6/5\), with equality only for uniform densities, since \((6/5)^{10}>6\).

Here are uniform facts we use. For \(Y\) with density \(p\), the quantities
\[
 d,\quad \mathbb E|Y/\tau|^6,\quad {\rm Var}\log p(Y)
\]
are bounded by absolute constants, and \(0\le H-H_{1+2/k}\le C/k\). As \(d\to0\),
\[
             {\rm Var}\log p(Y)\to0,\qquad
             \mathbb E(Y/\tau)^4\to9/5.                          \tag{4}
\]
To justify them, scale to variance one. Even log-concave densities of variance one have an envelope \(Ce^{-c|y|}\): the central height \(M\) is bounded below by Chebyshev and bounded above since the drop to at most \(M/2\) by \(1/M\) gives a log-concave tail bound and variance \(O(M^{-2})\). Thus all the displayed moments are bounded, using \(z|\log z|^j\le C_j\sqrt z\) for \(0\le z\le C\) and \(j=1,2\). Taylor expansion of \(\log\int p^{1+u}\) at zero has uniformly bounded second derivative for \(0\le u\le1/5\): the numerator moments are bounded as above and the denominator is bounded below by Hölder on \([-2,2]\). This gives the entropy difference and bounds \(d\). Finally any sequence has a subsequence converging almost everywhere by monotonicity on each half-axis; the limit is an even log-concave density up to a null set, by closure of log-concavity under weak limits, with variance one by the envelope. When \(d\to0\), its order-\(6/5\) entropy attains equality in (3), by dominated convergence and monotonicity in the order. Thus it is uniform and the same envelope proves (4).

## 3. A stopped deficit process

Take a sequence as in Theorem 2. Reveal the coordinates in order and write \(\mathcal F_j=\sigma(X_1,\ldots,X_j)\). Conditional on these coordinates, the remaining \(m=n-j\) coordinates are uniform on a 1-symmetric body of dimension \(m\) and volume \(V_j>0\), almost surely. Define
\[
 v_j=V_j^{2/m},\qquad x_j=12\,\mathbb E(X_{j+1}^2\mid\mathcal F_j),
 \qquad B_j=m(v_j-x_j).
\]
By the [sharp 1-symmetric slicing inequality](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/da0284ecf24f032ef8fa660d3462309145ba77f8/research/sharp-cube-free-axis/PROOF.md),
\(B_j\ge0\). We have \(v_0=1\), \(B_0=o(\sqrt n)\).

Fix \(0<t<1\), put \(N=\lfloor tn\rfloor\), and for \(j<N\) let \(k=m-1\). The conditional density \(p_j\) of \(X_{j+1}\) is even log-concave; let \(d_j\) denote (3) for this density and this \(k\). Write \(\mathbb E_j\) for conditional expectation. By symmetry, \(\mathbb E_j x_{j+1}=x_j\). Since \(V_{j+1}=V_j p_j(X_{j+1})\), with \(u_j=\log(v_j/x_j)\) we have
\[
 \mathbb E_j v_{j+1}=v_j\exp((u_j-2d_j)/k).
\]
Consequently
\[
 \mathbb E_j B_{j+1}-B_j
   =v_j\big[k(\exp((u_j-2d_j)/k)-1)-1+e^{-u_j}\big].
 \tag{5}
\]

Choose a deterministic \(M_n\to\infty\) with \(B_0=o(M_n)\) and \(M_n=o(\sqrt n)\). Stop at the first \(j\le N\) with \(B_j\ge M_n\) or \(v_j\notin[1/2,2]\), taking \(\tau=N\) if there is no such \(j\). Before the stop \(0\le u_j\le C_t M_n/n\). Taylor expansion in (5), using \(d_j\) bounded and \(k\ge(1-t)n\), gives
\[
 \mathbb E_j B_{j+1}-B_j
     \le -\tfrac12 d_j+C_t M_n^2/n^2 .
\]
Indeed the linear \(u_j\) terms cancel and \(O(d_j^2/k)\) is absorbed by part of \(2d_j\). Summing with the predictable indicators \(1_{j<\tau}\) yields
\[
   \mathbb E B_\tau+\tfrac12 \mathbb E\sum_{j<\tau}d_j
        \le B_0+C_t M_n^2/n=o(M_n).                             \tag{6}
\]
In particular the probability of a stop with \(B_\tau\ge M_n\) tends to zero. Moreover by (4) and (6),
\[
 \mathbb E\sum_{j<\tau}
   \left[{\rm Var}_j\log p_j(X_{j+1})+
      \left|\mathbb E_j(X_{j+1}/\sqrt{x_j/12})^4-9/5\right|\right]
        =o(n).                                                    \tag{7}
\]
Indeed the summands are uniformly bounded and uniformly small when \(d_j\) is sufficiently small, and the expected number of larger deficits is \(o(n)\).

The exact log increment is
\[
 \log v_{j+1}-\log v_j
     =(\log v_j+2\log p_j(X_{j+1}))/k.
\]
Its conditional mean is \([u_j-2d_j+O(1/k)]/k\) by §2. On the stopped process, the sum of the absolute conditional means is \(o(n^{-1/2})\) in expectation by (6) and the bound on \(u_j\). The sum of the expected conditional variances is \(o(1/n)\) by (7). The martingale maximal inequality thus gives
\[
       \max_{j\le N}|\log v_{j\wedge\tau}|=o_{\mathbb P}(n^{-1/2}).
\]
This includes the actual step that could have triggered a volume stop. Together with (6) it proves the probability of either threshold being hit tends to zero. Since \(B_j=m(v_j-x_j)\), we obtain
\[
         \max_{j\le N}|x_j-1|=o_{\mathbb P}(n^{-1/2}).              \tag{8}
\]

## 4. Radius-square limit

For \(j<N\) put \(D_{j+1}=1_{j<\tau}(12X_{j+1}^2-x_j)\). These martingale differences have uniformly bounded conditional absolute third moments by §2 and \(x_j\le2\) before stopping. Equations (7)–(8) and the vanishing stop probability give
\[
           \frac1n\sum_{j<N}
             \mathbb E\left|\mathbb E_j D_{j+1}^2-4/5\right|
                     \longrightarrow0 .
\]
Here before stopping the conditional variance is \(x_j^2\) times the conditional standardized fourth moment minus \(x_j^2\); the stopped expression is bounded, so convergence in probability of the bounded errors suffices.

It follows that \(n^{-1/2}\sum_{j<N}D_{j+1}\) converges in law to \(N(0,4t/5)\): expand each conditional characteristic function at frequency \(\xi/\sqrt n\) to second order. The sum of expected absolute differences from \(\exp(-2\xi^2/(5n))\) is \(o(1)\), since the third-order errors sum to \(O_\xi(n^{-1/2})\). Telescope by conditioning first on the past of the last term. By (8) and the stop bound we conclude
\[
               n^{-1/2}\sum_{i\le N}(12X_i^2-1)
                        \ \Longrightarrow\ N(0,4t/5).
\]
By permutation symmetry the omitted tail has the same law as the corresponding prefix of length \(n-N\), so with the same normalization its limit for fixed \(t\) is \(N(0,4(1-t)/5)\). Rounding a length by one makes no difference by bounded first absolute moment. Sending \(t\uparrow1\) now proves (2); no independence of prefix and tail is needed.

For sharpness, intersect \(Q_n\) with the Euclidean ball \(|x|^2\le n/12\), and rescale to volume one. For the uniform cube the elementary central limit theorem gives (2), and the retained fraction tends to \(1/2\). Conditioning truncates the Gaussian limit to its negative half, also giving convergence of first moments by bounded second moments. The restoration of volume by a factor \(1+O(1/n)\) does not change this limit. Thus \(\sqrt{12}L\) has a deficit of order \(n^{-1/2}\), and neither centering yields a Gaussian limit.

## 5. Universal lower estimate and the correction

For any volume-one origin-symmetric body in isotropic position, i.e. \(\operatorname{Cov} X=L^2I\), polar integration or averaging the section radial formula gives
\[
 \int A(u)\,d\sigma(u)
   =\frac{(n-1)\kappa_{n-1}}{n\kappa_n}\mathbb E |X|^{-1},
      \qquad A(u)=|K\cap u^\perp|_{n-1}.
\]
Put \(Y=|X|^2/(nL^2)\), so \(\mathbb E Y=1\). With \(\Lambda=\sqrt{6/\pi}\), this says
\[
 \frac{\int A\,d\sigma}{\Lambda}
      =\frac1{\sqrt{12}L}
        \left(1-\frac{3}{4n}+O(n^{-2})\right)\mathbb E Y^{-1/2},
 \tag{9}
\]
by Stirling applied to \(\Gamma(1+n/2)/\Gamma((n+1)/2)\).

For 1-symmetric bodies \(1/(\sqrt{12}L)\ge1\), and Jensen gives \(\mathbb E Y^{-1/2}\ge1\). Therefore along any sequence with \({\cal B}(K)/\Lambda^n\) bounded above we must have \(1-\sqrt{12}L=O(1/n)\), by (9) and \({\cal B}(K)\ge(\int A\,d\sigma)^n\). Thus (2) applies and \(\sqrt n(Y-1)\Rightarrow N(0,4/5)\). Convexity and Taylor expansion give
\[
 \liminf n\left(\mathbb E Y^{-1/2}-1\right)
      =\liminf n\mathbb E\big[Y^{-1/2}-1+(Y-1)/2\big]
      \ \ge\ \tfrac38\cdot\tfrac45=\tfrac3{10}.
\]
Indeed the integrand in brackets is nonnegative, so one may restrict first to \(|\sqrt n(Y-1)|\le C\) and then let \(C\to\infty\). This one-sided argument does not require uniform integrability of the inverse radius. Substitution into (9), again using Jensen for the \(n\)-th moment, proves
\[
           \liminf {\cal B}(K)/\Lambda^n
                          \ge \exp(-3/4+3/10)=e^{-9/20}.
\]
This gives the claimed lower bound by subsequences.

## 6. The cube: atypical directions at the \(n\)-th moment scale

For \(K=Q_n\), [Adamczak–Pivovarov–Simanjuntak, Theorem 3.5](https://arxiv.org/pdf/2206.14311#page=7) at \(x=0\) gives
\[
        A(u)/\Lambda=1-\frac9{20n}+O_{\mathbb P}(n^{-3/2})
\]
for uniform \(u\). Their variable \(2^{-n}|[-1,1]^n\cap u^\perp|_{n-1}\) is \(A(u)/2\). Thus \((A/\Lambda)^n\to e^{-9/20}\) in probability. We justify passage to expectation.

On \(\max |u_i|\ge1/3\), [Ball's cube-slicing bound](https://arxiv.org/pdf/2109.03946#page=1) gives \(A\le\sqrt2\). The probability of this set is \(O(n^{3/2}(8/9)^{(n-3)/2})\) by the one-coordinate spherical density and a union bound. Thus its contribution after normalization is \(o(1)\), since \((2/\Lambda^2)(8/9)=8\pi/27<1\).

On the complement \(A\le\Lambda\). In fact Fourier inversion for the sum of independent uniforms with coefficients \(u_i\), followed by Hölder with exponents \(p_i=u_i^{-2}\) (zero coordinates omitted), gives
\[
 A\le\prod_i\left(\frac{\sqrt{p_i}}{\pi}
          \int_\mathbb R |\sin z/z|^{p_i}\,dz\right)^{1/p_i}.
\]
For \(p\ge9\) the integral is bounded by \(\sqrt{6\pi/p}\). To check, on \(0\le z<\pi\) the Euler product implies \(\sin z/z\le\exp(-z^2/6-z^4/180)\) by \(\log(1-y)\le-y-y^2/2\). Compared with the positive-half Gaussian integral, the saving on \(1/\sqrt p\le z\le2/\sqrt p\) alone is at least \(e^{-2/3}/(360p^{3/2})\), since \(1-e^{-1/(180p)}\ge1/(360p)\). This exceeds the omitted positive tail bound \(\pi^{1-p}/(p-1)\) at \(p=9\), and the ratio of the tail bound to this saving decreases thereafter. Reflect to the negative half-line.

Bounded convergence on the complement (extending by zero on the exceptional directions), together with the exceptional-set estimate, proves (1).
