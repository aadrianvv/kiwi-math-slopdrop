# The logarithmic perimeter excess of a random walk's centre-of-mass hull

This answers a nonzero-drift part of [Chang Xu's 2016 thesis, §7.3.3, printed pp. 85–86](https://stax.strath.ac.uk/downloads/7d278t309?locale=it#page=94), which asks about the perimeter and area of the hull of the **centre-of-mass process**, rather than the walk itself. For the perimeter we identify a nonzero logarithmic excess, an independent Gaussian fluctuation, and the precise one-end mechanism. [Lo–Wade, *On the centre of mass of a random walk*](https://arxiv.org/abs/1708.04470) already obtains the one-time CLT for the centre of mass; [Lo–McRedmond–Wallace](https://arxiv.org/abs/1810.06275) give the functional centre-of-mass invariance principle used by the macroscopic continuous-mapping argument, and [Cygan–Sandrić–Šebek–Wade, Theorem 3.4 and Appendix A](https://arxiv.org/abs/2307.10027) treat the distinct area iterated-logarithm law. None gives the logarithmic perimeter excess or its independent fluctuation below.

Let \(S_0=G_0=0\), \(S_k=\sum_{i\le k}X_i\), \(G_k=k^{-1}\sum_{j=1}^k S_j\), for iid planar steps with mean \(\mu\ne0\) and \(\mathbb E\|X_1\|^p<\infty\) for some \(p>2\). Use coordinates along \(\mu\) and orthogonal to it; put \(a=\|\mu\|/2\) and \(\sigma^2=\operatorname{Var}(X_{1,2})\). Let \(P_n\) and \(V_n\) be the perimeter and area of the hull of \(G_0,\dots,G_n\), using twice the length as the perimeter of a segment, and \(D_n=P_n-2\|G_n\|\).

Here are universal constants defined by a one-dimensional standard Brownian motion \(B\). Put \(A(t)=t^{-1}\int_0^t B(u)\,du\), with \(A(0)=0\), and \(U(s)=e^{-s}A(e^{2s})\) for \(s\in\mathbb R\). Define the stationary field
\[
 Y(s)=\sup_{z\in\mathbb R}\{e^z U(s+z)-e^{2z}\}
              +\sup_{z\in\mathbb R}\{-e^z U(s+z)-e^{2z}\},
 \qquad
 m=\mathbb E Y(0),\quad v=\int_{\mathbb R}\operatorname{Cov}(Y(0),Y(s))\,ds.
\]
Both \(m\) and \(v\) are finite and strictly positive. If \(\sigma>0\), then
\[
 \frac{D_n}{\log n}\longrightarrow c=\frac{\sigma^2}{2a}m
         \quad\text{a.s. and in }L^1,\qquad
 \frac{D_n-c\log n}{\sqrt{\log n}}\ \Rightarrow\
            N\!\left(0,\frac{\sigma^4}{2a^2}v\right).                            \tag{1}
\]
The Gaussian limit holds jointly with the centred walk's diffusive path limit and is independent of it. In particular with \(W\) the planar Brownian motion of the step covariance and \(\overline W(t)=t^{-1}\int_0^t W(u)\,du\), the joint macroscopic limits are
\[
 \frac{P_n-\|\mu\|n}{\sqrt n}\Rightarrow 2\overline W_1(1),\qquad
 n^{-3/2}V_n\Rightarrow
        \operatorname{area}\operatorname{conv}\{(at,\overline W_2(t)):0\le t\le1\}, \tag{2}
\]
and the Gaussian in (1) is independent of this pair. No convergence of the actual variances in (1) is claimed. If \(\sigma=0\) the process is collinear and \(D_n\) instead converges a.s. to \(-2\min_{k\ge0}G_{k,1}\).

## 1. Cauchy's formula leaves only the initial end

Write \(F_k=G_k-a(k+1)e_1\) for \(k\ge1\), and \(F_0=0\). Set \(R_n=\max_{j\le n}\|S_j-j\mu\|\); then \(|F_k|\le R_k\) and \(\|R_n\|_p\le C_p\sqrt n\) by the usual martingale maximal and moment inequalities. By the scalar iid law of the iterated logarithm in both coordinates, \(R_n=O(\sqrt{n\log\log n})\) a.s. for large \(n\). Also
\[
             F_{k+1}-F_k=\frac{S_{k+1}-(k+1)\mu-F_k}{k+1}\qquad(k\ge1).         \tag{3}
\]
For \(w\ge0\), \(\epsilon=\pm1\), put
\[
 M_n^\epsilon(w)=\max_{0\le k\le n}\bigl[\epsilon G_{k,2}-wG_{k,1}\bigr],
 \quad
 Q_n^\epsilon(w)=\max_{0\le k\le n}
       \bigl[\epsilon(G_{k,2}-G_{n,2})-w(G_{n,1}-G_{k,1})\bigr].
\]
Both are nonnegative. Integrating width in the right half-circle, using directions \((w,\pm1)/\sqrt{1+w^2}\), gives exactly
\[
             P_n-2G_{n,1}
                =\sum_{\epsilon=\pm1}\int_0^\infty
                    \frac{M_n^\epsilon(w)+Q_n^\epsilon(w)}{(1+w^2)^{3/2}}\,dw.   \tag{4}
\]
Indeed the \(h(-u)\) term gives the initial maximum after changing \(\epsilon\), the \(h(u)-u\cdot G_n\) term gives the terminal maximum, and integrating \(u\cdot G_n\) gives \(2G_{n,1}\).

For all large \(n\) a.s., (3) implies every increment in the first coordinate in the last half of the times is at least \(a/2\), while the absolute second-coordinate slope per step is at most \(4R_n/n\). Over the earlier half each longitudinal gap to \(G_n\) is at least \(an/4\). Thus every \(Q_n^\epsilon(w)\) vanishes when \(w>C R_n/n\), with deterministic \(C=C(a)\), and on the remaining range it is at most \(2R_n\), since all longitudinal gaps are nonnegative. Its contribution is \(O(R_n^2/n)=O(\log\log n)\) a.s. The same bound holds for \(\|G_n\|-G_{n,1}\), using \(G_{n,1}\ge an/2\). The portion \(0\le w\le n^{-1/2}\) in the initial term is \(O(R_n/\sqrt n)\), by the nonnegative deterministic longitudinal locations.

For a fixed \(\beta>1/2\) chosen close enough to \(1/2\) below, there is a pathwise finite \(C\) with \(|F_k|\le C(1+k)^\beta\). Once \(k\) is large \(G_{k,1}\ge ak/2\) and \(|G_{k,2}|\le ak/4\). Consequently the initial integral over \(w\ge1\) is bounded by an integrable function of \(w\) depending only on the finitely many earlier vertices, uniformly in \(n\). For \(0<w\le1\), any positive maximizing value comes from \(k\le C w^{-1/(1-\beta)}\), since a positive value requires \(awk\le C(1+k)^\beta\). This gives \(M_n^\epsilon(w)\le C(1+w^{-\beta/(1-\beta)})\). In (4) replacing the initial weight by one on \([n^{-1/2},1]\) costs a bounded random amount, using \(1-(1+w^2)^{-3/2}\le Cw^2\) and \(\beta<2/3\). All discarded terms so far are \(O(1+\log\log n)\) a.s.

## 2. Brownian replacement and the stationary logarithmic clock

We may couple the transverse centred sums with a Brownian motion \(\sigma B\) so their difference at integer \(k\) is \(O(k^\gamma)\) a.s. for some \(\gamma<1/2\). Here is a direct proof sufficient for this purpose. For the mean-zero scalar transverse increment, let \(\rho_-,\rho_+\) be its negative and positive absolute-value subprobability laws on \((0,\infty)\), and \(d=\int x\,d\rho_+=\int x\,d\rho_-\). Sample interval endpoints \((l,r)\) with subprobability \((l+r)d^{-1}\rho_-(dl)\rho_+(dr)\), putting the remaining atom at a zero stopping time. Use the first Brownian exit from \((-l,r)\). Its two exit probabilities give exactly the desired increment law. For \(1<b<\min(2,p/2)\), the duration has finite \(b\)-moment: its conditional mean is \(lr\) and conditional \(b\)-moment is at most \(C_b lr(l+r)^{2b-2}\). For the latter bound, use Markov with the mean up to time \((l+r)^2\); after that time the survival probability multiplies by a fixed factor \(<1\) per successive interval of that length, uniformly over starting positions. Integration against the endpoint law is finite by \((l+r)^{2b-1}\le C_b(l^{2b-1}+r^{2b-1})\) and the finite \(2b\)-moment. The duration's unconditional mean is \(\sigma^2\). Iterate with independent mixtures by strong Markov. The centred sum of durations is \(O(k^\lambda)\) a.s. for some \(\lambda<1\): the martingale \(L^b\) moment bound of order \(k\) for its \(b\)th moment and Doob on dyadic blocks give any exponent above \(1/b\). The Brownian maximum over windows of size \(O(k^\lambda)\) inside \([0,Ck]\) is \(O(k^{\lambda/2+\eta})\) a.s. for every \(\eta>0\), by a grid of such windows, Gaussian maximal tails and dyadic Borel–Cantelli. Choose \(\eta\) small. Recover the original joint iid vector increments by conditional sampling of the longitudinal coordinate given each embedded transverse increment; the transverse coupling was all that was needed. This construction is a probability-space coupling, not an independence assertion between the two step coordinates.

Averaging the transverse sums and replacing the integer Brownian sum by an integral costs \(O(k^\gamma)\) a.s. (enlarge \(\gamma\) if necessary). Indeed the latter Riemann-sum error is bounded by the maximum Brownian oscillation on \(k\) unit intervals, \(O(\sqrt{\log(2+k)})\) a.s. Thus \(G_{k,2}=\sigma A(k)+O(k^\gamma)\) a.s. Choose \(\beta\) with \(1/2<\beta<\min(2/3,1-\gamma)\). At a positive maximizer, either for the actual initial maximum or the Brownian comparison \(\epsilon\sigma A(k)-aw k\), the time bound \(k\le Cw^{-1/(1-\beta)}\) holds. Including the zero option covers the case of no positive maximizer. Therefore replacing the transverse coordinate by \(\sigma A(k)\) and the first coordinate by \(ak\) changes that maximum by at most
\[
    C\bigl(1+w^{-\gamma/(1-\beta)}+w^{\,1-\beta/(1-\beta)}\bigr),
\]
an integrable bound on \(0<w\le1\). Passing from integer to real times up to \(n\) makes an additional bounded error: on \([1,\infty)\), \(A'(t)=(B(t)-A(t))/t=O(t^{\beta-1})\) a.s., and on \([0,1]\) the function is bounded. These errors are uniform in \(n\).

We can then replace the time interval \([0,n]\) by \([0,\infty)\) in the comparison. The error on the slope domain \(w\ge n^{-1/2}\) is at most the integral of
\(\sup_{t\ge n}(\sigma|A(t)|-awt)_+\).
Brownian LIL gives \(|A(t)|\le C\sqrt{t\log\log t}\) for all large \(t\). Hence a positive value forces \(w\le C\sqrt{\log\log n/n}\), since \(\log\log t/t\) is eventually decreasing. It also forces \(t\le Cn\log\log n\), since \(t/\log\log t\) is eventually increasing and positivity implies \(t/\log\log t\le Cn\). The height is then \(O(\sqrt n\log\log n)\), giving an integrated error \(O((\log\log n)^{3/2})\) a.s.

Change variables \(u=aw/\sigma=e^{-s}\) in the resulting integral, and \(t=e^{2s+2z}\) in the two supremums. We obtain the pathwise representation for \(s_0=\log(\sigma/a)\):
\[
 D_n=\frac{\sigma^2}{a}\int_{s_0}^{\,s_0+\frac12\log n} Y(s)\,ds
                        + O\bigl(1+(\log\log n)^{3/2}\bigr)\qquad\text{a.s.}    \tag{5}
\]
In particular only one end contributes the logarithmic term. If \(\sigma=0\), all the locations are on the drift line and (3), with the strong law, makes the first coordinate eventually strictly increasing and tending to \(+\infty\). The collinear formula in the statement then follows directly.

## 3. The stationary field has a nondegenerate CLT

The pair \(L(s)=e^{-s}B(e^{2s}),U(s)\) is a stationary Gaussian Markov process: \(dL=-L\,ds+\sqrt2\,d\mathcal B\) and \(dU=(2L-3U)\,ds\). Its invariant covariance is nonsingular (the noise in the first coordinate is transported to the second). Its absolute-regularity coefficients decay exponentially. In fact the transition mean at lag \(t\) is \(O(e^{-t}\|(L,U)\|)\) and its Gaussian covariance differs from the invariant matrix by \(O(e^{-2t})\). The transition total variation distance for \(t\ge1\) is at most \(Ce^{-t}(1+\|(L,U)\|)\), by the elementary Gaussian density estimate or the Gaussian relative entropy formula. Integrate in the starting point's stationary law and use the Markov property for the whole future.

Truncate each supremum in \(Y(s)\) to \(|z|\le R\) and include zero in both maxima. Denote the truncated score by \(Y^{[R]}(s)\). Uniformly in \(s\), for every finite \(q\ge1\),
\[
                       \|Y(s)-Y^{[R]}(s)\|_q\le C_q e^{-c_qR}.                 \tag{6}
\]
On each negative unit interval the absolute height is bounded by \(e^z\) times a unit-block maximum of \(|U|\), whose moments of every finite order are bounded uniformly by stationarity and the linear diffusion equations. For a positive unit interval starting at \(j\), a nonzero positive height requires that maximum to exceed \(e^j\); applying a higher moment to this event makes the sum over \(j>R\) exponentially small. This proves (6) and all moments of \(Y\). It also gives \(L^2\) continuity of \(Y\), by first using continuous \(U\) on bounded windows. In particular \(Y\) is an ergodic factor of the stationary Markov process, and its time average tends to \(m\).

For completeness, (6) and exponential absolute regularity give the continuous-time additive CLT used here. On unit intervals put \(Z_j=\int_j^{j+1}(Y(s)-m)ds\). Truncations centred at their own means satisfy (6) and occupy the OU window \([j-R,j+1+R]\). By using \(R\) proportional to their separation, the covariance of two \(Z_j\)'s is exponentially small. The bound for the truncated variables follows by coupling absolute-regular blocks and Hölder with their uniformly bounded third or higher moments. The same argument applies to two single-time scores. For a sum of \(N\) successive \(Z_j\)'s, choose \(R=C\log N\), discard gaps of size \(C'\log N\) between blocks of size \(\lfloor N^{1/5}\rfloor\), and discard the final incomplete block. The discarded actual terms have variance at most a constant times their number by the covariance sum. Truncation costs \(o(\sqrt N)\) in \(L^2\) by (6). The retained truncated blocks may be replaced by independent ones with total variation error \(o(1)\), by successively coupling their separated OU windows, since the total of their absolute-regularity bounds is \(o(1)\) for \(C'\) larger than \(2C\) by a sufficiently large constant. A block of \(b\) terms has third moment \(O(b^3)\) by Minkowski; the Lyapunov ratio is \(O(b^2/\sqrt N)=o(1)\). The variance per unit time converges to \(v\) by integrating the absolutely summable covariance; each independent block has the same asymptotic variance per unit length, since its truncation error is \(o(\sqrt b)\). The last noninteger interval is bounded in \(L^2\). This proves the claimed CLT if \(v>0\).

To see strict positivity, any finite-grid truncation of \(Y(s)\) is nonnegative, convex, and even as a function of its Gaussian vector: negation exchanges its two supremums. Its sublevel sets are symmetric convex sets. [Royen's Gaussian correlation inequality](https://arxiv.org/abs/1408.1028) therefore gives nonnegative covariance between two such scores, by the layer-cake formula (the joint upper-tail inequality is equivalent to the joint lower-tail inequality). Grid limits and then (6) give \(\operatorname{Cov}(Y(0),Y(s))\ge0\) for all \(s\). The variance at zero is positive because \(Y(0)\ge(|U(0)|-1)_+\), so the finite variable \(Y(0)\) has unbounded support. By continuity its covariance is strictly positive on a neighborhood of zero. Thus both \(v>0\) and \(m>0\).

## 4. Mean control and independence from the macroscopic hull

The almost-sure and distributional statements in (1) follow from (5). To justify \(L^1\), fix \(1<q<p/2\). The following bound from (4) gives uniform \(L^q\) control after division by \(\log n\). For \(0<w\le1\), use dyadic time blocks \(T\le k<2T\); a positive initial maximum there requires \(R_{2T}\ge c wT\) and its value is at most \(2R_{2T}\). Up to \(T\le w^{-2}\) use \(\|R_{2T}\|_q=O(\sqrt T)\). For larger \(T\) the truncated moment estimate gives \(C w^{1-p/q}T^{1-p/(2q)}\), summable across dyadic \(T\) since \(q<p/2\). Together the infinite-horizon \(L^q\) bound is \(C/w\); also on the finite horizon the raw bound is \(C\sqrt n\), so use their minimum. For \(w\ge1\) the same argument applies after dividing by \(1+w\), with \(w/(1+w)\ge1/2\), giving \(C(1+w)\) for the unweighted maximum. Integrating against the weight in (4) yields \(O(1+\log n)\). For the terminal contribution and the norm correction, on \(R_n\le c_1 n\) with a small deterministic \(c_1>0\), the slope argument above bounds both by \(C R_n^2/n\). On its complement each is at most \(C R_n\) after integration in (4), because the deterministic terminal gap is nonnegative. Its \(L^q\) contribution is \(O(n^{1-p/(2q)})\) by the \(p\)-moment of \(R_n\). Both terms are \(O(1)\) in \(L^q\), as required.

For joint independence, choose \(k_n=\lfloor n\exp(-(\log n)^{1/4})\rfloor\). The difference between the two integrals in (5) at \(n\) and \(k_n\) is nonnegative and has expectation \(O((\log n)^{1/4})\). Their pathwise remainders are \(o(\sqrt{\log n})\). Consequently replacing the centred \(D_n\) by the centred \(D_{k_n}\) changes the normalized variable by \(o_{\mathbb P}(1)\), with either centering \(c\log n\) or \(c\log k_n\). The latter variable uses only the first \(k_n\) increments. The rescaled centred random-walk path with those increments erased is independent of it and differs from the original path by \(o_{\mathbb P}(1)\) uniformly, by the maximal inequality and \(k_n/n\to0\). Donsker gives the asserted independent macroscopic path limit.

Finally \(G_{\lfloor nt\rfloor,1}/n\) tends uniformly in probability to \(at\); the transverse coordinate divided by \(\sqrt n\) converges jointly by the continuous path-averaging map, the map \(f\mapsto t^{-1}\int_0^t f\) being a contraction in supremum norm when \(f(0)=0\). The same averaging gives \((G_n-a(n+1)e_1)/\sqrt n\Rightarrow\overline W(1)\). Hausdorff continuity of the convex hull and continuity of area give the second limit of (2), and \(D_n=O_{\mathbb P}(\log n)\) and the norm correction give the first. These operations preserve the joint independence just proved.
