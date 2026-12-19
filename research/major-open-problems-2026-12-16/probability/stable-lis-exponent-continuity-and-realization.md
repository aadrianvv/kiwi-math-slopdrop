# Continuity of stable LIS exponents and realization with one fixed tail index

Write \(\beta(X)\) for the universal logarithmic LIS exponent for walks attracted without centering to a real strictly stable process \(X\), as in the [one-dimensional attraction theorem](one-dimensional-stable-domain-of-attraction-lis-exponent.md). Positive scaling does not change it. Give the deterministic processes \(X(t)=at\), \(a\ne0\), their exact values \(1\) for \(a>0\) and \(0\) for \(a<0\); give nondegenerate centered Brownian motion its known value \(1/2\). We show that \(\beta\) is continuous on these laws in the topology of weak convergence of their time-one marginals. Zero deterministic limit is deliberately excluded, since multiplying any one law by scales tending to zero preserves its exponent.

In particular, for a unit Cauchy law of arbitrary location \(\mu\), \(\beta(\mu)\) is a continuous nondecreasing function, lies strictly between 0 and 1 for finite \(\mu\), and tends to \(0,1\) as \(\mu\to-\infty,+\infty\), respectively. Thus **every exponent in \((0,1)\) occurs already among the unit Cauchy location family**. The same range occurs by varying skewness at any one fixed \(\alpha\in(0,1)\), even without a location parameter. Neither assertion requires strict monotonicity or evaluates the symmetric Cauchy exponent.

[Mendonça, §VII of arXiv:2605.29185v2](https://arxiv.org/pdf/2605.29185v2#page=8) singles out biased Cauchy as an infinite-variance drift counterpart. [Mendonça–Freire, arXiv:2603.29047v2 §7](https://arxiv.org/pdf/2603.29047v2#page=18) reports finite-horizon variation of fitted exponents by tail index and model. The universal exponent at each stable limit and its continuous dependence concern the actual logarithmic asymptotics, not the fitted leading coefficients or log factors.

## 1. Fixed finite-horizon envelopes

Use the notation of the attraction theorem for the ordinary cell score \(A_n\), \(a_n=\mathbb E A_n\), and the separated 20-gap cell mean \(g_n\). Its upper transfer (6), iterated at any fixed large \(n\), gives
\[
           \beta(Y)\le
             \frac{\log[C\,\log(2+n)(a_n(Y)+1)]}{\log n}.                            \tag{1}
\]
The constant is absolute: it comes from the score's exponential tail in units of its own mean. The threshold on the fine observation count can depend on \(Y,n\) without affecting the exponent bound. This argument also applies to the exactly deterministic drifts and exactly Gaussian walk; the assumptions on the coarse path are functional attraction and absence of deterministic boundary jumps.

The corresponding lower bound can use any single predetermined mesh. If \(H\) is an integer and \(W_{n,H}(Y)\) counts the maximum ordered inner windows of mesh \(1/H\) in distinct integer cells, with enlarged windows of three times the length inside those cells and their full value ranges separated by margin at least 8, then
\[
            \beta(Y)\ \ge\
                \frac{\log(c\,w)}{\log(n H J)}
   \quad\text{whenever } 0<w\le\mathbb E W_{n,H}(Y),\
                   n^2H(1-p_0)^J\le c_0 w .                                       \tag{2}
\]
Here \(c,c_0,p_0>0\) may all be taken absolute. In fact at scale \(m=HJk\), for large \(k\), the Skorokhod time/space comparison gives at least \(w/2\) expected prelimit inner windows of margin 6. Every one of the \(nH\) mesh windows has \(J\) independent internal \(k\)-position trials each with success probability at least \(p_0\) of reaching half the local score mean. Requiring that every window succeeds costs at most \(n^2H(1-p_0)^J\) in the expected window count. The surviving fine scores concatenate with fixed positive margin once \(6c_m\ge r\). This gives \(b_{nHJk}(r)\ge c w\,b_k(r)\) at all sufficiently large \(k\) and hence (2) by iteration. The \(k\) threshold can depend on the target law, but \(c,p_0,J\) do not require a uniform rate of functional attraction.

## 2. Continuity, including the endpoints

Suppose \(X_j(1)\Rightarrow X(1)\) within the stated class. Their continuous characteristic exponents converge locally uniformly: on any compact interval the ratio of the characteristic functions converges uniformly to 1, so it has a small continuous logarithm, which equals the difference of the exponents by equality at zero. Independent increments then give fixed-horizon \(J_1\) convergence \(X_j\Rightarrow X\). More explicitly, uniform convergence of the exponents gives uniform vanishing in probability of increments over lengths tending to zero, also at bounded stopping times by the strong Markov property. Compact containment follows by comparing a first exit against the terminal tail, using uniform tightness of time-\(s\) displacements for bounded \(s\) (the same exponent convergence). These are the usual Aldous conditions, and the finite-dimensional limits identify \(X\).

For each fixed \(n\), \(a_n\) is upper semicontinuous in this convergence, by the within-cell closure argument and the absence of jumps at deterministic integers. Apply (1), take \(\limsup_j\), and then let \(n\to\infty\). For a stable base, \(\log a_n(X)/\log n\to\beta(X)\), so this gives the upper inequality. For a negative deterministic base \(A_n\le2\) and the upper inequality gives \(\limsup_j\beta(X_j)\le0\). For a positive deterministic base the upper inequality is trivial since \(\beta(X_j)\le1\).

For the lower inequality at a nondegenerate non-Gaussian stable base \(X\), fix \(n\) and its mesh \(H_n\) from the robust-window lemma (5) of the attraction theorem. The base has expected count at least \(c_X g_n(X)\) of inner windows with margin 12 on their enlarged windows. Under a Skorokhod representation of \(X_j\Rightarrow X\), the *original inner windows* carry margin at least 10 for \(X_j\) once the time error is \(<1/(2H_n)\) and the two spatial errors cost at most 2. On the common mesh \(1/(3H_n)\), take the center third of each of those original inner windows. Its enlarged window is exactly the original inner window, and is therefore protected for \(X_j\). Hence for the new mesh
\[
                 \liminf_j\mathbb E W_{n,3H_n}(X_j)\ge c_Xg_n(X).
\]
Choose \(w=c_Xg_n(X)/2\) (decrease \(c_X\) if needed) and \(J=\lceil C_X\log(2+n)\rceil\) in (2), since \(g_n\ge1\) and \(H_n\) is polylogarithmic for this *fixed base law*. This gives
\[
        \liminf_j\beta(X_j)\ \ge\
          \frac{\log(c'_{X}g_n(X))}{\log(3nH_n\lceil C_X\log(2+n)\rceil)}.
\]
Let \(n\to\infty\) to obtain the lower inequality. This use of base windows and then a common finer mesh is why no uniform bound on the growth of the robust-mesh constants for the approaching laws is required.

At a positive deterministic base the same argument works with an absolute mesh such as \(H=8\): a fixed inner window in every \(J_0\)-th integer cell has full enlarged-window margin 12 for \(J_0\) sufficiently large depending on the slope, giving a count \(\gtrsim_X n\). Then (2) gives the lower limit 1. The negative deterministic lower limit follows from \(\beta\ge0\). At a nondegenerate Gaussian base, approaching non-Gaussian stable laws have \(\alpha_j\to2\): the ratio \(\log|\phi_j(2)|/\log|\phi_j(1)|=2^{\alpha_j}\) tends to 4, where \(\phi_j\) is the time-one characteristic function. Their sign probabilities tend to \(1/2\) by continuity at zero, and the attraction theorem squeezes \(\rho_j\le\beta(X_j)\le1/\alpha_j\) for large \(j\). This proves the claimed continuity also at Brownian motion without a mesh comparison there.

## 3. Fixed-index families

For a fixed Cauchy process \(C(t)\), couple all locations by \(X_\mu(t)=C(t)+\mu t\). On each path each later-minus-earlier difference increases with \(\mu\), so each finite ordinary or gap LIS is nondecreasing. After division by \(1+|\mu|\), the process tends uniformly on each compact interval almost surely to \(t\) or \(-t\) when \(\mu\to+\infty\) or \(-\infty\), respectively. Continuity and scale invariance yield the endpoint limits. At any finite \(\mu\), the gain and upper bounds give \(\rho(\mu)<\beta(\mu)<1\), where \(\rho(\mu)=1/2+\arctan(\mu)/\pi\) for unit Cauchy scale. The intermediate value theorem now gives every exponent strictly between 0 and 1.

Similarly, fix \(0<\alpha<1\) and let \(U,V\) be independent identically scaled positive strictly \(\alpha\)-stable subordinators. The family \(qU-(1-q)V\), \(0\le q\le1\), consists of strictly \(\alpha\)-stable processes. It is pathwise continuous in \(q\) uniformly on bounded intervals, and each later-minus-earlier difference is nondecreasing with \(q\) because both subordinators have nonnegative increments. Its endpoint exponents are 0 and 1 by the monotone cases of the attraction theorem; for \(0<q<1\) the exponent is strictly between them. Again every interior exponent is realized at that fixed index, now by skewness alone. No monotonicity of the skew parameter for \(\alpha>1\) is asserted.
