# The local point process seen from a random divisor

Research draft. We mean a divisor chosen uniformly among the divisors of the sampled integer, not a jointly uniform pair \((n,d)\) among all \(d\mid n\) (which would bias the law of \(n\)).

**Theorem.** For an integer \(n\) and a fixed \(R>0\), let \(\mu_{n,R}\) be the distribution, over a uniform \(d\mid n\), of the rooted log-divisor window
\[
  \{\log(e/d):e\mid n,\ |\log(e/d)|\le R\}.
\]
Let \(V_p\) be independent with \(\mathbb P(V_p\ge j)=p^{-j}\), and given them let \(U_p\) independently be uniform on \(\{0,\ldots,V_p\}\). Define
\[
  \mathcal L(V,U)=
   \left\{\sum_p b_p\log p:\ b\text{ finitely supported},\
   -U_p\le b_p\le V_p-U_p\right\}. \tag{1}
\]
Almost surely \(\mathcal L\) is locally finite, and each bounded window is eventually unchanged if the primes in (1) are truncated at a cutoff tending to infinity. It has infinitely many points in both directions. The random probability measure \(\mu_{N_X,R}\), with \(N_X\) uniform on \(1,\ldots,X\), converges in distribution, in the total-variation topology on probability measures on the countable space of finite windows, to
\[
   \mu_{\infty,R}(V)
        =\operatorname{Law}\big(\mathcal L(V,U)\cap[-R,R]\mid V\big).
\]
In particular the *averaged* laws of the finite windows converge in total variation. The atoms of the averaged limit are exactly the windows attainable at a root divisor in a finite integer.

Let \(G(V,U)>0\) be the distance from \(0\) to the largest negative point of \(\mathcal L\). The averaged law of \(G\) is purely atomic, and its atoms are exactly the \(\log(s/t)>0\) for \(s,t\) coprime and consecutive among the divisors of \(st\). These atoms are dense on the positive half-line. For almost every environment \(V\), the smoothing profile of the [dyadic-ratio companion](erdos-tenenbaum-dyadic-divisor-continuity.md) satisfies
\[
 Q_V(w):=w Z_w^\infty(V)=\mathbb E[\min(w,G)\mid V].
\]
Its distributional second derivative on \((0,\infty)\) is minus the purely atomic quenched law of \(G\). The mean profile \(\mathbb E Q_V(w)\) is strictly concave and has a dense set of slope jumps. The last assertion concerns variation in the *width* \(w\), not continuity or absolute continuity of the distribution of \(Z_w^\infty(V)\) over environments.

## 1. Local finiteness and exact stabilization in the prime model

Write \(y_j=\exp(e^j)\), \(M_Y=\prod_{p\le Y}p^{V_p}\). By unique factorization the number of possible relative logs formed from primes \(\le Y\) in (1) is exactly \(\tau(M_Y)\), for *every* root \(U\); no factor \(3\) per squarefree prime is needed, because its sign is fixed by the root. Fix \(\gamma\in(\log 2,1)\). For sufficiently small fixed \(\alpha>0\),
\[
  \mathbb E[(1+V_p)^\alpha]=1+\frac{2^\alpha-1}{p}+O_\alpha(p^{-2}),
  \qquad 2^\alpha-1<\gamma\alpha.
\]
The first identity is obtained by summing the geometric law (the \(V_p\ge2\) contribution to the difference from \(1\) is \(O_\alpha(p^{-2})\)). Multiplying over primes and applying Mertens gives
\[
  \mathbb P\big(\tau(M_{y_{j+1}})>e^{\gamma j}\big)\ll e^{-c j}. \tag{2}
\]
Moreover (2) holds with a constant depending only on \(D,\alpha\) if conditioned on the whole valuation prefix up to any cutoff \(Y\le y_{j+1}\) being \(D\) (and on any of its root exponents): the deterministic \(\alpha\)-moment factor is at most \(\tau(D)^\alpha\), and the remaining prime sum is bounded by the full one. No restriction on \(Y\) beyond this is needed.

Suppose a relative log in \([-R,R]\) uses largest prime \(p\in(y_j,y_{j+1}]\), with \(V_p=1\). After deleting \(p\), it must be the sum of a relative log \(s\) formed from the other primes \(\le y_{j+1}\) and one of \(\pm\log p\). We relax both the sign and the restriction that all other primes be \(<p\). Let \(E_p\) denote existence of such a deleted-prime \(s\), with the deleted-prime count bounded by \(e^{\gamma j}\). This event is independent of \(V_p,U_p\). Thus
\[
 \mathbb P(V_p=1,E_p)
    = \frac{\mathbb P(V_p=1)}{\mathbb P(V_p=0)}
       \mathbb P(V_p=0,E_p)
    = \frac1p\,\mathbb P(V_p=0,E_p).
\]
On the last event the set of relative logs with all primes \(\le y_{j+1}\) is itself the deleted-prime set and has cardinality at most \(e^{\gamma j}\). Hence after summing over \(p\), and dropping the requirement \(V_p=0\) inside the expectation, we only count harmonic prime mass in at most \(2e^{\gamma j}\) intervals of length \(2R\) in the \(\log p\) coordinate. Any such interval intersected with \([e^j,e^{j+1}]\) has harmonic prime mass \(O((1+R)e^{-j})\): Mertens with remainder \(O(1/\log x)\) compares it to \(\int du/u\) in that coordinate. Therefore the probability of any such point with largest prime from this band, on the full count cap, is
\[
     O((1+R)e^{(\gamma-1)j}). \tag{3}
\]
This calculation remains valid after forcing any valuation/root prefix as in (2), for the tested primes \(p>Y\), because all deleted coordinates remain independent of the test coordinate. The event of any squared prime in the band has probability \(O(1/y_j)\), or the same bound for tested primes \(>Y\) after forcing the prefix. All three bounds sum over \(j\). Borel–Cantelli gives a finite cutoff for any fixed \(R\). Intersect over positive integer \(R\) to get all bounded windows. Each of the independent events \(V_p=1,U_p=0\) and \(V_p=1,U_p=1\) has probability \((1-1/p)/(2p)\). Borel–Cantelli gives infinitely many positive and negative points \(\pm\log p\); by local finiteness the nearest point in each direction is attained and strictly away from \(0\).

In addition, if a fixed prefix integer \(D\) and a root divisor of \(D\) are forced through \(Y\), the conditional probability of *any* new point in \([-R,R]\) coming from a prime \(>Y\) tends to zero as \(Y\to\infty\). In (2)–(3) sum from \(j=\lfloor\log\log Y\rfloor\); the conditioned constants depend on the fixed \(D,R\), not on \(Y\) or the chosen divisor of \(D\). This includes the one partially covered band.

## 2. Transfer to uniformly sampled integers

We use a precise existing marked-collision bound, rather than inferring local convergence from a scalar distribution theorem. In the [Hall–Tenenbaum distribution proof formalized by Ali Uyar, lines 3017–18 and 3145–47](https://github.com/lefttosolve2/open-math-agents/blob/2eefaff2d7d5b6f94cfb45cd7b00525ccbf8adcb/proofs/Erdos448.erdos_448.variants.hall_tenenbaum_distribution.lean#L3017), write \(Y_J=\mathrm{scaleStart}(J)\). For fixed integer \(K\ge2\) and any \(\eta,\delta>0\), \(\texttt{squarefree_tail_count}\) says for all sufficiently large \(J\), uniformly in \(X\),
\[
 \#\{v\le X:v\ {\rm squarefree},\ B_{K,J}(v)>\eta\}\le \delta X,\quad
 B_{K,J}(v)=\sum_{\substack{(a,b)=1,\ ab\mid v,\ K^{-1}<a/b<K\\P^+(ab)>Y_J}}\frac1{\tau(ab)}. \tag{4}
\]
The sum is over ordered pairs. Indeed \(\texttt{reducedPairs}\) enforces these coprimality, ratio and divisibility conditions; \(\texttt{pairMass}\) is \(1/\tau(ab)\). For squarefree \(v\), each reduced pair has \(\tau(v/(ab))\) representations as two divisors of \(v\) by scaling with their gcd. Thus \(B_{K,J}\) is exactly the count of close ordered pairs of divisors after flagging a differing prime \(>Y_J\), divided by \(\tau(v)\).

To apply this to general \(n\), write \(n=Dv\), where \(D\) contains all prime powers of exponent at least two and \(v\) is squarefree and coprime to \(D\). The upper density that \(D>D_0\) tends to zero as \(D_0\to\infty\), since \(\sum_{D\ {\rm powerful}}D^{-1}<\infty\); for instance every powerful number has the form \(b^2 c^3\) (take \(c\) squarefree) and the latter reciprocals have summable double majorant. Fix \(D\le D_0\) and \(Y_J>D_0\). If two divisors \(a_1 a,a_2 b\) of \(n\) have log-ratio in \([-R,R]\) and differ at a prime \(>Y_J\), then \(a_i\mid D,\ a,b\mid v\), and the latter pair differs at a prime \(>Y_J\) and has ratio strictly between \(K^{-1},K\) for any integer \(K>e^R D_0\). Thus the fraction of all root divisors of \(n\) having a window-neighbor differing at any such prime is at most \(\tau(D) B_{K,J}(v)\); we upper bound by all ordered pairs and divide by \(\tau(D)\tau(v)\). By (4) for the finitely many \(D\le D_0\), its expectation at uniform \(n\le X\) tends to zero uniformly in \(X\) as \(J\to\infty\) (discard the \(D>D_0\) tail, then split the fraction at a small fixed threshold and use \(\#\{v\le X/D\}\) from (4)). This argument gives the local input without any use of the circle-phase mixing theorem.

For \(m=\prod_{p\le Y_J}p^{v_p(n)}\) and rough part \(r=n/m\), couple a uniform divisor of \(n\) as a product of independent uniform divisors of \(m,r\), and use its \(m\)-factor as the smooth root. The log window of the smooth root coincides with the full log window unless the root has a neighbor as just flagged. Hence their quenched total-variation discrepancy is bounded by that fraction, and has expectation approaching zero uniformly in \(X\). At fixed \(J\), the smooth factor of \(N_X\) converges in total variation to \(M_{Y_J}\) by the CRT, truncating the finitely many valuation heights first and then letting this bound grow. By §1, conditioned on almost every \(V\), the smooth- and infinite-window configurations under a common \(U\) eventually agree almost surely as \(Y_J\to\infty\). Their quenched total-variation discrepancy tends to zero by dominated convergence, as does its expectation. The three comparisons prove convergence in distribution of the random quenched laws in the total-variation topology (test bounded Lipschitz functions of the probability measure), and total-variation convergence of the averaged laws. The relevant space is the probability simplex of a countable set of finite configurations, with its usual total-variation metric.

## 3. Atomic laws, exact support, and the width profile

Every finite-window configuration in the limit is a configuration of a finite divisor set by stabilization. Conversely, for a given \(D\) and root divisor, force the valuation prefix through \(Y\) to be \(D\) and choose this smooth root. The event has positive probability for each finite \(Y\), and by the last assertion of §1 the conditional probability of no extra point in the chosen window tends to one as \(Y\to\infty\). Thus each such configuration has positive limiting probability.

Every finite predecessor gap in the infinite model comes from some integer \(N\) with consecutive divisors \(g t<g s\), for coprime \(s,t\). Since \(g s t\mid N\), any divisor of \(s t\) strictly between \(t\) and \(s\) would contradict their consecutiveness after multiplication by \(g\). Conversely, if \(s,t\) are consecutive in \(st\), force the finite prefix \(D=st\) and choose smooth root \(s\), with a window larger than \(\log(s/t)\); the finite-window support statement gives the atom at \(\log(s/t)\). The natural-number gap law also converges in total variation to this law, by applying the finite-window statement and then letting \(R\to\infty\) to remove the event of no predecessor in the window. Distinct primes \(t<s\) are consecutive in \(s t\), and \(\log(s/t)\) from prime pairs is dense in \((0,\infty)\) by the prime number theorem in fixed relative intervals.

For finite \(D\), let the first divisor's predecessor gap be \(+\infty\). The normalized sum of \(\min(w,G)\) over its divisors equals \(|\bigcup_{d\mid D}[\log d,\log d+w]|/\tau(D)=w Z_w(D)\) by the gap formula. Stabilization and bounded convergence under a common \(U\) give the same identity conditionally on \(V\) with \(G\) from (1). This holds simultaneously in \(w\) (one may pass on a countable dense set and use the common Lipschitz bound). The function \(w\mapsto\min(w,g)\) has distributional second derivative \(-\delta_g\); integrating gives the stated conditional and averaged curvature measures. Every open interval in \((0,\infty)\) contains positive averaged curvature mass in absolute value, so the averaged profile is strictly concave and its one-sided slopes differ at the dense set of atoms.

## Priority and limits

[Erdős–Tenenbaum, *Sur les diviseurs consécutifs d'un entier* (1983), Theorem 1 and Proposition 1](https://www.numdam.org/item/10.24033/bsmf.1981.pdf#page=2) already prove distributional existence for every bounded consecutive-ratio toll by approximation by smooth factors on good prime-gap bands. In particular neither scalar distributional existence nor the smooth-factor idea is claimed here. The marked-pair input (4) is also prior and is used at its exact strength. This manuscript gives a joint local-window theorem, an explicit independent-prime limit with almost-sure exact stabilization, and exact atom realization and pure-jump width curvature. Initial targeted checks did not locate these explicit joint and rooted conclusions. Point-process growth and the ergodic successor are separate consequences of the same model. Neither the averaged pure atomic gap law nor the conditional width curvature is the distribution of the dyadic ratio over \(V\), which the other companion proves is atomless.
