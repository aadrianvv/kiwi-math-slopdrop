# Birth-and-assassination: the outer-supercritical tail and stationary tilt endpoints

This extends the [calendar crossover theorem](../aldous-bandyopadhyay-birth-assassination-calendar-crossover.md) in the same Aldous–Bandyopadhyay OP65 package. In that model start with one individual. Each individual gives birth at rate \(\lambda\) while alive, and dies its own independent nonnegative service time \(S\) after its parent's death. The root's parent dies at time zero. Let \(T_\lambda\) be the actual elapsed time until extinction, with value \(\infty\) on survival.

**Theorem.** Suppose \(\mathbb P(S>0)>0\) and for some \(u>0\),
\[
M(u)=\mathbb E e^{uS}<\infty,\qquad
u\mathbb E[Se^{uS}]=M(u),\qquad \mathbb E[S^2e^{uS}]<\infty.
\]
No moment at \(u+\eta\) is assumed. Set
\[
\lambda_c=u/M(u),\qquad
c=\frac{\pi^2}{2}\bigl(1+u^2\operatorname{Var}_{u}(S)\bigr),
\]
where the service law denoted by \(u\) is tilted by \(e^{uS}/M(u)\). All conclusions of the calendar crossover theorem hold with these assumptions, including the finite window, the outer-subcritical equivalent, finite critical genealogy, eventual equality of extinction times in the monotone coupling, and convergence of every fixed positive moment from below.

In addition, with \(\varepsilon=\log(\lambda/\lambda_c)>0\), as \(\lambda\downarrow\lambda_c\),
\[
\sqrt{\varepsilon}\log\mathbb P_\lambda(T_\lambda=\infty)\longrightarrow-\sqrt c.
\tag{1}
\]
If also \(t\to\infty\) and \(\varepsilon(ut)^{2/3}\to\infty\), then
\[
\sqrt{\varepsilon}\log\mathbb P_\lambda(T_\lambda>t)\longrightarrow-\sqrt c.
\tag{2}
\]
This covers the stationary finite-variance endpoint of the domain of \(M\), not endpoints with strict derivative inequality or infinite tilted variance. An actual endpoint example is obtained by taking a positive random variable \(\widehat S\) with density proportional to \((1+s)^{-4}\), rescaled to mean \(1/u\), then using the original service law proportional to \(e^{-us}\mathbb P(\widehat S\in ds)\).

## 1. Stationary endpoints: strip and calendar replacements

For \(0<v<u\), the sign of \((M(v)/v)'\) is the sign of \(vM'(v)-M(v)\), which increases strictly to zero at \(u\). Continuity at \(u\) and the limiting left derivative follow by monotone convergence. For any \(v>u\) with finite \(M(v)\), strict convexity gives \(M(v)>M(u)+(v-u)M'(u)=(v/u)M(u)\). Thus \(u\) is the unique optimizer in the critical-rate formula.

Use the marked first moment from §1 of the crossover theorem. A potential birth of a parent with service \(S\) at age \(y_i\) gives reserve increment \(D_i=u(S-y_i)\). The root reserve is zero, and actual birth requires nonnegative reserve along the lineage. The tilted pairs \((\widehat S_i,Y_i)\) are independent with tilted service and independent \(Y_i\sim\operatorname{Exp}(u)\). Starting from \(x\), the many-to-one weight at generation \(j\) is \(e^{\varepsilon j-(X_j-x)}\), where \(X\) is the centered reserve walk with variance \(2c/\pi^2\). The formula also applies for \(\varepsilon\leq0\). Services are parent marks on the outgoing edges; the service at an endpoint is still independent and untilted before its own children are considered.

For each strip scale \(w\to\infty\), choose \(H(w)\to\infty\) with \(H(w)=o(w)\) and \(w^2\mathbf P(\widehat S>H(w))\to0\). Such a choice follows from finite second moment: \(w^2\mathbf P(\widehat S>w/k)\to0\) for each fixed \(k\), so use \(H(w)=w/k\) on successive intervals \([W_k,W_{k+1})\) with \(W_k\ge k^2\) and the tail bound at most \(1/k\) for \(w\ge W_k\). Replace the \(L\log n\) service cutoff in the crossover proof by \(H(w)\) with \(w=n^{1/3}\). On each fixed \(Aw^2\)-length block the probability discarded is \(o(1)\), while Donsker's theorem needs only the already finite tilted variance. The discarded mass is subtracted on each block before concatenation. The truncated sibling factor in the second moment stays subexponential in \(w\):
\[
\mathbb E_\lambda\!\left[\mathbf 1_{\{S\le H(w)\}}
   \left(\sum_i e^{D_i}\right)^2\right]
\le C M(u)e^{uH(w)}=e^{o(w)}.
\tag{3}
\]
Indeed \(\sum_i e^{D_i}=e^{uS}\sum_i e^{-uy_i}\), and the Poisson sum has bounded second moment uniformly near \(\lambda_c\). The bounded initial run is unchanged. These are the only moment inputs in §§2–3 of the crossover theorem, so their generation asymptotics apply verbatim.

For the elapsed-time comparison, use the exact tilted identity
\[
\sum_{i=1}^j\widehat S_i=\sum_{i=1}^jY_i+X_j/u
\tag{4}
\]
from the root. The upper error in crossover (7) concerns some actual vertex at \(j<\lfloor(1-\eta)ut\rfloor\) whose death is after \(t\). Its death time in the first moment is the left side of (4) plus independent original service \(S'\). For \(0<\theta<u\), on a born path \(e^{-X_j}e^{\theta X_j/u}\le1\). Its expected count is consequently bounded by
\[
 e^{\varepsilon j-\theta t}M(\theta)
       \left(\frac{u}{u-\theta}\right)^j .
\]
For small fixed \(\theta>0\) depending on \(\eta\), the sum over such \(j\) is exponentially small in \(t\), uniformly as \(\lambda\to\lambda_c\). The lower error in crossover (7) concerns a born vertex at \(j=\lfloor(1+\eta)ut\rfloor\) with parent death time at most \(t\). On the born event (4) then gives \(\sum_i Y_i\le t\), and \(e^{-X_j}\le1\); a lower Chernoff bound for the exponential sum gives the other exponentially small error. This proves crossover (7) under the endpoint assumptions. Its consequences, including critical finiteness and the coupling assertion, follow as there.

## 2. Outer-supercritical upper bound from a fixed strip

Fix \(0<\eta<1\) and set \(R_-=(1-\eta)\sqrt{c/\varepsilon}\), \(m=\lfloor A R_-^2\rfloor\). For all sufficiently large fixed \(A\), the variance-\(2c/\pi^2\) Brownian survival probability in \([0,1]\) through time \(A\), from any starting point, is at most \(C e^{-c A}\), with \(C\) independent of \(A\). This is the killed sine series. The walk scaled by \(R_-\) converges uniformly for starting points in \([0,R_-]\) for this upper bound, by subsequence compactness and Donsker; boundary starts have zero limiting survival probability. Thus for \(\varepsilon\) small, the block survival probability times \(e^{\varepsilon m}\) is at most
\(2C\exp[-A(c-\varepsilon R_-^2)]\). Choose \(A\) fixed so this is at most \(q<1\). Concatenating blocks and bounding an incomplete block by \(e^{\varepsilon m}\), we have
\[
\sup_{x\in[0,R_-]}e^{\varepsilon j}\mathbf P_x
 \{0\le X_i\le R_-\ \text{for }1\le i\le j\}
    \le C_{A,\eta}q^{\lfloor j/m\rfloor}.
\]
An actual vertex which is the first in its lineage with reserve \(>R_-\) has first-moment weight at most \(e^{-R_-+\varepsilon j}\), and its predecessor path stays in the strip. Summing the upper bound through \(j-1\) and then over all \(j\ge1\) shows that the probability of *any* such crossing is at most \(C_{A,\eta}m e^{-R_-}\). The expected number of actual generation-\(n\) vertices confined to the strip throughout is at most \(C_{A,\eta}q^{\lfloor n/m\rfloor}\). The latter tends to zero as \(n\to\infty\) for fixed sufficiently small \(\varepsilon\), and is \(\exp[-\omega(1/\sqrt\varepsilon)]\) if \(n\varepsilon^{3/2}\to\infty\). These give the required upper bounds for both eternal and elapsed-time survival after using the upper calendar comparison of §1 at \(n=\lfloor(1-\eta)ut\rfloor\). In (2), its additive error is negligible since \(t\varepsilon^{3/2}\to\infty\).

## 3. Outer-supercritical lower bound from a mass martingale

Take \(R=(1+\eta)\sqrt{c/\varepsilon}\), a small fixed \(\zeta>0\), and an inner band \(I=[\zeta R,C_0\zeta R]\) with fixed \(C_0>1\) specified below and \(C_0\zeta<1\). From \(x\in I\), accept those descendants \(m=\lfloor A R^2\rfloor\) generations later whose paths stayed in \([0,R]\), ended in \(I\), and have every parent service along that block at most \(H(R)\). Let \(W_x\) be their total absolute mass, each endpoint \(y\) carrying \(e^y\). Uniformly in \(x\in I\),
\[
\mathbb E_x W_x\ge 2e^x,\qquad
\mathbb E_x W_x^2\le e^{R+x+o(R)}.
\tag{5}
\]
For the lower bound the endpoint weight cancels the last reserve in the many-to-one formula. The retained tilted probability is at least \(b_I e^{-cA}\) for small \(\varepsilon\), by the killed sine series, Donsker uniformly over the closed inner band, and the per-block cutoff. Here \(b_I>0\) depends on the rescaled band but not on sufficiently large \(A\). Since \(\varepsilon R^2>c\) by a fixed factor, choose \(A\) fixed and large enough that \(b_I e^{\varepsilon m-cA}\ge 2\).

For (5)'s second bound the diagonal mass is at most \(e^R W_x\). Two distinct endpoints split at some ancestor at generation \(j<m\) and reserve \(z\). Given its children, expected outgoing endpoint mass from a child at reserve \(v\) in the strip is at most \(e^{v+\varepsilon(m-j-1)}\) by the first moment. The two child trees are conditionally independent. The resulting product summed over the distinct siblings is at most \(e^{2z+2\varepsilon(m-j-1)}\) times the expectation in (3). For those ancestors, the expected sum of \(e^{2z}\) is at most \(e^{R+x+\varepsilon j}\), since \(z\le R\) and the first moment on the single-weight sum drops all constraints. Now \(m=O(R^2)\) and \(\varepsilon m=O(1)\); the sum over splits and diagonals proves (5).

Retain each accepted endpoint independently of its future with probability \(2e^x/\mathbb E_x W_x\). This gives an embedded process of successive blocks, with mean outgoing mass exactly \(2e^x\) and the same second-moment bound. Different embedded parents have independent offspring conditional on the past, since the incoming blocks never used their endpoint services or potential births. Let \(M_k=2^{-k}\sum_v e^{x_v}\) over its \(k\)-th embedded generation from \(x\in I\). It is a nonnegative martingale with \(\mathbb E M_k=e^x\). The expected conditional variance of \(M_{k+1}-M_k\) is at most \(2^{-2(k+1)}\,e^{R+o(R)}\,2^k e^x\), by (5). Summing this bound yields an \(L^2\) limit with \(\mathbb E M_\infty^2\le C e^{R+x+o(R)}\), so
\(\mathbb P_x(M_\infty>0)\ge e^{x-R-o(R)}\). Positive limiting mass implies eternal actual genealogy, which implies survival in elapsed time by nonexplosion.

From root zero, force a designated line of \(\lceil\zeta R/d_0\rceil\) children, each with a reserve increment in a common fixed interval \([d_0,d_1]\subset(0,\infty)\) and bounded parent service. This has probability at least \(p_0^{\lceil\zeta R/d_0\rceil}\) with \(p_0>0\) uniform near \(\lambda_c\): a bounded positive range of services has positive probability and permits a positive-length interval of birth ages giving such increments. Choose any one matching child without inspecting its own marks at each step. The final reserve belongs to \(I\) with \(C_0=2d_1/d_0\) for large \(R\). This costs \(\exp[-O(\zeta R)]\), giving a lower survival rate of at least \(-R-O(\zeta R)-o(R)\). After taking \(\varepsilon\downarrow0\), send \(\zeta\downarrow0\) and then \(\eta\downarrow0\). Together with §2 this gives (1). Eternal survival is an immediate lower bound for (2).

## Source and priority boundaries

The original [Aldous–Bandyopadhyay OP65, §8.5, p. 1104](https://www.stat.berkeley.edu/~aldous/Papers/me107.pdf#page=58) concerns the actual elapsed extinction time on approach from below; the supercritical outer claim is a companion, not part of that phrasing. [Aldous–Krebs (1990), pp. 428–430](https://www.stat.berkeley.edu/~aldous/Papers/me44.pdf#page=2) give the qualitative threshold, with a special-ancestor branching construction, but not (1) for general services. For mean-one exponential service, (1) is **prior**: [Bordenave, EJP 2014, Theorem 1.7](https://emis.de/ft/43091#page=7) gives stronger polynomial-prefactor bounds on \(\exp[-\pi/(2\sqrt{\lambda-1/4})]\). Here \(u=1/2\), \(c=\pi^2\) and \(\varepsilon\sim4(\lambda-1/4)\), giving exactly the same logarithmic constant. [Gantert–Hu–Shi, Theorem 1.2](https://arxiv.org/pdf/0811.0262#page=4) is the corresponding near-boundary mechanism for a fixed branching walk and a moving linear barrier under interior moment hypotheses, not the varying birth intensity and general services here. [Kortchemski, §3](https://igor-kortchemski.perso.math.cnrs.fr/articles/preypredatortree.pdf#page=18) points out that the underlying potential reproduction in this model is countably infinite and singular at zero tilt. The stationary finite-variance endpoint replacement and general-service outer rates are the new claims; no total-progeny equivalent is asserted.