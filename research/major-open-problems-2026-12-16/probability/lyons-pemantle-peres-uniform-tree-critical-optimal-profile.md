# Optimal critical-window profile for online uniform tree sampling

This is a companion to the [logarithmic lookahead theorem](lyons-pemantle-peres-uniform-tree-log-lookahead.md) motivated by [Lyons–Pemantle–Peres (1997), Question 3.6](https://rdlyons.pages.iu.edu/pdf/opentree7.pdf#page=10). It is for the same online, no-backtracking information model, not for unrestricted efficient sampling. At depth \(j\) the sampler may inspect the full tree through depth \(\min(n,j+r+1)\) before choosing the next child. The tree is leafless Galton–Watson with nonconstant offspring \(Z\ge1\), mean \(m>1\) and finite variance \(\sigma^2>0\). Let \(U_{T,n}\) be uniform on generation \(n\) and \(P_{T,n}\) the policy’s output law conditional on \(T\).

**Theorem.** If \(n/m^r\to\tau\in(0,\infty)\), then
\[
 \lim_{n\to\infty}\inf_{\text{allowed policies}}
 \mathbb E_{\rm GW}\|P_{T,n}-U_{T,n}\|_{\rm TV}
   =2\Phi\!\left(\frac{\sigma\sqrt{\tau}}{2m}\right)-1 .
 \tag{1}
\]
The policy choosing children in proportion to their furthest visible descendant counts attains this limit. The same conclusions for \(\tau=0,\infty\), with limits 0 and 1, are in the companion. Thus for every sequence of admissible integer radii the optimum differs by \(o(1)\) from the right hand side of (1) with \(\tau=n/m^r\). This is an annealed expectation of the conditional total variation, not a claim that the conditional error concentrates at each critical parameter. The lower bound is uniform over histories and allowed randomization.

## 1. Notation, likelihoods, and the spine clock

Use the companion notation \(k=n-r\), \(W_\ell=|T_\ell|/m^\ell\), and \(Q_n(dT,v)=m^{-n}\mathbb P_{\rm GW}(dT)1_{\{v\in T_n\}}\). Let \(R_n(dT,v)=\mathbb P_{\rm GW}(dT)U_{T,n}(v)\) and \(P_n(dT,v)=\mathbb P_{\rm GW}(dT)P_{T,n}(v)\); thus \(dR_n/dQ_n=1/W_n\). Before step \(j<k\) the tree and prefix are revealed through depth \(j+r\) and \(j\), respectively. The selected subtree has \(N_j\) vertices at relative depth \(r\). The total offspring at these vertices in the next reveal is \(S_j\), and put \(u_j=S_j/(mN_j)\). Given this pre-reveal history, under \(P_n\) the new offspring are independent ordinary copies of \(Z\), regardless of the policy. Under \(Q_n\) their joint law is tilted by \(u_j\). The child choice occurs *after* this reveal; under \(Q_n\) it is proportional to the child’s visible depth-\(r\) population. These facts are exact by counting mean extensions of the already selected prefix, as in the companion. The scores below depend only on the pair \((T,v)\); they need no knowledge of the policy.

Realize all \(Q_n\) observations on the infinite size-biased spine space \(\widehat Q\). Concretely, at each spine vertex use the size-biased offspring law \(z\mathbb P(Z=z)/m\), select a uniform spine child, and attach ordinary independent GW trees to the other children. These packages are independent identically distributed along the spine, so the shift of the rooted descendant tree and remaining spine is stationary and ergodic. The root truncation and its distinguished vertex at level \(n\) have the \(Q_n\) marginal: each designated spine child cancels the size-bias factor \(z\), leaving \(m^{-n}\) times the ordinary tree probability. This is the classical construction in [LPP, *Conceptual proofs of \(L\log L\) criteria*, §2, (2.1)–(2.2)](https://arxiv.org/pdf/math/0404083#page=4). The complete tree marginal under \(\widehat Q\) is \(W\,d\mathbb P_{\rm GW}\), since \(W_\ell\to W>0\) a.s. and in \(L^2\) under ordinary GW and \(\mathbb E[W\mid T_{\le\ell}]=W_\ell\).

Let \(T^{v_j}\) denote the descendant tree at the \(j\)th spine vertex, and \(f_r(T)=m^r/|T_r|\). Under the tilted tree marginal \(W\,d\mathbb P_{\rm GW}\), \(f_r\to 1/W\) a.s. and in \(L^1\): the means are exactly 1, by conditioning \(W\) on level \(r\), and the limit also has mean 1. Hence
\[
 \frac1k\sum_{j<k} f_r(T^{v_j})\longrightarrow 1
       \quad\text{in }L^1(\widehat Q).
\]
Indeed replace the varying \(f_r\) by \(1/W\) on each shifted tree with average \(L^1\) error at most \(\|f_r-1/W\|_1\), then use the ergodic theorem in \(L^1\) (truncate the integrable observable before applying the theorem). Since \(r=O(\log n)\), \(r\to\infty\), \(k/m^r\to\tau\), and \(1/N_j=m^{-r}f_r(T^{v_j})\), the clock \(\sum_{j<k}1/N_j\) converges to \(\tau\) in \(L^1\). Choose \(K_n=\max(1,\lfloor m^{r/2}\rfloor)\) and keep only steps with \(N_j\ge K_n\). The discarded clock has expectation
\[
 \frac{k}{m^r}\,\mathbb P_{\rm GW}(Z_r<K_n)\longrightarrow0
 \tag{2}
\]
because each \(N_j\) is size-biased \(Z_r\) under \(\widehat Q\), and \(Z_r/m^r\to W>0\) under ordinary GW. Thus the kept clock still tends to \(\tau\).

## 2. Finite-variance local expansions and stable testing under uniform

Write \(\alpha=\sigma^2/m^2\), and let \(U_N\) be the normalized mean of \(N\) independent ordinary offspring, so \(\mathbb E U_N=1\). Denote the ordinary law by a minus subscript and its tilt by density \(U_N\) by a plus subscript. Then as \(N\to\infty\),
\[
 \mathbb E_\pm\log U_N=\pm\frac{\alpha}{2N}+o(N^{-1}),\qquad
 \operatorname{Var}_\pm(\log U_N)=\frac{\alpha}{N}+o(N^{-1}),
 \tag{3}
\]
and for every \(\epsilon>0\),
\[
 N\,\mathbb E_\pm[(\log U_N)^2 1_{\{|\log U_N|>\epsilon\}}]\longrightarrow0.
 \tag{4}
\]
All these means in absolute value and second moments are bounded by \(C/N\) for every \(N\). To see this, the classical CLT and equality of the limiting and finite variances give uniform integrability of \(N(U_N-1)^2\). Specifically the variables converge in distribution to the square of \(N(0,\alpha)\) and their nonnegative means all equal \(\alpha\); truncation proves uniform integrability. On \(u\ge1/m\), the functions \(\log u-(u-1)\), \(u\log u-(u-1)\), \((\log u)^2\), and \(u(\log u)^2\), divided by \((u-1)^2\), are bounded and tend to \(-1/2,1/2,1,1\), respectively, at 1. Taking expectations, the centering \(E(U_N-1)=0\) supplies (3); restricting the last two ratios to \(|\log u|>\epsilon\) gives (4) by uniform integrability. This does not require any offspring moment above two, even under the tilted law.

For predictable keep/stop decisions restricted to \(N_j\ge K_n\), (3) gives conditional drift \(\pm\alpha/2\) times the kept clock up to \(o(1)\) whenever that clock is bounded, and conditional variance \(\alpha\) times it up to \(o(1)\). The conditional Lindeberg sums of centered scores tend to zero, since (4) is uniform over \(N\ge K_n\to\infty\), multiplied by the bounded clock. Thus if the clock converges in probability to \(c>0\) with a deterministic upper bound, the score tends to \(N(\pm\alpha c/2,\alpha c)\). For a short direct verification of the martingale CLT used here, let \(X_i\) be the centered scores and \(v_i\) their conditional variances. We have \(\max_i v_i=o(1)\), \(\sum_i v_i\le C\) and the conditional Lindeberg sums tend uniformly to zero. The conditional Taylor errors in \(\mathbb E[e^{itX_i}\mid\mathcal F_i]-(1-t^2v_i/2)\), where \(\mathcal F_i\) is the pre-score history, sum in expectation to \(o(1)\): truncate at \(\epsilon\), bound the sum by \(C_t\epsilon\sum_i v_i+C_t\sum_i\mathbb E[X_i^2 1_{\{|X_i|>\epsilon\}}\mid\mathcal F_i]\), then send \(\epsilon\downarrow0\). Telescoping the expectations of \(\exp(it\sum_{i<j}X_i+t^2\sum_{i<j}v_i/2)\) from \(j=0\) gives limit 1 at the end, since \(\sum v_i^2=o(1)\) and the exponential weights are bounded. Replacing \(\sum v_i\) there by its constant probability limit gives the claimed Gaussian characteristic function.

Under \(\widehat Q\), these Gaussian limits transfer to \(R_n\) on the observed finite pair. For fixed \(J\), the bounded density \(1/W_J\le m^J\) has \(\widehat Q\)-mean 1 and is measurable in the initial truncation once \(J\le r\). Applying the same proof after tilting by it leaves each conditional score law unchanged and preserves convergence in probability of the clock. Also \(1/W_\ell\to1/W\) in \(L^1(\widehat Q)\) by the same equal-mean argument as above. Replacing \(1/W_n\) by \(1/W_J\) in expectations of bounded tests therefore has error bounded by the test norm times \(\|1/W_n-1/W\|_1+\|1/W-1/W_J\|_1\); take \(n\to\infty\) then \(J\to\infty\). This proves the transfer whenever the limiting test is bounded continuous or has a Gaussian-null discontinuity set. In particular a score tied to the observed clock can be tested under ordinary-tree uniform sampling without mistaking the tilted tree marginal for the ordinary one.

## 3. Lower bound for every policy: a stopped observable test

Fix \(0<c<\tau\). Add \(1/N_j\) to the clock at each eligible stage \(N_j\ge K_n\) until it first reaches \(c\); include the crossing increment and then stop. Accept the uniform hypothesis on the event \(A_n\) that the clock crosses before the genuine stages end and the stopped sum of the retained \(\log u_j\) is nonnegative. Under \(\widehat Q\) the crossing occurs with probability tending to one by (2) and the clock limit. The stopped clock converges to \(c\) and is always at most \(c+1/K_n\); the crossing decision is predictable because \(N_j\) is known before seeing \(u_j\). Equations (3)–(4) and §2 give
\[
 R_n(A_n)\longrightarrow \Phi\!\left(\frac{\sqrt{\alpha c}}{2}\right).
 \tag{5}
\]

Under any sampler \(P_n\) the reveal scores instead have the ordinary minus law. For bounding the acceptance probability only, if the genuine clock fails to cross, append independent dummy ordinary observations of frontier width \(K_n\) to complete the same clock. In the extended filtration this takes at most \(\lceil cK_n\rceil+1\) observations; pad by zeros if needed. Their use is measurable from the past, and their ordinary conditional laws are unchanged. Now the final clock lies in \([c,c+1/K_n]\) on every path. The terminal extended score converges to \(N(-\alpha c/2,\alpha c)\) by §2 along **any sequence of policies**, because the expansion, bound and overshoot do not depend on the policies. On \(A_n\) no dummy observations contribute, so
\[
 \limsup P_n(A_n)\le \Phi\!\left(-\frac{\sqrt{\alpha c}}{2}\right).
 \tag{6}
\]
The dummy variables are not part of the test or of the sampler. Since \(P_n,R_n\) have the same tree marginal, their joint total variation equals the expectation of the tree-conditional total variations (sum the absolute differences over leaves, then integrate). Apply (5)–(6) and then let \(c\uparrow\tau\). This is the desired all-policy lower bound; testing the score at its actual terminal random clock without this stopping step would not suffice.

## 4. Matching upper bound for proportional short-frontier counts

For the proportional policy \(P^{\rm prop}_{T,n}\), the full log likelihood under \(R_n\) is
\[
 L_n=\log\frac{U_{T,n}(v)}{P^{\rm prop}_{T,n}(v)}
     =\log(W_r/W_n)+\sum_{j<k}\log u_j ,
 \tag{7}
\]
by the companion’s product formula. Under \(\widehat Q\), the discarded \(N_j<K_n\) scores have sums tending to zero in probability: the total expected absolute predictable drift is \(O(1)\) times (2) by (3), and the centered martingale has variance at most the same bound by orthogonality of differences. Cap the remaining clock just after crossing \(2\tau\) for purposes of applying §2; this changes the retained sum with probability tending to zero. Its terminal clock then tends to \(\tau\), so its sum tends to \(N(\alpha\tau/2,\alpha\tau)\). Also \(\log(W_r/W_n)\to0\) on the infinite spinal space. All these convergences in probability remain valid under each bounded initial tree tilt, so §2 transfers the limit law of \(L_n\) to \(R_n\).

Finally \(\mathbb E_{\rm GW}\|P^{\rm prop}_{T,n}-U_{T,n}\|_{\rm TV}=\mathbb E_{R_n}(1-e^{-L_n})_+\). This is a bounded continuous test. If \(G\sim N(v/2,v)\), multiplying its density by \(e^{-G}\) gives the density of \(N(-v/2,v)\). Consequently \(\mathbb E(1-e^{-G})_+=2\Phi(\sqrt v/2)-1\). Put \(v=\alpha\tau\) to get equality in (1). The extension to every sequence of radii follows by taking subsequences with \(n/m^r\) convergent in \([0,\infty]\) and using the companion at the two endpoints.
