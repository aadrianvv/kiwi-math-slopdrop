# Exact domination and monopoly criteria for the time-dependent Pólya urn

**Original scope.** In the single-draw, linear urn introduced by [Pemantle (1990), §§1–2](https://www2.math.upenn.edu/~pemantle/papers/timedependenturn.pdf), [Sidorova (2018), PDF pp. 2–3, Theorems 1.1–1.2 and Remark 3](https://arxiv.org/pdf/1807.04844#page=3) studies positive-probability domination when the total-square criterion does not already give almost-sure domination. She obtains several growth/regularity conditions and explicitly leaves domination without monopoly unexplained. Sidorova’s Lemma 2.2 and (2.2) already use a quadratic-rough upper Laplace backward composition; the new step is the exact nonlinear two-sided stopped comparison and transfer. We give deterministic tests for both phase diagrams and for the strict gap, for every reinforcement schedule, including arbitrary positive real weights. The tests are scalar monotone recursions, not claims that a single summability expression or a finite decision suffices for arbitrary infinite input. Pemantle's almost-sure domination criterion, Sidorova's reciprocal-time test for positive monopoly probability, and her positive sufficient regimes are prior.

## 1. Deterministic test and statement

Take initial masses both positive, with total \(T_0\), and deterministic increments \(\sigma_i>0\). Put \(T_n=T_0+\sum_{i=1}^n\sigma_i\), \(r_i=\sigma_i/T_i\). If \(X_n\) is the white share and \(I_i\) is the next white indicator, the recursion is \(X_i=(1-r_i)X_{i-1}+r_i I_i\), with \(I_i\mid\mathcal F_{i-1}\) Bernoulli of mean \(X_{i-1}\). This bounded martingale has limit \(X_\infty\). Let \(D_0=\{X_\infty=0\}\), \(M_0=\{I_i=0\text{ eventually}\}\), with \(D_1,M_1\) their color reversals, \(D=D_0\cup D_1\), \(M=M_0\cup M_1\).

For \(i\ge1\) and \(u\in[0,\infty]\) define
\[
 \phi_i(u)=(1-r_i)u+1-e^{-r_i u},\qquad
 \Phi_{n,N}=\phi_{n+1}\circ\cdots\circ\phi_N,\qquad
 \beta_n=T_n\sum_{i>n}\frac{1}{T_{i-1}},
\]
with \(\phi_i(\infty)=\infty\) and the empty composition the identity. Define two numbers from the schedule alone:
\[
 c_n=\sup_{\lambda>0}\ \inf_{N\ge n}\Phi_{n,N}(\lambda),
 \qquad
 m_n=\inf_{N\ge n}\Phi_{n,N}(\beta_N).                                  \tag{1}
\]
Every displayed infimum is a decreasing limit in \(N\); the supremum is an increasing limit in \(\lambda\). Indeed \(\phi_i\le\mathrm{Id}\), and \(\phi_N(\beta_N)\le(1-r_N)\beta_N+1=\beta_{N-1}\) holds in the extended sense. Both sequences satisfy
\[
 c_{n-1}=\phi_n(c_n),\qquad m_{n-1}=\phi_n(m_n),                        \tag{2}
\]
by monotone limits and extended continuity. As \(\phi_n\) is strictly increasing on \([0,\infty]\), an equality or a strict inequality between the two numbers at one time propagates in both directions.

**Theorem.** The probabilities \(\mathbb P(D)\) and \(\mathbb P(M)\) are respectively \(0\), strictly between \(0\) and \(1\), or \(1\) according as \(c_0\) and \(m_0\) respectively are \(\infty\), strictly between \(0\) and \(\infty\), or \(0\). Moreover \(0\le c_0\le m_0\) and
\[
 \mathbb P(D\setminus M)>0\quad\Longleftrightarrow\quad c_0<m_0.          \tag{3}
\]
In fact the test for the gap works for either specific losing color. The older checks are \(c_0=0\) iff \(\sum_i r_i^2=\infty\), and \(m_0=\infty\) iff \(\sum_i 1/T_i=\infty\). The genuinely new determinations are the other two endpoints \(c_0=\infty,m_0=0\) and the equality versus strict gap in (3).

## 2. Two-sided stopped Laplace comparison

For \(x\in[0,1]\) the one-step conditional exponential is
\[
 \mathbb E[e^{-\lambda X_i}\mid X_{i-1}=x]
 =e^{-\lambda(1-r_i)x}\bigl(1-x(1-e^{-r_i\lambda})\bigr).
\]
Fix \(0<\delta<1\), \(a=1-\delta\). For \(x\le\delta\) and \(t\ge0\),
\[
 1-e^{-t}\ \le\ \frac{-\log(1-x(1-e^{-t}))}{x}
       \ \le\ \frac{1-e^{-at}}a,                                     \tag{4}
\]
with continuous convention at \(x=0\). The left bound holds for every \(0\le x\le1\) by \(-\log(1-z)\ge z\). To see the right bound, the middle derivative in \(t\) is \(1/(x+(1-x)e^t)\le e^{-(1-x)t}\le e^{-at}\) by convexity of the exponential; all terms start at zero. Thus the one-step upper exponential map is \(\phi_i\) and the lower one, while \(X_{i-1}\le\delta\), is \(u\mapsto a^{-1}\phi_i(au)\).

Here are the exact conditional bounds, for \(z_n=c_n,E=D_0\) or \(z_n=m_n,E=M_0\):
\[
 \mathbb P(E\mid\mathcal F_n)\le e^{-X_n z_n},\qquad
 \mathbb P(E\mid\mathcal F_n)\ge e^{-X_n z_n/a}-X_n/\delta
                    \quad\text{on }\{X_n\le\delta\}.                  \tag{5}
\]
For the proof use a finite terminal time \(N\) first. Given terminal upper parameter \(u_N\), compose \(u_{j-1}=\phi_j(u_j)\), so \(e^{-X_j u_j}\) is a supermartingale over \(n\le j\le N\). For a lower terminal parameter \(v_N\), compose \(v_{j-1}=\phi_j(av_j)/a\). Stop \(e^{-X_j v_j}\) at \(\zeta=\inf\{j\ge n:X_j>\delta\}\). It is a submartingale up to and after this stopping, by (4) applied at the pre-step share. The conditional probability of \(\zeta\le N\) is at most \(X_n/\delta\) by optional stopping of the nonnegative share martingale. If the true terminal payoff lies above \(e^{-X_N v_N}\) on \(X_N\le\delta\) and is nonnegative everywhere, its conditional expectation is therefore at least \(e^{-X_n v_n}-X_n/\delta\): on an exit path the stopped exponential costs at most one. This is a single exit error.

For \(D_0\) use the terminal payoff \(e^{-\lambda X_N}\), \(u_N=v_N=\lambda\). First let \(N\to\infty\) for the fixed \(\lambda\), using bounded convergence; only then let \(\lambda\to\infty\), which makes the payoff the indicator of \(D_0\). The upper exponent becomes \(c_n\) and the lower one \(c_n/a\) (the same limit with \(a\lambda\) in place of \(\lambda\)). For \(M_0\) take as terminal payoff the conditional probability of no white draws after \(N\), namely
\[
 G_N(x)=\prod_{i>N}\left(1-x\frac{T_N}{T_{i-1}}\right).
\]
Indeed on that history the white mass is frozen at \(xT_N\). If \(\beta_N<\infty\), this lies below \(e^{-x\beta_N}\), and above \(e^{-x\beta_N/a}\) when \(x\le\delta\), by the bound \(-\log(1-xv)\le xv/a\) for \(0\le v\le1\). Choose \(u_N=\beta_N,\ v_N=\beta_N/a\); the events of no white draws after \(N\) increase to \(M_0\), giving (5). If \(\beta_N=\infty\) for one, hence all \(N\), the product vanishes for every reachable \(x>0\), so \(M_0\) is null and (5) follows with \(m_n=\infty\).

## 3. Exact gap and trichotomies

Use a second, nonnegative-share process \(Y_i=(1-r_i)Y_{i-1}+r_i J_i\), where \(J_i\mid\mathcal G_{i-1}\) is Poisson of mean \(Y_{i-1}\), from any deterministic \(Y_0>0\). It is a nonnegative integrable martingale, so it has a finite a.s. limit \(Y_\infty\). The conditional Laplace transition is exactly \(\exp(-Y_{i-1}\phi_i(\lambda))\). In particular successive compositions, with the same order of the \(N\) and \(\lambda\) limits as in §2, give
\[
 \mathbb P(Y_\infty=0\mid\mathcal G_n)=e^{-Y_n c_n}.
\]
Conditionally on the state at \(N\), if all subsequent counts are zero the deterministic share just before step \(i\) is \(Y_N T_N/T_{i-1}\). Multiplying the corresponding Poisson zero probabilities gives \(\exp(-Y_N\beta_N)\) exactly. Backward composition and increasing \(N\) therefore give
\[
 \mathbb P(J_i=0\text{ eventually}\mid\mathcal G_n)=e^{-Y_n m_n}.
\]
All finite-time states stay positive since \(1-r_i>0\). If \(T_\infty=\infty\), eventual zero counts imply \(Y_\infty=0\). If \(T_\infty<\infty\), \(\beta_N=\infty\) and the eventual zero event is null; also \(\Phi_{n,N}(\lambda)\ge\lambda T_n/T_N\) gives \(c_n=\infty\). This proves \(c_n\le m_n\) in all cases. For the Bernoulli process \(M_0\subseteq D_0\) follows identically from the frozen white mass when \(T_\infty=\infty\), and the all-zero product vanishes if \(T_\infty<\infty\).

If \(c_0=m_0=\infty\), (5) implies \(D_0\) is null. Otherwise if \(c_0=m_0\), all the later numbers are equal and finite. On \(D_0\), conditional probabilities of \(D_0\) converge to one by the upward martingale convergence theorem. The upper bound in (5) then forces \(X_n c_n\to0\). As \(X_n\to0\) there, the lower bound for \(M_0\) with \(\delta=1/2\) now forces its conditional probabilities to converge to one. Thus \(D_0\setminus M_0\) is null.

Suppose \(c_0<m_0\) and first take \(\beta_0<\infty\). The Poisson process has a positive-probability event \(Y_\infty=0\) with not eventually zero counts, since its two exact exponential probabilities differ. On this event the conditional probabilities tend respectively to one and zero. Thus \(Y_n c_n\to0\), \(Y_n m_n\to\infty\), and \(Y_n\to0\). In particular the deterministic sequences obey \(m_n\to\infty\) and \(c_n/m_n\to0\). In the Bernoulli process, condition on the finite history of all black draws through a deterministic time \(n\); its probability is positive because both colors retain their initial positive mass at every finite time. There the white share is \(x=W_0/T_n\), where \(W_0>0\) is the initial white mass. For large \(n\), \(x<1/2\), and \(xm_n\le W_0\sum_{i>n}1/T_{i-1}\to0\). The conditional gap in (5), now with \(\delta=1/2\), is at least
\[
 e^{-2x c_n}-e^{-x m_n}-2x
 \ \ge\ x\bigl[e^{-x m_n}(m_n-2c_n)-2\bigr]>0
\]
for all sufficiently large \(n\), proving a positive Bernoulli gap. If \(\beta_0=\infty\), \(M_0\) is null and \(c_0<\infty\). More generally whenever \(c_0<\infty\), (2) and \(\phi_i(u)\ge(1-r_i)u\) give \(c_n/T_n\le c_0/T_0\). Necessarily \(T_\infty=\infty\) as noted above. On the same finite all-black prefixes \(x\to0\) while \(x c_n\le W_0 c_0/T_0\), so the lower bound for \(D_0\) is positive for large \(n\). This completes the strict-gap argument, and also shows that \(D_0\) is positive iff \(c_0<\infty\). The arguments apply to the other color as well.

For completeness let \(g(t)=t-1+e^{-t}\), so \(\phi_i(u)=u-g(r_i u)\). For fixed \(\lambda>0\) and \(u_i\le\lambda\), \(g(r_i u_i)\ge k_\lambda r_i^2u_i^2\) for a positive \(k_\lambda\). Along a finite composition ending at \(\lambda\), \(1/u_{i-1}-1/u_i\ge k_\lambda r_i^2\); a divergent square sum therefore gives \(c_0=0\). Conversely \(g(t)\le t^2/2\), so when the square sum is finite one can choose small \(\lambda\) with \(\Phi_{0,N}(\lambda)\ge \lambda-(\lambda^2/2)\sum_i r_i^2\ge\lambda/2\) uniformly in \(N\), giving \(c_0>0\). The urn identity
\[
 \mathbb E[X_\infty(1-X_\infty)]
       =X_0(1-X_0)\prod_i(1-r_i^2)
\]
follows by conditional variance at each step and bounded convergence. Thus \(D\) is certain exactly when \(c_0=0\). Since \(m_0\le\beta_0\) and an infinite reciprocal sum gives \(m_0=\infty\), it follows that \(m_0=\infty\) precisely in the established no-monopoly regime; for \(\beta_0<\infty\) the positive probability of an all-black future also follows directly from \(G_0(X_0)>0\). Lastly, \(m_0=0\) implies \(c_0=0\) and zero gap, hence certain monopoly. If \(m_0>0\), then either \(c_0>0\) and domination is not certain, or \(c_0=0<m_0\) and the gap is positive. This finishes the theorem.

## 4. Every feasible probability phase occurs, even with integer increments

The usual \(\sigma_n=1\) gives \(D=M=0\) in probability, \(\sigma_n=n\) gives \(D=M\) a.s. with probability strictly between zero and one, and doubling the total at every draw gives \(D=M\) certain. Here the first two claims also follow from one simple bound: when \(q_n=\sum_{i>n}r_i^2<\infty\), conditional second moments give
\[
 \mathbb E[X_\infty^2\mid\mathcal F_n]\le X_n^2+X_n q_n,\qquad
 \mathbb P(X_\infty>0\mid\mathcal F_n)\ge \frac{X_n}{X_n+q_n}.
\]
Thus on \(D_0\), \(X_n/q_n\to0\). In either first example \(r_n\gtrsim 1/n,\ q_n\lesssim 1/n\), so a white draw, which makes \(X_n\ge r_n\), can occur only finitely often on \(D_0\). This also removes the additional long-window regularity in Sidorova's Theorem 1.2 whenever \(r_n\asymp n^{-1}\), and proves equivalence of domination and monopoly in this schedule class whether the reciprocal sum converges or not.

The remaining regimes use stages \(j=1,2,\ldots\), each with one designated draw and then a finite filler block. For the intermediate-\(\mathbb P(D)\) constructions, prescribe target designated ratios \(\widehat r_j=2/(j+2)\). With total \(T\) before the designated draw use increment \(\lceil T\widehat r_j/(1-\widehat r_j)\rceil\); the actual ratio lies in \([\widehat r_j,\widehat r_j+1/T]\). Choose positive integer initial masses with \(p=X_0<1/100\). On histories without a white designated draw before stage \(j\), the unnormalized expectation of the current white share is at most \(p\prod_{i<j}(1-\widehat r_i)=2p/[j(j+1)]\). Indeed filler draws preserve the conditional expectation; at a designated draw the contribution on avoiding white multiplies the old share by \(1-r\) and includes a factor \(1-x\le1\). Summing these bounds on the chance of a first white designated draw gives at most \(2p\). On the event \(E\) of no white designated draw at any stage, the same expectation bound just after those draws tends to zero; hence \(X_\infty=0\) a.s. on \(E\). Their square ratios are summable because the target squares are summable and the pre-draw totals grow at least linearly in stage index. For the certain-\(D\) constructions instead use a designated draw doubling the total at every stage: the square sum diverges and the event \(E\) need not be used.

*Unit filler blocks.* If the total after the designated draw is \(U_j\), use increments 1 until the reciprocal clock \(\sum_{h=0}^{L_j-1}1/(U_j+h)\) is at least 1. Each block is finite and their clocks sum to infinity. Their square ratios sum to a finite number because they use distinct integer totals and increments 1. With the first designated schedule this gives \(0<\mathbb P(D)<1,\ \mathbb P(M)=0\); with the doubling schedule it gives \(\mathbb P(D)=1,\ \mathbb P(M)=0\).

*Growing filler blocks.* Use increment \(b_j=2^j\) in stage \(j\), \(b_0=1\), and take the minimal finite \(L_j\) with \(H_j=\sum_{h=0}^{L_j-1}1/(U_j+h b_j)\ge Cj/b_{j-1}\), where \(C=5\). All filler clock overshoots are at most \(1/U_j\). With initially \(T_0\ge2\), by induction \(U_j\ge b_j\) and
\[
 \log\frac{U_j+L_j b_j}{U_j}
 \ \ge\ b_j\sum_{h=1}^{L_j}\frac1{U_j+h b_j}
 \ \ge\ b_j(H_j-1/U_j)\ \ge\ 2Cj-1.
\]
Thus \(U_j\) grows at least as \(\exp(\kappa j^2)\) for some \(\kappa>0\), the pre-designated totals obey the comparable lower bound from the preceding block, and all reciprocals sum to a finite value. The sum of squared filler ratios in stage \(j\) is at most \(b_j/U_j\) by comparison to the decreasing integral, so they are again square summable. Initially each color has mass at least \(b_0\). If both colors were drawn in every previous filler block, both have mass at least \(b_{j-1}\) before the next block. The conditional chance to omit one of them throughout this block is at most \(2\exp(-b_{j-1} H_j)\le2e^{-Cj}\), by the frozen-mass product for each color. A union bound over the first failed block gives probability at least \(1-\sum_j2e^{-Cj}\) for the event \(G\) that both colors occur in every filler block. In particular \(E\cap G\) is positive for the first designated schedule. It gives \(0<\mathbb P(M)<\mathbb P(D)<1\). With the doubling schedule \(G\) still has positive probability and now \(0<\mathbb P(M)<\mathbb P(D)=1\). This exhibits all feasible zero/intermediate/one pairs, including both equality and strict separation in the intermediate/intermediate case.

*Priority boundary.* Targeted searches for the exact Sidorova/Pemantle urn, the gap in Remark 3, backward Laplace criteria and inhomogeneous Poisson branching located no prior transfer of the two scalar thresholds to Bernoulli reinforcement. The auxiliary process is a discrete-time real-mass branching process; its Laplace composition is elementary, not a novelty claim about branching processes. Sidorova's different [multi-draw/positive-feedback model](https://arxiv.org/abs/1809.02221) and later nonlinear stochastic-approximation work do not give the present single-draw linear criterion. No claim is made here about the density or singularity of the interior part of the limiting-share distribution.
