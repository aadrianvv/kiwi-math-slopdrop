# The almost-sure logarithmic constant for greedy matching on the line

Research proof, 19 December 2026.

Let \(U_1,U_2,\ldots\) be independent uniform points of \([0,1]\). Repeatedly match the two closest currently unmatched members of \(\{U_1,\ldots,U_n\}\), leaving one point if \(n\) is odd. If \(G_n\) is the sum of the lengths of its edges, then, almost surely,
\[
                     G_n=\frac{e^{-\gamma}}4\log n+O(\log\log n),      \tag{1}
\]
where \(\gamma\) is Euler's constant. In particular this proves the exact almost-sure asymptotic asked for by [Avis–Davis–Steele, §5, printed p.155 (1988)](https://scispace.com/pdf/probabilistic-analysis-of-a-greedy-heuristic-for-euclidean-2ccfvm1ltd.pdf#page=16) ([journal DOI](https://doi.org/10.1017/S0269964800000711)). [Frieze–McDiarmid–Reed (1990), main theorem, printed p.666](https://www.math.cmu.edu/~af1p/Texfiles/GREEDYMATCH.pdf#page=1) proved the expected order \(\Theta(\log n)\), as well as deterministic order bounds; that does not give the requested almost-sure equivalence or its leading constant. Focused searches did not locate an intervening proof of the latter. The unmarked survivor renewal and scalar-transform approach is related to the triple-merger work of [Faggionato–Roberto–Toninelli](https://arxiv.org/pdf/1112.4630#page=8); we include the exact continuous-cutoff law and the finite-boundary argument.

## 1. The survivor renewal on a rate-one Poisson line

Let every pair be compatible. For a finite cutoff \(t\), process edges of length \(<t\) in order, matching their endpoints only if both are free. The cutoff rule on the entire rate-one Poisson line is well-defined: the gaps \(>t\) isolate finite pieces almost surely. All edge lengths are distinct almost surely. A survivor \(z\) at cutoff \(t\) cannot be straddled by any accepted edge, since otherwise a shorter edge from either endpoint to \(z\) would have been accepted first. Conversely cutoffs on either side, with \(z\) surviving on both sides, glue at \(z\): any blocking edge across \(z\) would give a shorter blocker to \(z\) inside one side. The increasing-length greedy matching is the unique matching with no blocking edge of length \(<t\), by examining the first discrepant edge in each finite piece. This also applies to successive cuts and to independent Poisson intervals with specified endpoints.

For \(x>0\), let \(u(x,t)\) be the probability that in such an interval \([0,x]\) with both endpoints specified, the cutoff leaves just the endpoints unpaired. Set
\[
 K_t(z)=\int_0^\infty e^{-zx}u(x,t)\,dx,\qquad c(t)=u(t,t).
\]
The right endpoint at distance \(t\) in \(u(t,t)\) has not yet been considered as a partner of the left endpoint. If \(s(t)\) denotes survival of a specified root on the right half-line, it is positive at finite \(t\), by the chance of an initial gap \(>t\). On that survival event there is a next surviving point almost surely, since points surrounded by two gaps \(>t\) occur infinitely often. By Poisson insertion and cutting at the next survivor, its distance has density \(u(x,t)\): the interval probability is multiplied by \(s(t)\) for the independent half-line beyond the new point and divided by \(s(t)\) for conditioning on root survival. Thus \(K_t(0)=1\). The identical argument for a finite sequence of successive survivor positions gives the product of the interval densities, since each specified survivor is a cut and the remaining right half-line pays just one factor \(s(t)\). On the full line, cutting at its specified root multiplies the two independent half-line survival probabilities. Hence under its ordinary spatial law the survivor process is stationary, with intensity \(s(t)^2\); under its point-Palm law the left and right gaps are independent iid with density \(u(x,t)\). Also the one-sided matching hazard is \(-s'(t)=c(t)s(t)\): if an edge of length \(t\) matches the root on the right half-line, its endpoints are free just before \(t\), every interior point is already paired, and the half-line beyond the right endpoint survives independently. Poisson insertion in the location of that endpoint gives the hazard density.

The exact interval equation is
\[
   K_t(z)=\frac{1}{1+z}+
      \int_0^t e^{-zh}c(h)\big(K_h(z)^2-1\big)\,dh,\qquad z>0.        \tag{2}
\]
In fact the initial event contributing to \(u\) is the empty interior. Otherwise a successful interval first becomes good at its last interior matched edge, of some length \(h\). Just before that edge, the interval has four surviving points: its two endpoints and the two ends of the edge. Cut at the latter two; the three pieces are independent, their probabilities are the two flank kernels and the middle factor \(u(h,h)\). Conversely those three events glue, and the middle edge then removes the last interior pair. Integrating over the two ordered Poisson points and the outer interval length gives the product in (2), with no factor of two. Once good, the interval stays good until its own endpoint edge is processed. The loss is therefore the full-length kernel \(c(h)\) at \(x=h\), the \(-1\) term in (2). All these identities can first be written as separate nonnegative integrals for births and endpoint losses, so finite local integrability suffices.

Since \(u(x,t)=0\) for \(x<t\), we have \(K_t(z)\le e^{-zt}\). Integrating the \(\operatorname{artanh}\) transform of (2) to infinity gives
\[
  \int_0^\infty e^{-zh}c(h)\,dh
       =\operatorname{artanh}\frac1{1+z}
       =\frac12\log\frac{z+2}{z}.
\]
Thus \(c(h)=(1-e^{-2h})/(2h)\) almost everywhere. Put
\[
 I(t)=\int_0^t\frac{1-e^{-2h}}h\,dh,\qquad \rho_t=s(t)^2=e^{-I(t)}.
\]
We have \(I(t)=\log(2t)+\gamma+\int_{2t}^\infty e^{-u}du/u\), and hence
\[
             \int_0^T\rho_t\,dt=\frac{e^{-\gamma}}2\log T+O(1)
                  \quad (T\to\infty).                               \tag{3}
\]

## 2. Uniform counting on the relevant length scales

Let \(D_t\) be the typical survivor gap. A quantitative advantage of (2) is a uniform exponential moment for \(D_t/(1+t)\). For positive \(z\), put
\[
 Q_t(z)=\frac{1-K_t(z)}{1+K_t(z)}
       =\frac{z}{z+2}
          \exp\left[\int_0^t e^{-zh}\frac{1-e^{-2h}}h\,dh\right].
\]
The expression on the right is analytic on \(|z|\le a/(1+t)\), for instance with \(a=1/32\), and has modulus at most \(1/2\) there. Indeed \(I(t)\le 2+\log(1+t)\), and the change in the integral from \(z=0\) is at most \(|z|t e^{|z|t}\le ae^a\). Thus \((1-Q_t)/(1+Q_t)\) analytically extends \(K_t\) to this disk with modulus at most \(3\). For each \(m\), differentiating the actual Laplace transform at positive real \(z\) and letting \(z\downarrow0\) by monotone convergence gives \(\mathbb E D_t^m=(-1)^m K_t^{(m)}(0)\). Cauchy's bound and the exponential series now give \(\sup_{t\ge0}\mathbb E\exp[a D_t/(2(1+t))]\le4\). Also
\(\mu_t=\mathbb E D_t=-K_t'(0)=e^{I(t)}=\rho_t^{-1}\), which is comparable to \(1+t\) uniformly.

Consequently sums of \(m\) iid gaps \(D_{t,j}\) have the uniform bound
\[
 \Pr\big(\big|\textstyle\sum_{j=1}^m D_{t,j}-m\mu_t\big|>\varepsilon m\mu_t\big)
           \le 2e^{-c\varepsilon^2 m}\qquad(0<\varepsilon\le1/2).
\]
For clarity, the normalized variables \(D_{t,j}/\mu_t\) have mean one and a uniform exponential moment at a fixed positive parameter, so the log-mgf after centering is bounded by a fixed constant times the squared parameter on a fixed neighborhood of zero; Chernoff's estimate gives the bound. The first survivor distance to the right of a fixed spatial origin is the stationary renewal residual; its tail at \(x\) is \(\rho_t\mathbb E[(D_t-x)_+]\). This follows by assigning each real position to the gap containing it and using Palm inversion. The same inversion size-biases only the straddling gap, leaving subsequent gaps iid. Thus the residual also has a uniform exponential tail in \(x/\mu_t\).

Let \(N_n(t)\) count survivors on the full line lying in \([0,n]\). Writing \(L=n/\mu_t\), the preceding bounds give, with absolute constants,
\[
 \Pr\big(|N_n(t)-L|>\varepsilon L\big)
         \le C e^{-c\varepsilon^2 L}
         \quad(0<\varepsilon\le1/2,\ \varepsilon L\ge C).
\]
For the upper tail, \(m\) gaps with \(m\ge (1+\varepsilon/2)L\) would have sum at most \(n\); for the lower tail first discard the event that the residual exceeds \(\varepsilon n/4\), then use the upper-tail gap bound with \(m\le(1-\varepsilon/2)L\) and target \(n-\varepsilon n/4\). Integer roundings are absorbed by the given condition.

Take \(T_n=n/(\log n)^4\) and \(\varepsilon_n=1/\log n\). For \(0\le t\le T_n\), \(n/\mu_t\ge c(\log n)^4\). A mesh geometric in \(1+t\) with adjacent ratio \(1+\varepsilon_n\) has \(O((\log n)^2)\) points, including the last endpoint. Since \(N_n(t)\) is nonincreasing and \(|(\log\rho_t)'|\le4/(1+t)\), monotone interpolation gives
\[
        N_n(t)=n\rho_t\big(1+O(1/\log n)\big)
                   \quad\text{uniformly for }0\le t\le T_n          \tag{4}
\]
outside an event of probability \(O((\log n)^2e^{-c\log^2 n})\).

## 3. A deterministic one-cut discrepancy bound

Compare the greedy cutoff process on a line configuration with that on the part to the right of a cut \(a\); count discrepancies in the alive/free bits only at retained vertices. For a Poisson configuration work within the finite components at the largest cutoff under consideration; the argument itself is finite. At an edge internal to the retained part, if both processes accept there is no change in discrepancies. If only one accepts, at least one endpoint was already a discrepancy; when exactly one was, the discrepancy moves to the other endpoint, and when both were, they vanish. Thus an internal edge cannot increase the discrepancy count. An edge entirely on the discarded side cannot affect it. Only a crossing edge accepted in the original process can create a discrepancy.

Accepted edges crossing the cut are nested. Otherwise the earlier, shorter of two interlacing edges straddles a vertex still alive for the later edge, which was impossible. List the crossings in increasing length, hence from inner to outer. Before the first crossing the retained bits agree, and the crossing causes at most one discrepancy. Suppose this has held after the preceding crossing, and let \(b\) be the retained endpoint of the next one. This point is original-alive throughout until its crossing. The previous crossing's retained endpoint lies strictly between \(a\) and \(b\); any remaining single discrepancy originates there. It cannot move strictly past \(b\): until it reaches \(b\), that vertex is free in both processes and blocks any straddling accepted edge in either. If it reaches \(b\), it is necessarily original-only free and cannot move again before this crossing, because that would require an original match involving \(b\). Finally a discrepancy strictly between \(a\) and \(b\) just before the crossing is impossible. It and \(b\) would both be free in one process, at a separation strictly shorter than the upcoming crossing, so would have paired earlier. The next crossing therefore either erases the discrepancy at \(b\) or creates one from none. This proves at most one discrepancy at every cutoff. The analogous statement holds for retaining the left side.

Apply the comparison first for keeping \([0,\infty)\), then for keeping its points in \([0,n]\). If \(N_n^{\rm cut}(t)\) counts survivors in the process run only on \([0,n]\), the triangle inequality gives
\[
                 |N_n^{\rm cut}(t)-N_n(t)|\le2
                      \quad\text{at every cutoff}.                   \tag{5}
\]
In particular there is no random boundary-size term to be estimated.

## 4. Conditioning and integration

Let \(\eta_n\in\{0,1\}\) be the parity of the number of Poisson points in \([0,n]\). The total edge length of their finite greedy matching, divided by \(n\), equals
\[
              \frac1{2n}\int_0^n
                       \big(N_n^{\rm cut}(t)-\eta_n\big)\,dt.          \tag{6}
\]
Indeed each matched edge contributes two surviving endpoints up to its own length, and the one possible terminal unmatched point contributes the subtracted constant. At any positive cutoff the surviving points in this interval are \(t\)-separated, so \(N_n^{\rm cut}(t)\le1+n/t\). Accordingly the contribution in (6) from \(T_n\le t\le n\) is nonnegative and at most
\(\frac12\log(n/T_n)+\frac12=O(\log\log n)\).
On the earlier range, (4) and (5) give
\[
    \frac1{2n}\int_0^{T_n}\big(N_n^{\rm cut}(t)-\eta_n\big)\,dt
       =\frac12\int_0^{T_n}\rho_t\,dt+O(1)
       =\frac{e^{-\gamma}}4\log n+O(\log\log n),
\]
using (3).

Condition on exactly \(n\) Poisson points in \([0,n]\). This costs at most \(C\sqrt n\) in the failure probability in (4), by the Poisson formula and Stirling's bound. After dividing positions by \(n\), the conditioned finite point set is precisely an iid uniform sample on \([0,1]\), and (6) is its \(G_n\). The resulting failure probabilities are summable over \(n\). Borel–Cantelli applies to the actual iid prefixes, without requiring the Poissonizations for different \(n\) to be coupled. This proves (1), including along the even subsequence in the perfect-matching convention.
