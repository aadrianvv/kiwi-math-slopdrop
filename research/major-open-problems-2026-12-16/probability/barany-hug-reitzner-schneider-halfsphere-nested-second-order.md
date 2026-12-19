# The second-order upper envelope for nested halfsphere hulls

This is a separate companion to the [first-order halfsphere envelopes](barany-hug-reitzner-schneider-halfsphere-hausdorff-envelopes.md) and the [sharp one-row tail](barany-hug-reitzner-schneider-halfsphere-sharp-upper-tail.md), in the model of [Bárány–Hug–Reitzner–Schneider (2016), §8](https://arxiv.org/pdf/1505.04672#page=16). In the nested iid model on a uniform hemisphere of \(\mathbb S^d\), \(d\ge2\), the spherical Hausdorff error satisfies
\[
            \limsup_{n\to\infty}
             \frac{nD_n/\pi-\log\log n}{\log\log\log n}=d+1
                                \qquad\text{a.s.}                  \tag{1}
\]
The independent-row coefficient \(d\) at its different \(\log n,\log\log n\) scales is in the sharp-tail companion. Here the extra unit comes from the time discretization and is not obtained by treating nested hulls as independently resampled.

## 1. Continuous sampling and the upper bound

Take a rate-one Poisson arrival process with independent uniform hemisphere marks, let \(N(t)\) count its arrivals by time \(t\), and write \(D(t)=D_{N(t)}\) for the nested error. For a deterministic time \(t\), the sharp one-row upper bound at error \(\delta=\pi x/t\), \(x\ge1\) and \(\delta\) small, is \(C x^{d-1}e^{-x}\). Put \(s_k=k/\log(k+1)\), \(t_k=e^{s_k}\), and \(g_\gamma(s)=\log s+\gamma\log\log s\). For large \(k\), the probability that \(t_k D(t_k)/\pi>g_\gamma(s_k)\) is at most
\[
             C s_k^{-1}(\log s_k)^{d-1-\gamma}
                \asymp k^{-1}(\log k)^{d-\gamma}.
\]
It is summable for \(\gamma>d+1\). Since \(D(t)\) is nonincreasing and \(s_{k+1}-s_k=O(1/\log k)\), multiplying the error bound at \(t_k\) by \(t_{k+1}/t_k\) adds at most \(O(1)\) to the normalized numerator \(tD(t)/\pi\). Also \(g_\gamma\) is eventually increasing. Thus the claimed upper bound follows for all times, by countable \(\gamma\downarrow d+1\).

## 2. A time-angle grid and independent-block lower bound

Fix \(a>1\), a sufficiently large fixed \(L>a+2\), and \(\gamma\le d+1\). The \(j\)-th independent arrival block is \((e^{j^a},e^{(j+1)^a}]\); denote its left endpoint by \(t_0\). Make tests only at log-times
\[
                  j^a+L\log j\ \le s=\log t\le (j+1)^a .
\]
Put \(x=x_j=g_\gamma((j+1)^a)\). In this interval use a mesh of spacing \(1/x\) in \(s\) and a separated covering net of mesh \(1/x\) on \(\mathbb S^{d-1}\), of order \(x^{d-1}\) directions. For each pair \((t,u)\) test emptiness of \(W(u,\delta_t)\) **in arrivals only from \((t_0,t]\)**, with \(\delta_t=\pi x/t\). Its exact mark mass is \(x/t\). The success probability is \(p_t=\exp[-x(1-t_0/t)]=(1+o(1))e^{-x}\), uniformly throughout the grid. For the number \(Y_j\) of successes,
\[
              \mathbb EY_j\asymp j^{a-1}x^d e^{-x}
                                \asymp j^{-1}(\log j)^{d-\gamma}.  \tag{2}
\]
The shortened interval still has length of order \(j^{a-1}\), and \(t_0/t\le j^{-L}\).

Here are the pair estimates, including simultaneous changes in time and angle. For tests \((t,u)\) and \((t',v)\) indexed with \(t\le t'\), write \(\Delta=\log(t'/t)\), \(\theta=|u-v|\), and \(W,W'\) for their respective lunes. The exact joint-to-first probability ratio is
\[
  \exp\big[-(t'-t)\mu(W')-(t-t_0)\mu(W'\setminus W)\big].           \tag{3}
\]
The first term in the negative exponent is \(x(1-e^{-\Delta})\). For \(0\le\Delta\le1\), compare the two directions first at the common smaller level \(\delta_{t'}\). The [angular mass bound (2) in the tail companion](barany-hug-reitzner-schneider-halfsphere-sharp-upper-tail.md) gives \(\mu(W(v,\delta_{t'})\setminus W(u,\delta_{t'}))\ge c \delta_{t'}\theta\). Enlarging the first direction's lune to \(\delta_t\) can remove at most its gained mass \((\delta_t-\delta_{t'})/\pi=(\delta_{t'}/\pi)(e^\Delta-1)\) from this difference. When \(\theta\ge C\Delta\), the remainder is at least \(c'\delta_{t'}\theta\), giving the angular term \(c''x\theta\) in (3), since \(t'/t\le e\) and \(t_0/t\le j^{-L}\). When \(\theta<C\Delta\), the time term alone controls \(c''x(\Delta+\theta)\). Thus in the full range \(\Delta\le1\) the ratio in (3) is at most \(e^{-c_1 x(\Delta+\theta)}\). Summing this factor over both grids from a fixed first pair costs a constant, by the logarithmic-time mesh and angular net packing.

For \(1<\Delta\le\log x+1\) the time factor alone bounds (3) by \(e^{-c x}\), and at most \(O(x^d(1+\log x))\) pairs per first pair lie in this range. Finally, for \(\Delta>\log x+1\), the joint-to-**product** ratio is \(\exp[(t-t_0)\mu(W\cap W')]\le\exp(xe^{-\Delta})\le e\), using \(\mu(W')=x/t'\). Together these bounds give \(\mathbb E Y_j^2\le C(\mathbb EY_j+(\mathbb EY_j)^2)\). Paley–Zygmund bounds the block success probability below by a constant times \(\min(1,\mathbb EY_j)\), with divergent sum by (2). The events \(Y_j>0\) are independent since they use disjoint arrival blocks.

It remains to show that they are tests for the actual nested sample, not just for a reset experiment. For every grid pair at time \(t\), arrivals before \(t_0\) have expected number \(t_0 x/t\le x j^{-L}\) in its lune. The complete grid has \(O(j^{a-1}x^d)\) pairs. Hence the probability that **any** of its tested lunes is contaminated by earlier arrivals is at most \(C j^{a-1-L}(\log j)^{d+1}\), summable. Almost surely all sufficiently late block successes are therefore genuine global empty lunes. For each successful pair the error satisfies \(tD(t)/\pi\ge x=g_\gamma((j+1)^a)\ge g_\gamma(\log t)\), the last step by eventual monotonicity of \(g_\gamma\). As fixed-direction boundary equalities have probability zero, using strict or nonstrict error thresholds here does not affect the conclusion. This proves the continuous-time lower bound for \(\gamma\le d+1\).

## 3. Transfer to sample count

At integer times Chernoff and Borel–Cantelli give \(N(t)=t+O(t^{3/4})\) eventually almost surely, and monotonicity interpolates this to all real \(t\). The continuous-time upper bound already gives \(tD(t)=O(\log\log t)\) eventually. Hence \(|N(t)D(t)-tD(t)|=o(1)\), and replacing \(t\) by \(N(t)\) in the iterated logarithms also has \(o(1)\) additive cost. Almost surely the simple arrival clock visits every sufficiently large integer count and the ordered marks are iid. The continuous-time upper and lower bounds therefore give (1) for the original nested sequence.
