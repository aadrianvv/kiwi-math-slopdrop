# The coarse-grid entropy martingale converges to Wright–Fisher

Research draft, 18 December 2026. Independently checked internally; not externally peer reviewed. Companion to the [exact grid-limit proof](aldous-max-entropy-martingale-exact-discrete-limit.md) and [joint fine-grid theorem](aldous-max-entropy-martingale-joint-fine-grid.md) for [Aldous's 2019 open problem and discrete Shannon-entropy model](https://www.stat.berkeley.edu/~aldous/Research/OP/ent-MG.pdf).

**Theorem.** In the exact same discrete model, take \(N,T\to\infty\) with \(T/N^2\to\infty\). The linearly interpolated lattice-optimal martingales divided by \(N\), on the time interval \([0,1]\), converge in law on \(C([0,1])\) to
\[
                dX_t=\sqrt{\frac{1-X_t^2}{1-t}}\,dB_t,\qquad X_0=0 .
 \tag{1}
\]
This process is absorbed at an endpoint strictly before time 1 almost surely. Thus the coarse-grid and fine-grid limits of Aldous's optimizing discrete model are genuinely different. No result at \(N/\sqrt T\to\rho\in(0,\infty)\) is asserted. Moreover the maximum (unsubtracted) Shannon path entropy \(E_{N,T}\) from 0 satisfies
\[
              N^{-2}E_{N,T}-\log(T/N^2)\ \longrightarrow\
                         3-3\log2 .
 \tag{2}
\]

After the affine change to \([0,1]\), (1) is exactly the scaled neutral Wright–Fisher diffusion found by [Backhoff–Zhang, arXiv:2602.14776, (3.1)–(3.6), Proposition 3.1](https://arxiv.org/html/2602.14776#S3) for a **different continuous** objective, reciprocal specific relative entropy (equivalently an integrated variance-times-log-variance cost in their setting). It is not new as a diffusion or as their optimizer. The result here establishes its selection by Aldous's literal optimizing lattice paths in this regime, in contrast to the Backhoff–Veraguas–Beiglböck fixed-horizon diffusion of the fine-grid limit. Focused searches found no earlier result on this coarse-grid limit.

## 1. Exact lattice comparison values

Let \(x=j/N\) be the state after spatial rescaling, and \(v(x)=1-x^2\). Let \(e_m(x)\) denote the remaining maximum raw Shannon entropy when there are \(m\) unrestricted transitions and then a final Bernoulli jump to the endpoints. Thus \(e_0(x)\) is the binary entropy, and \(e_m(\pm1)=0\). Entropy chain rule gives the same Bellman recursion as in the main proof, now without subtracting a mesh constant. If \(\mathcal T_N^{\rm raw}\) is the transition entropy operator, its optimizer for an input value \(h\) is the grid density proportional to \(e^{h(y)+\lambda(y-x)}\), of mean \(x\), with deterministic endpoint laws. The relative-entropy identity (4) of the main proof holds with raw entropy and this raw operator.

Choose the unique grid function \(f_N\), zero at the endpoints, with interior discrete second differences
\[
 \frac{N^2}{2}\big[f_N(x+1/N)+f_N(x-1/N)-2f_N(x)\big]
                  =\log\frac{v(x)}2 .
 \tag{3}
\]
It is concave, nonnegative, and uniformly Lipschitz after linear interpolation. Indeed its slopes are nonincreasing, average zero and have total drop bounded by \(2N^{-1}\sum_{|j|<N}|\log((1-j^2/N^2)/2)|=O(1)\), by the integrability of the endpoint logarithms and the monotone sum comparison. Consequently \(0\le f_N(x)\le C(1-|x|)\le C v(x)\). For \(m\ge N^2\) set
\[
             h_m(x)=N^2\{v(x)\log(m/N^2)+f_N(x)\},\qquad p_m=N^2/m.
 \tag{4}
\]

Here are uniform single-step estimates for \(p=p_m\le p_0\) with a sufficiently small absolute \(p_0>0\). For the entropy optimizer \(\widetilde q_{m,x}\) with input value \(h_m\), let \(J=N(Y-x)\) be its integer jump. Uniformly also as \(x\) approaches either endpoint,
\[
\begin{split}
       |\mathcal T_N^{\rm raw}h_m(x)-h_{m+1}(x)|&\le C p^2,\\
       P_{\rm ref}(J\ne0)&\ge c p\, v(x),\\
       E_{\rm ref}J^2 &=p\,v(x)+O(p^2),\\
       E_{\rm ref}[J^4e^{cJ^2}\mathbf1_{\{J\ne0\}}]&\le C p .
 \tag{5}
\end{split}
\]
At the endpoints these are immediate. At an interior point set \(c_x=v(x)/2\). First tilt by the centered difference of \(h_m\) (per integer step) to make the weights of \(J=1\) and \(J=-1\) equal. Relative to the weight one at zero, these two weights are \(p c_x\) exactly by (3). For any allowed nonzero integer \(j\), concavity of \(f_N\) and the quadratic component in (4) give the upper bound
\[
                             w_j\le p^{j^2}c_x^{|j|}.
 \tag{6}
\]
For example the centered difference of the quadratic removes its linear term exactly; after subtracting the centered slope of \(f_N\), a jump of size \(j\) has \(f_N\)-contribution at most \(|j|\) times half the local second difference by discrete concavity.

To force mean zero, multiply \(w_j\) by \(e^{\tau j}\), where \(\sum_j j w_j e^{\tau j}=0\). The numerator at \(\tau=0\) is \(O(p^4c_x^2)\) by (6) and cancellation of the two neighbors. Its derivative is at least \(2p c_x\) everywhere from those two neighbors alone. Thus \(|\tau|\le C p^3c_x\). In particular the normalizer is \(1+2pc_x+O(p^4c_x^2)\), giving the last three lines of (5) using (6). For the Bellman value, the symmetric trial law optimizing just \(-1,0,1\) gives the lower bound \(h_m(x)+\log(1+p v(x))\). The balanced tilt including all grid points gives the upper bound \(h_m(x)+\log(1+p v(x)+Cp^4)\). Since
\[
                  h_{m+1}(x)-h_m(x)=N^2 v(x)\log(1+1/m),
\]
these give the first line of (5).

## 2. Terminal discrepancy washes out

Fix a sufficiently large \(M\), and cut the backwards recursion at \(m_0=\lceil M N^2\rceil\); all used comparison steps have \(m\ge m_0\). The sum of the absolute Bellman errors in (5) over these steps is at most \(C N^2/M\). At the cut, a crude uniform bound of \(C_M N^2\) holds for both \(e_{m_0}\) and \(h_{m_0}\). More precisely for \(0<v(x)\le e^{-1}\),
\[
    \frac{e_{m_0}(x)}{N^2}\le v(x)\log(1/v(x))+C_Mv(x)+\frac{\log2}{N^2},
    \qquad \frac{|h_{m_0}(x)|}{N^2}\le C_M v(x) .
 \tag{7}
\]
The second bound follows from (4). For the first, each integer jump with law \(q\) has entropy at most \(\lambda E_q J^2+\log\sum_{j\in\mathbb Z}e^{-\lambda j^2}\). All jumps up to fixation have total expected squared integer size exactly \(N^2v(x)\) by the martingale second-moment identity. Choose \(\lambda=\log(1/v(x))\) and use \(\log\sum_j e^{-\lambda j^2}\le C v(x)\); the final Bernoulli entropy can be bounded separately by \(\log2\). Using \(\lambda=1\) for other \(x\) gives the crude bound. At the endpoints both values vanish.

Follow either the true optimizer or the reference chain of §1 from the initial state until the cut. At a step with \(m\) unrestricted steps remaining after the transition, let \(D_i\) be the conditional relative entropy of the step law against \(\widetilde q_{m,x}\) (zero on the reference). For the true optimizer the identity (4) of the main proof, summed through the cut, is
\[
 \mathbb E\sum_i D_i
  =h_{T-1}(0)-e_{T-1}(0)
     +\mathbb E[e_{m_0}(X_{\rm cut})-h_{m_0}(X_{\rm cut})]
     +\mathbb E\sum_i[\mathcal T_N^{\rm raw}h_m(X_i)-h_{m+1}(X_i)].
 \tag{8}
\]
Using the reference until the cut and then any admissible continuation gives \(e_{T-1}(0)\ge h_{T-1}(0)-C_MN^2\), by the same telescope with no relative entropy cost for the reference steps and nonnegative raw entropy afterwards. Thus the crude cut estimate in (8) gives \(\mathbb E\sum_i D_i=O_M(N^2)\) on the true path (and trivially on the reference).

Apply the entropy inequality with a fixed *negative* tilt of \(\mathbf1_{\{J\ne0\}}\). For any step law \(q\) it gives
\[
 q(J\ne0)\ge c\,P_{\rm ref}(J\ne0)-C D(q\Vert\widetilde q_{m,x})
           \ge c' N^2 v(x)/m-C D(q\Vert\widetilde q_{m,x}) .
\]
For example tilt by \(-\mathbf1_{\{J\ne0\}}\) and use \(-\log(1-z)\ge z\). On either path the sum of expected move indicators is no greater than the sum of expected \(J^2\), at most \(N^2\). Therefore \(\sum_{m=m_0}^{T-2}\mathbb E[v(X_{\text{pre},m})]/m\le C_M\). Expected \(v\) is nonincreasing along each martingale. Since \(T/(M N^2)\to\infty\) for fixed \(M\), the harmonic sum diverges, so
\[
                         \mathbb E\,v(X_{\rm cut})\longrightarrow0
 \tag{9}
\]
on both the true and reference paths.

By (7) and (9), both terminal values at the cut are \(o(N^2)\) in expectation on either path, for fixed \(M\). Following the reference with a nonnegative-entropy continuation now gives \(e_{T-1}(0)\ge h_{T-1}(0)-CN^2/M-o(N^2)\). Substituting in (8) gives \(\mathbb E\sum D_i/N^2\le C/M+o(1)\). Since the reference kernels do not depend on the chosen cut \(M\), on every fixed time interval \([0,1-\delta]\) we conclude
\[
                         \mathbb E\sum_{i/T\le1-\delta}D_i=o(N^2)
 \tag{10}
\]
by first taking the limit and then \(M\to\infty\). Conversely the nonnegativity of relative entropy in (8) yields the upper bound \(e_{T-1}(0)\le h_{T-1}(0)+CN^2/M+o(N^2)\). These also identify the limiting value. In (3), discrete slope summation converges to the integral of \(2\log((1-x^2)/2)\); this follows by ordinary Riemann sums off the endpoints and a monotone logarithmic-tail bound at the endpoints. Together with the zero endpoints this gives uniform convergence of \(f_N\) to the solution \(f\) of \(f''=2\log((1-x^2)/2)\), \(f(-1)=f(1)=0\). By symmetry \(f(0)=-2\int_0^1(1-x)\log((1-x^2)/2)\,dx=3-3\log2\). This proves (2).

## 3. Diffusion limit and absorption

The last line of (5) implies that the centered reference log-mgf of \(J^2\) is bounded above by \(C p_m\lambda^2\) for all small \(|\lambda|\), by Taylor expansion. The entropy inequality gives the conditional variance estimate
\[
 |E_qJ^2-E_{\rm ref}J^2|\le C(\sqrt{p_m D_i}+D_i).
\]
Likewise for any fixed \(\epsilon>0\),
\[
 E_q[J^2\mathbf1_{\{|J|>\epsilon N\}}]\le
             C\big(D_i+p_m e^{-c\epsilon^2N^2}\big)
\]
for large \(N\), by a positive exponential tilt on the tail and the reference bound. Before \(1-\delta\), \(\sum_m p_m=O_\delta(N^2)\), and \(\sum_m p_m^2/N^2=O_\delta(N^2/T)\to0\). Divide by \(N^2\), sum the estimates, and use (10) and Cauchy–Schwarz. It follows that the conditional Lindeberg sum tends to zero and that the predictable squared-increment sum, uniformly before \(1-\delta\), is \(o(1)\) in \(L^1\) from
\[
                             \sum_i {v(X_{i/T})\over T-2-i}.
\]
The bounded-martingale tightness and generator test of the base proof apply verbatim and identify (1) on compact times before 1. Uniqueness here can also be seen without a Lipschitz assumption on the diffusion coefficient: under the time change \(s=-\log(1-t)\), the generator \(\frac12(1-x^2)\partial_{xx}\) maps each monomial into a fixed linear combination of it and the monomial of degree two less. Conditional moments from any start thus solve unique finite triangular linear systems; on the compact state interval they determine all transition laws.

In that time scale the endpoint hitting time has finite mean. For instance \(F(x)=-(1+x)\log((1+x)/2)-(1-x)\log((1-x)/2)\) is nonnegative and satisfies \(\tfrac12(1-x^2)F''=-1\) in the interior. Stop first in strictly smaller intervals, use Dynkin's formula, and pass by monotone convergence to get the mean bound. Hence absorption occurs at a finite \(s\) almost surely, strictly before the original time 1. Bounded martingale paths stay at an endpoint once they reach it. Finally the terminal Doob bound of the base proof, using the terminal lattice square 1 and \(E[1-X_t^2]\to0\) in the limit, upgrades compact-time convergence to the entire closed interval and allows linear interpolation. This proves (1).