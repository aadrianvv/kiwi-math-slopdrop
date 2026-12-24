# Exact positivity phase for the Poisson–Boolean first-passage time constant

Let \(\nu\) be a finite radius measure for a homogeneous Poisson Boolean union in \(\mathbb R^d\), \(d\ge2\). Denote by \(m_{\rm B}(\nu)\) the time constant for travel at unit speed outside the ball union and zero charge inside. Define the tail integral
\[
  \beta=\frac2{d+1},\qquad
  J_d(\nu)=\int_0^\infty \nu([r,\infty))^\beta
                         r^{(d-1)/(d+1)}\,dr .
\]
Then the exact criterion is
\[
 m_{\rm B}(\nu)>0
 \quad\Longleftrightarrow\quad
 J_d(\nu)<\infty\ \text{and}\
 \mathbb P\{S(0,r)\text{ connects to }S(0,2r)\text{ in the occupied union}\}
                              \longrightarrow0 .                      \tag{1}
\]
Thus for each fixed law with finite \(J_d\), positivity for scalar multiples of that law is exactly equivalent to vanishing annular crossing probabilities. For every law with infinite \(J_d\), even one with finite \(d\)-th moment, the time constant is zero at **all** positive intensities. This completely identifies when the finite-moment model has a nonempty positive-time-constant phase, the issue posed in [Gouéré's 2015 survey §2.1.4, printed p. 178](https://doi.org/10.1051/proc/201551010), and determines the exact geometric condition within that phase. It does not identify the strong annular threshold with the ordinary percolation threshold when those are not known to agree.

The positive implication was established in [the finite-tail companion](gouere-theret-boolean-first-passage-weaker-tail-positivity.md), extending [Gouéré–Théret (2017), Theorem 2](https://arxiv.org/pdf/1610.05901#page=5) and crediting the 2026 Baslingker–Spivak–Virág finite-route bound. Positive time constant implies vanishing annular crossing probabilities already by [Gouéré–Théret §2](https://arxiv.org/pdf/1610.05901#page=6), with no greedy hypothesis when the \(d\)-th moment is finite. If that moment is infinite the ball union covers all of space almost surely, as in [Gouéré 2008](https://arxiv.org/pdf/math/0611369#page=1). The new remaining direction \(J_d=\infty\Rightarrow m_{\rm B}=0\) is as follows. In particular it upgrades the [earlier lacunary witness](gouere-marchand-boolean-first-passage-zero-subcritical.md), not just its choice of law. The affine argument is the static analogue of [the exact dynamic Deijfen criterion](deijfen-gouere-marchand-exact-speed-tail-integral.md), with no charge for the selected ball and no anchor restart.

## 1. The affine bound propagates through a fixed-ratio scale change

Write \(F_{\rm old}(l)=\mathbb E T_{\rm old}(0,le_1)\). It is subadditive and isotropic, and the time constant is its infimum divided by \(l\) (use the [shape theorem of Gouéré–Théret](https://arxiv.org/pdf/1610.05901#page=4)). Suppose
\[
                            F_{\rm old}(l)\le Dl+A\quad(l\ge0).
\]
Add an independent radius-\(R\) layer of center intensity \(\epsilon R^{-d}\), and thin it, if needed, to center activity \(a=\min(\epsilon,a_0)\), with \(a_0\) small and fixed. Put \(L=R a^{-\beta}\ge6R\), \(W=\sqrt{RL}/4\). The chance of a selected center \(z=(x,z_\perp)\) in \(L/3\le x\le2L/3,\ |z_\perp|\le W\) is the same positive constant \(p_d\) for every \(R,\epsilon\), since the Poisson mean is \(v_{d-1}4^{-(d-1)}/3\). On success, use the old connections from 0 to \(z-(R/2)e_1\) and from \(z+(R/2)e_1\) to \(Le_1\), joined by the free segment inside the selected ball. The total Euclidean connector length is at most \(L-R+4W^2/L\le L-3R/4\). Conditioning on the new layer leaves the old expectations unchanged and the two old pieces need not be independent. On failure use the old direct passage. Hence \(F_{\rm new}(L)\le DL+2A-s_d D R\) for \(s_d=3p_d/4\). Whenever \(A\le s_d DR/4\), put \(g_d=s_d/2\) and obtain \(F_{\rm new}(L)\le DL-g_dDR\).

For any length \(l\), use \(\lfloor l/L\rfloor\) blocks and the old bound on the remainder. By the triangle inequality and stationarity, this gives the new envelope
\[
               D'=D(1-g_d a^\beta),\qquad A'=A+g_d D R .             \tag{2}
\]
In particular the new intercept is proportional to the saved length \(R\), not the full block \(L\). Begin with \(D=1,A=0\) when the background is empty. Choose \(a_0\) so \(D'\ge D/2\). The invariant \(A\le4D R_{\mathrm{old}}\) implies \(A\le s_d D R/4\) and \(A'\le4D'R\) whenever the next radius satisfies \(R/R_{\mathrm{old}}\ge K_d\) for one fixed sufficiently large \(K_d\).

## 2. Arbitrary radius measures

For each dyadic shell define \(\epsilon_j=2^{dj}\nu([2^j,2^{j+1}))\), \(j\in\mathbb Z\). The dyadic calculation in the companion's Eq. (2) gives \(J_d(\nu)\asymp_d\sum_j\epsilon_j^\beta\). Choose \(k_d\) with \(2^{k_d}\ge K_d\), and first take any finite collection of nonempty shells in one residue class modulo \(k_d\). Replace each selected ball by one of radius equal to its shell's lower endpoint; this is a slower Boolean model, with the indicated independent monodisperse layers. Process these layers in increasing order and apply (2) at each, using their fixed ratio separation. After them the slower model has slope at most
\[
               \prod_{\rm selected}(1-g_d\min(\epsilon_j,a_0)^\beta).
\]
The full model's time constant is even smaller. Take finite portions of the residue with largest sum of \(\min(1,\epsilon_j^\beta)\), or an infinite-sum residue when there is one. In particular
\[
                 m_{\rm B}(\nu)
                 \ \le\ \exp\!\left[-c_d
                                \sum_j\min(1,\epsilon_j^\beta)\right]. \tag{3}
\]
An infinite sum of \(\epsilon_j^\beta\) is also infinite after termwise truncation at one, so \(J_d(\nu)=\infty\) implies \(m_{\rm B}(\nu)=0\). Multiplying the driving measure by any fixed intensity preserves infinite \(J_d\). Combining this with the two directions credited above proves (1).

In particular the exact condition for a *positive threshold in intensity* is \(J_d(\nu)<\infty\): finite \(J_d\) implies finite \(d\)-th radius moment, and small enough multiples are strongly subcritical by [Gouéré–Théret, Appendix A, Theorem 11](https://arxiv.org/pdf/1610.05901#page=18). For radius tails comparable to \(r^{-d}(\log r)^{-p}\), this condition is precisely \(p>(d+1)/2\); at or below it the time constant is zero at every intensity, even though the usual percolation threshold is strictly positive when \(p>1\).