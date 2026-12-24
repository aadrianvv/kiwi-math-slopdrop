# Critical Wachtel counterexamples with pure-power increment tails

Research companion, 18 December 2026. Independently checked within the project. It strengthens only the negative boundary of [The sharp automatic ladder-renewal threshold of Wachtel](wachtel-ascending-ladder-renewal-sharp-threshold.md): no logarithmic factor in the norming is needed. Wachtel's Example 4 already treats strict inequality α(1+ρ)<1; no novelty is claimed there.

**Proposition.** For every 0<α<1 and 0<ρ<1 with α(1+ρ)=1, there is a full-support integer increment law with tails P(X>x)∼c_+x^−α and P(X<−x)∼c_−x^−α, c_±>0, attracted (without centering and under a_n∼c n^{1/α}) to the strictly stable law of positivity parameter ρ, such that its strict ascending ladder renewal measure U satisfies \(\limsup_{x\in\mathbb N}xU(\{x\})/U([0,x])=\infty\). There also exists an absolutely continuous example with these same pure-power tails and \(\limsup_x xU([x,x+\ell))/U([0,x])=\infty\) for every fixed ℓ>0.

**Construction and renewal normalization.** Take a strictly α-stable real variable Z of positivity parameter ρ, and an independent J≥0 with P(J=M_j)=p_j=η_j M_j^−α, where \(\eta_j=2^{-(j+1)}\), M_j are distinct increasing positive integers, and the remaining mass is at 0. Choose \(\eta_j\log M_j\to\infty\). Use X=ceil(Z)+J for the integer example. Since \(x^\alpha P(J>x)\le\sum_{M_j>x}\eta_j\to0\), the stable two-sided power tails are unchanged after adding J and rounding. This gives the asserted attraction and pure-power scale, and the support is all integers. Write \(R_n=P(S_i>0,\ 1\le i\le n)\). The sum of n unrounded Z's is equal in law to \(n^{1/\alpha}Z\); rounding moves it by <n, and the total of the independent J's has an independent law. The bounded stable density thus gives
\[
 0\le P(S_n>0)-\rho
 \le C n^{1-1/\alpha}
       +C n\sum_j p_j\min(1,M_j n^{-1/\alpha}).
\]
As in the base proof, the right side is summable after division by n, since the inner n-sum is O(M_j^α) and Ση_j<∞. The strict Sparre Andersen identity and the monotone Tauberian theorem give \(R_n\sim c_1 n^{\rho-1}\). By (31) of [Vatutin–Wachtel](https://arxiv.org/abs/0711.1302), \(V(x):=U([0,x])\sim c_2 x^{\alpha\rho}\).

**A single rare mark pays at a logarithmic range of times.** Write \(y=M_j\). Let \(m_0\le m\le y^\kappa\), where \(m_0\) is fixed sufficiently large and choose \(\kappa>0\) with \(\kappa(2+1/\alpha)<\alpha\) and \(\kappa(2-\rho)<\alpha\). For each index \(i\) in the middle third of \(\{1,\dots,m\}\), force \(J_i=y,\ \lceil Z_i\rceil=0\); this costs \(c_0p_j\), \(c_0>0\). In the preceding independent block, require positive partial sums and endpoint \(z\in[a_m,2a_m]\), as well as no occurrence of the mark \(J=y\). The probability is at least \(cR_m-mp_j\): the time-one positive meander limit, uniformly at block scales \(i/m\in[1/3,2/3]\), gives the first lower bound, and the second term bounds the removed event by a union bound. This is ≥\(c'R_m\) uniformly for large j by \(\kappa(2-\rho)<\alpha\).

For each such z, in the suffix block of length \(l=m-i\), require endpoint \(-z\), all partial displacements of magnitude at most \(y/2\), and no occurrence of \(J=y\). Its probability is at least \(c/a_m-Cm^2/y^\alpha-mp_j\). The free span-one LLT gives \(c/a_m\) uniformly since \(l\asymp m,\ z/a_m\in[1,2]\), and the stable density is positive. The maximal-displacement loss follows by a union bound over l times and \(P(|S_k|\ge y/2)\le C k/y^\alpha\), the free bound in the base proof (or directly by truncating absolute increments since α<1). The extra mark loss is again a union bound. Here \(\kappa(2+1/\alpha)<\alpha\) makes both errors o(1/a_m), uniformly in the whole m-window. After the marked jump the walk starts its suffix above y and remains positive there, and its final location is exactly y.

These events have disjoint marked indices i because in each there is exactly one occurrence of \(J=y\); all other marks remain allowed. Independence of the three disjoint blocks therefore yields
\[
 P(S_k>0,\ 1\le k\le m,\ S_m=y)\ \ge\ c\,m p_j R_m/a_m.
\]
At the critical equality \(mR_m/a_m\asymp m^{\rho-1/\alpha}=m^{-1}\). Summing over m up to \(y^\kappa\) and using strict record reversal proves \(U(\{y\})\ge c p_j\log y\). Since \(\alpha\rho-1=-\alpha\), this divided by \(V(y)/y\) is bounded below by a constant times \(\eta_j\log M_j\to\infty\). Rare atoms affect the local renewal through many different bridge lengths, not via a single one-step mass.

For the continuous example take \(X=Z+J\). Normalization is unchanged (no rounding error) and the law has a density. At the marked index require \(Z_i\in[0,\ell/2)\) instead of the rounded-zero event and in the suffix require its endpoint in \([-z,-z+\ell/2)\); Stone's LLT supplies the same uniform c_ℓ/a_m bound. The terminal position is in \([y,y+\ell)\) and there is no other change. The construction does not depend on ℓ.
