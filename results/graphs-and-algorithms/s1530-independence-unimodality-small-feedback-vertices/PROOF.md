# Independence-sequence unimodality after a small-power feedback-vertex perturbation

Research draft, 17 December 2026. Targeted internal proof and literature audit completed 22 December 2026; see S1530 report. No external refereeing.

**Theorem.** There is an absolute \(n_0\) such that every finite simple \(n\)-vertex graph \(G\), \(n\ge n_0\), with a feedback-vertex set of size at most \(n^{1/3000}\), has a unimodal independence sequence. The bound is uniform in the graph, and in particular imposes no restriction on degrees or on edges incident with the feedback set. More precisely, for every fixed \(\varepsilon>0\) and \(0<\beta<17/25\), there is a uniform threshold above which the sequence is strictly log-concave at all integer indices
\[
                 \varepsilon n\le k\le\beta\alpha(G).
\]
This includes all sufficiently large unicyclic graphs and all sufficiently large graphs with any fixed feedback-vertex bound. It does not assert unimodality of every finite unicyclic graph.

## 1. Exact forest inputs and notation

Put \(Z_H(z)=\sum_j a_j(H)z^j\), where \(a_j(H)\) counts the independent \(j\)-sets and is zero outside \(0,\ldots,\alpha(H)\). At activity \(\lambda>0\), an independent set \(I\) of \(H\) has probability \(\lambda^{|I|}/Z_H(\lambda)\). Write \(X_H=|I|\), \(\mu_H=\mathbb EX_H\) and \(\sigma_H^2=\operatorname{Var}X_H\). Then \(\lambda \,d\mu_H/d\lambda=\sigma_H^2\), and a vertex has occupation probability at most \(\lambda/(1+\lambda)\), by deleting it from each independent set containing it. Both facts hold on any finite graph.

The sole analytic source is [Fang, Lu, Nevo, Yao and Zheng, arXiv:2609.20961v1, 17 September 2026](https://arxiv.org/pdf/2609.20961v1), denoted FLNYZ. Fix any \(K=[\lambda_0,12]\) with \(0<\lambda_0<1/3\); their §3, last paragraph and §9 explicitly allow this lower endpoint. Proposition 5.1 gives variance bounds \(c m\le \sigma_H^2\le C m\) and a uniform central limit theorem for the centered, standardized size in every \(m\)-vertex nonempty forest \(H\), over \(K\). Lemma 6.1 bounds \(|\mathbb E e^{itX_H}|\) by \(\exp(-c m\sin^2(t/2))\) for all real \(t\). Proposition 7.1 gives \(\mu_H(12)>(17/25)\alpha(H)\). For later use, Lemma 8.1 bounds the mean \(\sum_{v\in I}\deg_H(v)\) over uniform \(k\)-sets by \(2k\); Proposition 8.2 gives coefficient monotonicity up to index \(\lceil m/4\rceil\).

We also use their undamped root bounds, equations (4.6) and (4.7). Root the component of a vertex \(v\) at \(v\), let \(q\) denote its occupation probability, and put \(r=q/(1-q)\) and \(y=\log(\lambda/r)\). Let \(\Delta_v\) be the occupied-root conditional mean minus the absent-root conditional mean, and \(\Gamma_v\) the corresponding difference of conditional variances. Other components have identical independent laws in both conditions and cancel from each difference. For \(p\) as in their Lemma 4.2, \(\nu=1-1/p\) and \(u=p/(2-p)\), the estimates on a forest of size at most \(n\) read
\[
 |\Delta_v|\le C n^\nu(1+y)^{1/p},
 \qquad
 |\Gamma_v|\le C n^{2\nu}(1+y)^{1/u}.
 \tag{1}
\]
Here and below positive constants may depend on the fixed compact activity interval, but not on the graph. The proof of Lemma 4.2 permits the explicit choice \(p=999/500\): take \(b=199/200\) in that proof. The test \(12e^{-1-3b/2}<b\) follows, for example, from \(\sum_{j=0}^8 (997/400)^j/j!>2400/199\). Also \(2\sqrt{12}/e<e\) since \(2\sqrt{12}<7<e^2\). Their interpolation gives
\[
 \log\rho
 \le (4-2p)+(2p-3)\log b
 \le 1/250-(249/250)(1/200)<0.
\]
Thus \(\nu=499/999\), and \(1/3000<1/2-\nu=1/1998\). The thresholds in the theorem need not be effective; only this power is made explicit.

## 2. Conditioning on the feedback set

Choose \(S\subseteq V(G)\) of size \(s\le n^{1/3000}\) with \(F=G-S\) a forest. For an independent \(J\subseteq S\), set \(A_J=N_G(J)\cap V(F)\) and \(F_J=F-A_J\). Conditional on \(I\cap S=J\), the size \(X_G\) is distributed as \(|J|+X_{F_J}\). The branch probability is
\[
 w_J=\frac{\lambda^{|J|}Z_{F_J}(\lambda)}{Z_G(\lambda)}
       \le 12^s Q_J,
 \qquad Q_J=\frac{Z_{F_J}(\lambda)}{Z_F(\lambda)}
            =\mathbb P_{F,\lambda}(I\cap A_J=\varnothing).
 \tag{2}
\]
The bound uses \(Z_G\ge Z_F\). Call a branch good if \(w_J\ge 2^{-s}n^{-10}\). There are at most \(2^s\) branches, so their bad total mass is at most \(n^{-10}\), not \(2^s n^{-10}\).

In a good branch, force the vertices of \(A_J\) absent successively in any order. The current graph at each step is the induced forest obtained by the previous deletions. With \(q_i\) the current occupation probability of the next vertex, the chain rule and (2) give
\[
 \prod_i(1-q_i)=Q_J,\qquad
 \sum_i q_i\le -\log Q_J\le s\log24+10\log n.
\]
Consequently
\[
 \sum_i q_i(1+\log(1/q_i))^2
     =O((s+\log n)(1+\log n)^2).                         \tag{3}
\]
Indeed, above \(q_i=n^{-2}\) use the bound on \(\sum_iq_i\). Below it, use that \(q(1+\log(1/q))^2\) is increasing for \(q\le e^{-1}\), so all at most \(n\) smaller terms contribute \(O((1+\log n)^2/n)\).

Forcing the next vertex absent changes the total mean by \(-q_i\Delta_i\) and its variance by
\[
           -q_i\Gamma_i-q_i(1-q_i)\Delta_i^2.
\]
These are the elementary conditional mean and variance identities, using the estimates for the component just described in §1. The root parameter satisfies \(0\le y_i=\log(\lambda/r_i)\le\log12+\log(1/q_i)\). All powers of \(1+y_i\) appearing in these bounds, including that for \(\Delta_i^2\), are at most 2. Write \(D_n=(s+\log n)(1+\log n)^2\). Summing with (1)–(3), uniformly over good branches and activities in \(K\), yields
\[
 |\mu_{F_J}-\mu_F|=O(n^\nu D_n)=o(\sqrt n),\qquad
 |\sigma_{F_J}^2-\sigma_F^2|=O(n^{2\nu}D_n)=o(n).\tag{4}
\]
The exponent inequalities follow from \(1/3000<1/2-\nu\). The offset \(|J|\le s=o(\sqrt n)\) does not affect the first \(o(\sqrt n)\) conclusion. In particular every good branch has \(|V(F_J)|\ge c' n\) for large \(n\): \(\sigma_F^2\ge c(n-s)\), (4) gives \(\sigma_{F_J}^2\ge c'n\), and the forest upper variance bound is \(C|V(F_J)|\) (also true in the empty case). This is the key point even when \(S\) has highly connected vertices.

Taking conditional means and variances, the bad mass contributes at most \(O(n^{-9})\) to the mean error and \(O(n^{-8})\) to the second-moment calculation. The variance of the conditional means is \(o(n)\), because all good conditional means differ from the fixed \(\mu_F\) by \(o(\sqrt n)\) and the squared differences of the others are at most \(n^2\). Thus
\[
       \mu_G=\mu_F+o(\sqrt n),\qquad
       \sigma_G^2=\sigma_F^2+o(n)\asymp n.               \tag{5}
\]
The uniform forest CLT in good branches now gives
\[
 \chi_G(t):=\mathbb E_\lambda
            \exp\big(it(X_G-\mu_G)/\sigma_G\big)
            \ \longrightarrow\ e^{-t^2/2}              \tag{6}
\]
uniformly on fixed compact \(t\)-intervals and uniformly over the whole graph and activity range. In detail, each good standardized forest size is uniformly asymptotically normal and the affine change to its conditionally shifted size centered at \(\mu_G\) and scaled by \(\sigma_G\) has scale \(1+o(1)\) and shift \(o(1)\), by (4)–(5). The standardized variables have second moment 1; their characteristic functions are uniformly Lipschitz, turning weak convergence into uniform convergence on compact intervals. Averaging arbitrary branch weights preserves uniform convergence, and the exceptional mass is negligible.

## 3. Central differences at the correct scale

A weak CLT alone would not suffice. The good branch sizes and the forest Fourier envelope give
\[
 |\mathbb E_\lambda e^{iuX_G}|\le e^{-c n u^2}+n^{-10}
 \quad (|u|\le\pi),\qquad
 |\chi_G(t)|\le e^{-c' t^2}+n^{-10}
 \quad (|t|\le\pi\sigma_G),                              \tag{7}
\]
where the first assertion uses \(\sin(|u|/2)\ge |u|/\pi\), the second \(\sigma_G^2\le Cn\), and the branch offsets do not affect moduli.

Write \(\pi_j=\mathbb P_\lambda(X_G=j)\). At any activity with integer mean \(k=\mu_G\), lattice Fourier inversion gives the exact formula
\[
 \sigma_G^3(2\pi_k-\pi_{k-1}-\pi_{k+1})
 =\frac1{2\pi}\int_{-\pi\sigma_G}^{\pi\sigma_G}
     2\sigma_G^2(1-\cos(t/\sigma_G))\chi_G(t)\,dt .      \tag{8}
\]
The multiplier is bounded by \(t^2\) and converges uniformly on compact intervals to \(t^2\). Its integral against the additive \(n^{-10}\) bound in (7) is \(O(n^{3/2-10})\); the other tail is uniformly dominated by the integrable \(t^2e^{-c't^2}\). Equation (6) on a fixed compact interval followed by this tail bound shows that (8) tends uniformly to \(1/\sqrt{2\pi}>0\). Thus \(2\pi_k>\pi_{k-1}+\pi_{k+1}\), and AM–GM yields \(\pi_k^2>\pi_{k-1}\pi_{k+1}\). Their fugacity factors cancel, giving strict log-concavity of \(a_k(G)\).

By the derivative identity in §1 and the positive probabilities of sizes 0 and 1, \(\mu_G(\lambda)\) is continuous and strictly increasing. Every integer between the two endpoint means is therefore attained, with neighbors in the support because \(0<\mu_G(\lambda)<\alpha(G)\). We have \(\mu_G(\lambda_0)\le\lambda_0 n/(1+\lambda_0)\). At the other endpoint, (5), the forest mean bound, and \(\alpha(G)-s\le\alpha(F)\le\alpha(G)\), give
\[
 \mu_G(12)\ \ge\ (17/25)(\alpha(G)-s)-o(\sqrt n).
\]
Since \(\alpha(G)\ge(n-s)/2\), this exceeds \(\beta\alpha(G)\) for any fixed \(\beta<17/25\) when \(n\) is large. Choosing \(0<\lambda_0<\min(1/3,\varepsilon)\) proves the stated interval of strict log-concavity.

## 4. Both monotone ends, allowing the growing number of feedback vertices

Suppress the graph argument of \(a_k=a_k(G)\). One-vertex extension counting says
\[
 (k+1)a_{k+1}
 =\sum_{I\in\mathcal I(G),\,|I|=k}\big(n-k-|N_G(I)|\big).
 \tag{9}
\]
First, \(m=|E(G)|\le(s+1)n\) because every edge not in the forest meets \(S\). The sum of \(|N_G(I)|\) in (9) is at most \(\sum_v \deg_G(v)a_{k-1}(G-N_G[v])\le2m a_{k-1}\). Set \(L=4(s+1)\). We have \(a_1/a_0=n\ge L\) for large \(n\). If \(a_k/a_{k-1}\ge L\), then (9) gives
\[
        a_{k+1}/a_k\ \ge\ (n/2-k)/(k+1)\ \ge L
        \quad\text{whenever }(L+1)k+L\le n/2 .
\]
This applies at every \(1\le k\le2s\) for large \(n\), since \(s^2=o(n)\). The ratios are defined since the required indices are below \(\alpha(G)\).

For \(2s+1\le k\le\lfloor n/32\rfloor\), expand \(a_k=\sum_J a_{k-|J|}(F_J)\). If \(|V(F_J)|>n/4\), that branch is nondecreasing from \(k\) to \(k+1\) by the increasing-range forest result in §1; negative indices also satisfy this inequality by the zero convention. The empty branch \(J=\varnothing\) does strictly better. By the forest incident-edge bound in §1 and (9) for \(F\),
\[
 \frac{a_{k+1}(F)}{a_k(F)}\ge\frac{n-s-3k}{k+1}\ge2
\]
for all large \(n\) and \(k\le n/32\). A small branch \(|V(F_J)|\le n/4\) can lose at most its old coefficient. Put \(M=\lfloor n/4\rfloor\). As \(k\le n/32\), \(\binom{M}{k-|J|}\le\binom{M}{k}\) (with the zero convention). Since a maximum independent set in \(F\) supplies all of its subsets and \(\alpha(F)\ge3n/8\),
\[
 a_{k-|J|}(F_J)
 \le\binom{M}{k}
 \le (M/\alpha(F))^k\binom{\alpha(F)}k
 \le (2/3)^k a_k(F).
\]
The combined loss on at most \(2^s\) small branches is at most \(2^s(2/3)^k a_k(F)<a_k(F)\) for \(k\ge2s+1\). So the empty branch pays for the losses. Together the two arguments prove \(a_{k+1}\ge a_k\) for every \(0\le k\le\lfloor n/32\rfloor\).

For the final end, the extension graph \(G-N_G[I]\) has a forest after deletion of at most \(s\) vertices. It therefore contains an independent set of size at least \((n-k-|N_G(I)|-s)/2\), which may be adjoined to \(I\). If \(\alpha=\alpha(G)\), then each number of one-vertex extensions in (9) is at most \(2(\alpha-k)+s\). It follows that \(a_{k+1}\le a_k\) for all \(k\ge\lceil(2\alpha+s-1)/3\rceil\).

To join the pieces, in §3 take \(\lambda_0=1/64\) and \(\beta=67/100>2/3\). The central interval of strict decrease of consecutive ratios \(a_{k+1}/a_k\) versus \(a_k/a_{k-1}\) includes every integer from \(\lceil n/64\rceil\) to \(\lfloor67\alpha/100\rfloor\). The first lies inside the initial increasing range. The last lies at or past \(\lceil(2\alpha+s-1)/3\rceil\) for all large \(n\), because \(s=o(n)\) and \(\alpha\ge(n-s)/2\). Thus any drop followed by a rise would have to occur in the interval with decreasing ratios, which is impossible. This proves unimodality.

## 5. Status and priority boundary

[Alavi, Malde, Schwenk and Erdős, *The vertex independence sequence of a graph is not constrained* (1987), Problem 3](https://www.renyi.hu/~p_erdos/1987-33.pdf#page=7) asks about trees or forests, not graphs with feedback vertices. FLNYZ already answers its eventual forest version and supplies the analytic ingredients above. [Li, Vallier and Zhang, arXiv:2610.07943v1, 6 October 2026](https://arxiv.org/abs/2610.07943v1) reports Zhang and Li's first all-finite-forest result, supplies a second proof, and includes a Lean formalization. That October proof is not used as an input here. Our scope is quantitative robustness under nonforest perturbations; it is not a fresh solution of Erdős Problem 993.

[Levit and Kadrawi, arXiv:2603.17114v1, 17 March 2026](https://arxiv.org/html/2603.17114v1) prove unimodality but failure of full log-concavity for specific unicyclic families. This neither includes every sufficiently large unicyclic graph nor contradicts the central-only log-concavity above; their §6 conjecture concerns a parity frontier in their construction, and is not the question solved here. [Bhattacharyya and Kahn, arXiv:1301.1752v1](https://arxiv.org/abs/1301.1752v1) already disprove unrestricted bipartite unimodality. A targeted search for unicyclic, fixed cyclomatic number, and bounded feedback-vertex unimodality did not locate the small-power-feedback theorem. This is a negative search, not a priority guarantee.
