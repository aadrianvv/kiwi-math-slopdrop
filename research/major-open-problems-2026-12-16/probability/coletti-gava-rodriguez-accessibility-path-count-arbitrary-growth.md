# Accessibility path counts for arbitrary spherical growth

*Same-package strengthening of the path-count result for Coletti–Gava–Rodríguez, final §5. No monotonicity or polynomial bound on the integer offspring numbers is needed.*

Let the rooted, locally finite spherically symmetric tree have \(f_i\ge1\) children at every vertex of depth \(i-1\), and \(D_n=\prod_{i\le n}f_i\) vertices at depth \(n\). Give all vertices independent uniform \([0,1)\) fitnesses \(U_v\), and let \(N_n\) count strictly increasing root paths to depth \(n\). Let \(C_v=\{U_v-U_{\operatorname{par}(v)}\}\) be the uniform passage costs given by [Martinsson's fractional-part coupling, Theorem 1.4 and §2](https://arxiv.org/pdf/1501.02206#page=5), specialized to the unique paths in a tree. The \(C_v\) are independent uniforms and independent of \(U_\rho\). Let \(M_n\) be the minimum cost to depth \(n\), and \(M_\infty=\lim_n M_n\). Then for **every** such growth sequence, almost surely,
\[
                  \left(\frac{N_n}{D_n/n!}\right)^{1/n}
                         \longrightarrow (1-U_\rho-M_\infty)_+ .     \tag{1}
\]
Here infinite \(M_\infty\) gives a zero right side. This answers the exponential-rate path-count question for all spherical growth, stronger than the polynomial-growth proof in the [companion note](coletti-gava-rodriguez-accessibility-path-count-and-continuity.md). The explicitly posed source is [Coletti–Gava–Rodríguez, final §5, PDF pp. 7–8](https://arxiv.org/pdf/1410.3320v3#page=7). The uniform-cost explosion criterion used below is [Pemantle–Peres 1994, Theorem 4 and its lower-tail power-law extension](https://arxiv.org/pdf/math/0404044#page=5), not a new claim.

For a deterministic budget \(a\in[0,1]\), write \(N_n(a)\) for the number of paths with total cost at most \(a\). We prove the corresponding limit \((a-M_\infty)_+\) simultaneously for all \(a\). Since equality of a finite path's cost with \(1-U_\rho\) has probability zero, this proves (1).

## 1. Selecting geometric block horizons via the growth envelope

The upper bound is direct for any \(f_i\). If \(\mathcal F_k\) is the cost information through depth \(k\), then for \(n>k\),
\[
 \mathbb E[N_n(a)\mid\mathcal F_k]\le
                \frac{D_n}{(n-k)!}(a-M_k)_+^{\,n-k}.
\]
Indeed the available budget at each depth-\(k\) vertex is at most \((a-M_k)_+\); the probability that \(n-k\) independent uniforms fit within this budget is its \((n-k)\)-th power divided by \((n-k)!\). For fixed \(k\) and fixed rational \(b>0\), conditional Markov and Borel–Cantelli on \(\{(a-M_k)_+<b\}\) give limit superior at most \(b\) for the normalized \(n\)-th root. Take all rational \(b\) and then \(k\to\infty\). If \(M_\infty=\infty\) there is trivially no lower bound to prove. Henceforth the tree is explosive, so the cited criterion gives \(\sum_i 1/q_i<\infty\), where \(q_i=\exp(\widetilde H(i)-\widetilde H(i-1))\), \(H(i)=\log D_i\), and \(\widetilde H\) is the lower convex envelope. These virtual degrees are real, nondecreasing and unbounded. A strict increase in \(q_i\) occurs only at a contact of the envelope with the integer point set: since \(H(i)/i\to\infty\), the envelope is the polygon obtained successively taking the last minimizer of the forward chord slope.

Fix \(0<\epsilon<1/8\) and take \(s_m=\lfloor(1+\epsilon)^m\rfloor\) for large \(m\). Condensation gives
\[
                       \sum_m \frac{s_m}{q_{s_m}}<\infty,             \tag{2}
\]
by bounding the sum of \(1/q_i\) on \((s_{m-1},s_m]\) below by \((s_m-s_{m-1})/q_{s_m}\). For integer \(j\ge1\) let \(L_j=\lceil 2\log(j+1)/\log(1+\epsilon)\rceil\). Let \(h_m\) be the largest \(1\le j\le m\) such that \(m-L_j\) is in the range of horizons and \(q_{s_{m-L_j}}\ge j s_m\); set \(h_m=0\) if there is none. For fixed \(j\), if \(h_m<j\), either \(j\) was not eligible (at most \(O(j+L_j)\) indices), or the translated index \(m-L_j\) satisfies
\[
                       \frac{s_{m-L_j}}{q_{s_{m-L_j}}}
                            > \frac{c_\epsilon}{j(j+1)^2}.
\]
This follows from \(s_{m-L_j}/s_m\asymp_\epsilon (j+1)^{-2}\) with constants uniform over eligible indices. By (2) there are \(O_\epsilon((j+1)^3)\) such indices. It follows that \(h_m\to\infty\) and
\[
                            \sum_m e^{-c h_m}<\infty\quad(c>0),       \tag{3}
\]
by grouping by integer values of \(h_m\). This estimate does not require any pointwise rate of divergence of the virtual degrees relative to depth.

Let \(k=k_m\) be one less than the first index with \(q_i\ge s_m h_m\), ignoring the finitely many initial horizons where \(h_m=0\). Then \(k\) is a contact, and
\[
 k\le O_\epsilon(s_m/(h_m+1)^2),\qquad
 \log D_k\le k\log(s_m h_m),\qquad
 \frac{D_{k+\ell}}{D_k}\ge(s_m h_m)^\ell\quad(\ell\ge1).              \tag{4}
\]
The first bound uses the eligibility of \(h_m\). The second uses equality at the contact and all preceding \(q_i<s_m h_m\). The third follows from \(H(k+\ell)\ge\widetilde H(k+\ell)\), equality at \(k\), and all subsequent virtual degrees at least \(s_m h_m\). In particular \(k\log h_m=o(s_m)\).

## 2. A single tilted-path estimate controls an entire geometric block

Fix \(b\in(0,1]\). For each \(m\), choose a minimizing depth-\(k\) prefix using only \(\mathcal F_k\), in fixed order if there is a tie. Below its endpoint partition the first-level children as evenly as possible into \(J=\lfloor c_{b,\epsilon} h_m\rfloor\) groups, with a fixed sufficiently small positive \(c_{b,\epsilon}\) and all large \(m\) (so \(J\ge1\)). Conditional on the prefix information, the groups are independent. In each group viewed as a subtree, the number \(D_\ell^{(g)}\) of depth-\(\ell\) paths from that endpoint is at least \(D_{k+\ell}/(2J D_k)\) for \(\ell\ge1\): (4) gives \(f_{k+1}\ge s_m h_m\), so each group contains at least \(f_{k+1}/(2J)\) children. Thus \(D_\ell^{(g)}\ge(s_m h_m)^\ell/(2J)\).

Set \(\lambda=(1+2\epsilon)s_m/b\), \(L=\mathbb E e^{-\lambda C}=(1-e^{-\lambda})/\lambda\). In one group let
\[
             Z_\ell=\frac{1}{D_\ell^{(g)}L^\ell}
                         \sum_{|v|=\ell} e^{-\lambda T_v},
\]
where \(T_v\) is the suffix's total cost and \(Z_0=1\). This is a mean-one martingale, since the offspring count is deterministic and constant at each level within the group. For two independent uniformly chosen depth-\(\ell\) paths, the probability of sharing at least \(j\) edges is \(1/D_j^{(g)}\). If \(R=\mathbb E e^{-2\lambda C}/L^2=O_b(s_m)\) is the common-edge second-moment factor, then
\[
 \sup_{\ell\ge1}\mathbb E(Z_\ell-1)^2
      \le\sum_{j\ge1}\frac{R^j}{D_j^{(g)}}\le O_b(J/h_m).
\]
Choose \(c_{b,\epsilon}\) to make this at most \(1/64\). Doob's \(L^2\) maximal inequality gives probability at least \(3/4\) that \(Z_\ell\ge1/2\) simultaneously for all \(\ell\).

For every \(s_m\le n<s_{m+1}\), take \(\ell=n-k\). The expected contribution to \(Z_\ell\) from paths outside the cost band \([b(1-4\epsilon),b]\) equals the probability of lying outside it for \(\ell\) independent tilted costs. Each \(\lambda\)-scaled tilted cost is a rate-one exponential conditioned to lie in \([0,\lambda]\). The conditioning event for all \(\ell\) costs has probability \((1-e^{-\lambda})^\ell\ge1/2\) for all large \(m\). By (4), \(\ell\ge(1-\epsilon)s_m\) eventually and \(\ell\le(1+\epsilon)s_m+O(1)\). Hence the two band endpoints after multiplying by \(\lambda\) are separated from the mean \(\ell\) of the unconditioned gamma sum by a fixed positive fraction depending on \(\epsilon\), in the respective directions. The elementary Chernoff bounds for sums of rate-one exponentials give a uniform \(O(e^{-c_\epsilon s_m})\) probability. Markov's inequality and a union bound over the \(O(s_m)\) lengths in the block show that, with probability \(1-o(1)\), the outside contribution is at most \(1/4\) at **every** length in the block.

Each group therefore has probability at least \(1/2\) of providing normalized weight at least \(1/4\) in the band at every such length. The chance none does is at most \(2^{-J}\), conditional on \(\mathcal F_k\), and is summable by (3). Almost surely at every large block one group works for that whole block. Its number of suffix paths in the band at length \(\ell=n-k\) is at least \(\tfrac14 D_\ell^{(g)} L^\ell e^{\lambda b(1-4\epsilon)}\).

## 3. Remove the tilt and pass to the actual random slack

On \(\{a-M_\infty>b\}\), each of the just-counted suffixes gives a full path within \(a\), since the minimizing prefix costs \(M_k\le M_\infty\). Using the group's size and dividing by \(D_n/n!\), we have for all these \(n\),
\[
          \frac{N_n(a)}{D_n/n!}
             \ge \frac{n!}{8J D_k}\,L^{n-k}\,e^{\lambda b(1-4\epsilon)}.
\]
With \(t=n/s_m\in[1,1+\epsilon+o(1)]\), Stirling's formula and (4) give the lower logarithmic \(n\)-th-root bound
\[
 \log b+\log\!\frac{t}{1+2\epsilon}-1
                    +\frac{(1+2\epsilon)(1-4\epsilon)}{t}-o(1).
\]
In fact the negative part of the prefix-size correction here is at most \(O_b(k(1+\log h_m)/n)=o(1)\); the group loss has \(\log J/n\to0\). The additional displayed terms tend to zero uniformly in the allowed \(t\) as \(\epsilon\downarrow0\). Taking countable rational \(\epsilon\downarrow0\), then countable rational \(b\uparrow a-M_\infty\) when the slack is positive, proves the lower limit for every rational \(a\in[0,1]\) on one probability-one event. The upper bound and monotonicity in \(a\), together with continuity of \((a-M_\infty)_+\), extend this to all budgets and prove (1).
