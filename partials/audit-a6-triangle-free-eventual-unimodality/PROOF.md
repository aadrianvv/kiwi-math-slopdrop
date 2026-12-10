> **ID:** `Audit A6` · **Category:** Partial Theorem
> **Field:** Graphs, algorithms and games · **Source Year:** 2022
> **Target / Source:** [MathOverflow 435881](https://mathoverflow.net/q/435881)
> **Verification Status:** ⚙️ Computational checks bundled ([`checks/check_a6_identities.py`](checks/check_a6_identities.py), SANITY-ONLY; [`checks/REPLAY.md`](checks/REPLAY.md)) · Lean 4 not started
> **Supporting Proofs:** [`supporting/TRIANGLE-FREE-EXACT-MODE.md`](supporting/TRIANGLE-FREE-EXACT-MODE.md), [`supporting/posets-triangle-sign-regimes.md`](supporting/posets-triangle-sign-regimes.md), [`supporting/posets-triangle-dense-bridge.md`](supporting/posets-triangle-dense-bridge.md), [`supporting/posets-triangle-critical-transfer.md`](supporting/posets-triangle-critical-transfer.md)
> **Scope & Prior-Work Credit:** Credits Jenssen–Perkins–Potukuchi (2023/2025, Thm. 1.11) for the threshold window, Osthus–Prömel–Taraz (2003) for near-bipartite structure and the bipartiteness threshold, Kwan–Pham (arXiv:2610.10233, Cor. 1.2(2)) for the critical-scale rate function, and Balogh–Morris–Samotij / Saxton–Thomason containers with the removal lemma for the dense range; bundles supporting/TRIANGLE-FREE-EXACT-MODE.md for central strict comparisons; scoped to sufficiently large labelled orders (arbitrary finite n remains open).
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.
> **Verification campaign (2026-12):** VERIFIED-AFTER-REPAIR — [report](../../review/reports/audit-a6.md)

---

# Strict unimodality of labelled triangle-free graphs for all sufficiently large n

**Scope.** The 2022 [MO435881](https://mathoverflow.net/q/435881) conjecture quantifies over each n. The result here proves it for every sufficiently large n; it does not give a feasible finite cutoff or verify all exceptional n. Let F_m be the number of labelled triangle-free graphs on n vertices with m edges, N=binom(n,2), M=floor(n²/4), and m*=floor(M/2). For sufficiently large n, F_m strictly increases up to m* and strictly decreases from m* through M, after which it is zero.

This closes both density gaps of the earlier sharp-mode partial, bundled in [`supporting/TRIANGLE-FREE-EXACT-MODE.md`](supporting/TRIANGLE-FREE-EXACT-MODE.md) (essential for the central binomial comparisons and $`\theta`$-weighted deficit near the center; cf. Osthus–Prömel–Taraz, [DOI:10.1007/s00493-003-0016-1](https://doi.org/10.1007/s00493-003-0016-1)). The proof uses the earlier arguments in posets-triangle-sign-regimes.md for the sparse and growing-critical regimes and the right tail, and the original TRIANGLE-FREE-EXACT-MODE.md for the central window. Here are the two additional bridges and the complete stitching.

## Statement

**Source question.** MathOverflow 435881, "Number of triangle-free graphs with prescribed number of edges" (asked 4 Dec 2022; the asker confirmed in a comment that labelled graphs are meant), verbatim:

> Let $`f(n, e)`$ be the number of triangle-free graphs on $`n`$ vertices and $`e`$ edges. From empirical evidence, I am motivated to make the following conjecture.
>
> **Conjecture**: $`f(n,e)`$ is unimodal in $`e`$. In other words, for each $`n`$ there exists a mode $`m = m(n)`$ such that $`f(n, e) \leq f(n, e + 1)`$ if $`e < m`$, and $`f(n, e) \geq f(n, e + 1)`$ if $`e \geq m`$.

**Theorem (proved here).** Write $`F_m=f(n,m)`$ for the number of triangle-free graphs on the labelled vertex set $`[n]`$ with exactly $`m`$ edges, $`N=\binom n2`$, $`M=\lfloor n^2/4\rfloor`$ and $`m^*=\lfloor M/2\rfloor=\lfloor n^2/8\rfloor`$. There is $`n_0`$ such that for every $`n\ge n_0`$:
```math
F_0<F_1<\dots<F_{m^*}>F_{m^*+1}>\dots>F_M>0=F_{M+1}=\dots=F_N .
```
In particular the conjecture holds for all $`n\ge n_0`$, with strict inequalities and unique mode $`\lfloor n^2/8\rfloor`$ (for both parities of $`n`$ and of $`M`$). The proof gives no explicit $`n_0`$ (several inputs are ineffective), so the conjecture for $`n<n_0`$ is not addressed. For small $`n`$ the mode is *not* $`\lfloor n^2/8\rfloor`$ (e.g. $`n=7`$: $`F=(1,21,210,1295,5355,15204,29344,37110,28875,\dots)`$, mode $`7`$, while $`\lfloor 49/8\rfloor=6`$; see `checks/check_a6_identities.py`).

## Setup and notation

$`A(G)`$ is the number of non-edges $`uv`$ of $`G`$ with $`G+uv`$ triangle-free ("addable pairs"); $`a_m=\mathbb E_m A(G)`$ for $`G`$ uniform on the $`m`$-edge layer. Counting pairs ($`G`$, addable $`e`$) gives the exact layer identity $`(m+1)F_{m+1}=F_m a_m`$, so $`F_{m+1}>F_m\iff a_m>m+1`$. A *cut* is an unordered partition $`\{S,T\}`$ of $`[n]`$; its *capacity* is $`|S||T|=M-d`$ with *deficit* $`d\ge0`$; *defect* (internal) edges are those inside $`S`$ or $`T`$. $`U_m=\sum_{a=0}^n\binom na\binom{a(n-a)}m`$ is the ordered bicolored count. "Whp" means with probability $`1-o(1)`$ for the uniform $`m`$-edge triangle-free graph, along the sequence of $`(n,m)`$ considered. Every subgraph of the balanced complete bipartite graph is triangle-free, so $`F_m\ge\binom Mm`$ for $`m\le M`$; Mantel gives $`F_m=0`$ for $`m>M`$. The triangle-free graphs form a down-set.

**Regimes.** The proof is a list of regimes, each proving $`F_{m+1}>F_m`$ (left of $`m^*`$) or $`F_{m+1}<F_m`$ (right of $`m^*`$) along every sequence $`(n,m)`$ in it; they are stitched in §3.

| Regime | Range of $`m`$ | Where |
|---|---|---|
| R1 sparse | $`m\le c_0n^{3/2}`$, any fixed $`c_0<1/(3\sqrt3)`$ | §0.1 |
| R2 critical | $`cn^{3/2}\le m\le Cn^{3/2}`$, any fixed $`0<c<C`$ | §1 |
| R3 defect band | $`n^{3/2}\ll m\le t_3=\frac{\sqrt3}4n^{3/2}\sqrt{\log n}`$ | §0.2 |
| R4 threshold | $`\frac{13}{56}n^{3/2}\sqrt{\log n}\le m\le\frac12n^{3/2}\sqrt{\log n}`$ | §0.3 |
| R5 bipartite | $`(1+\varepsilon)t_3\le m\le(\frac18-\eta)n^2`$ | §0.4 |
| R6 dense left | $`0.1n^2\le m\le M/2-K`$ | §2 |
| R7 central | $`\lvert m-M/2\rvert\le2n\log n`$ | §0.5 with §2′ |
| R8 right tail | $`m\ge\lfloor n^2/8\rfloor+\lfloor n\log n/2\rfloor`$ | §0.6 |

## 0. Regimes taken from the supporting files (made self-contained in the verification campaign)

The arguments of this section are those of [`supporting/posets-triangle-sign-regimes.md`](supporting/posets-triangle-sign-regimes.md) (§§1–3) and [`supporting/TRIANGLE-FREE-EXACT-MODE.md`](supporting/TRIANGLE-FREE-EXACT-MODE.md) (§2), restated so that this file can be read alone.

### 0.1 Sparse range (R1)

Fix $`c_0<1/(3\sqrt3)`$ and $`\gamma=2/3`$. Claim: for large $`n`$ and all $`0\le j<c_0n^{3/2}`$, $`F_{j+1}/F_j\ge\gamma N/(j+1)`$ (which exceeds $`1`$). Induction on $`j`$; $`j=0,1`$ are clear ($`a_0=N`$, $`a_1=N-1`$). A non-edge that is not addable is the pair of ends of a wedge (2-edge path) of $`G`$, so $`A(G)\ge N-m-W(G)`$ with $`W`$ the number of wedges. For a fixed wedge, deleting its two edges injects the $`m`$-edge graphs containing it into layer $`m-2`$; there are $`W_0=n\binom{n-1}2\le n^3/2`$ wedges, so by the inductive ratios
```math
\mathbb E_mW\le W_0\frac{F_{m-2}}{F_m}\le W_0\frac{m(m-1)}{(\gamma N)^2},\qquad \frac{\mathbb E_mW}{N}\le\frac{4c_0^2}{\gamma^2}+o(1)=9c_0^2+o(1)<\frac13 .
```
Hence $`a_m\ge N(1-o(1)-9c_0^2)\ge\gamma N`$, which is the claim at $`m`$.

### 0.2 Defect band below the bipartiteness threshold (R3)

Let $`n^{3/2}\ll m\le t_3`$. Osthus–Prömel–Taraz (Corollary 32 of the authors' preprint of *For which densities are random triangle-free graphs almost surely bipartite?*, Combinatorica 23 (2003)) show that whp $`G`$ can be made bipartite by deleting at most $`\delta m`$ edges, $`\delta=e^{-8(1+o(1))m^2/n^3}`$; thus $`\delta\to0`$ and $`\delta m^2/n^3\to0`$. Call such a cut *small-defect*.

*Unbalanced cuts are negligible.* If a shore has fewer than $`n/4`$ vertices, the capacity is at most $`\frac34M+O(n)`$. Graphs with $`r\le\delta m`$ defects across such a cut number at most $`\binom Nr\binom{(3/4+o(1))M}{m-r}\le\binom Mm(3/4+o(1))^{m-r}(Cm/r)^r`$, and $`r\log(Cm/r)\le\delta m\log(C/\delta)=o(m)`$. Summing over $`\le2^n`$ cuts and $`\le m+1`$ values of $`r`$ gives $`o(\binom Mm)=o(F_m)`$ since $`m\gg n`$.

*A fixed balanced fiber.* Fix a cut with shores $`\ge n/4`$ (so $`V=|S||T|\ge3n^2/16`$ crossing pairs) and a triangle-free defect graph $`D`$ with $`r\le\delta m`$ edges; put $`k=m-r`$. A triangle of $`D\cup I`$ ($`I`$ the crossing edges) has exactly one defect edge $`xy`$ and two crossing edges $`xz,yz`$, so the admissible $`I`$ are exactly the independent $`k`$-sets of the conflict graph $`H`$ on crossing pairs in which $`xz\sim yz`$ whenever $`xy\in D`$. $`H`$ has $`E\le nr`$ edges and maximum degree $`\le2n`$, and a crossing pair is addable to $`D\cup I`$ iff it is not in $`I\cup N_H(I)`$. With $`i_j`$ the number of independent $`j`$-sets, double counting extensions gives $`(j+1)i_{j+1}\ge(V-j)i_j-2Ei_{j-1}`$, whence inductively $`i_{j+1}/i_j\ge V/(2(j+1))`$ for $`j\le k`$ (as $`k/V\to0`$ and $`kE/V^2=O(\delta m^2/n^3)\to0`$), and for the uniform $`I`$: $`\mathbb P(U\subseteq I)\le i_{k-|U|}/i_k\le(2k/V)^{|U|}`$. For $`X=\sum_{v\in I}\deg_H v`$ and $`K=64`$, expanding $`\prod_{v\in I}e^{(K/n)\deg v}`$ over subsets and using convexity on $`[0,2n]`$,
```math
\mathbb Ee^{(K/n)X}\le\prod_v\Bigl[1+\tfrac{2k}{V}\bigl(e^{(K/n)\deg v}-1\bigr)\Bigr]\le\exp\Bigl[\tfrac{2k}{V}\tfrac En(e^{2K}-1)\Bigr]=e^{o(n)},
```
so $`\mathbb P(X>V/4)\le e^{-KV/(4n)+o(n)}\le e^{-3n+o(n)}`$. If $`X\le V/4`$ then $`A(G)\ge V-k-X\ge V/2`$.

*Transfer to the uniform graph.* A graph lies in at most $`2^n`$ fibers (one per cut), so the graphs that are bad ($`X>V/4`$) in at least one balanced small-defect fiber number at most $`2^ne^{-3n+o(n)}F_m=o(F_m)`$. Whp $`G`$ has a balanced small-defect cut and is good in its fiber, so $`A(G)\ge3n^2/32`$ whp and $`a_m=\Omega(n^2)\gg m+1`$.

### 0.3 Threshold window (R4)

Let $`\frac{13}{56}n^{3/2}\sqrt{\log n}\le m\le\frac12n^{3/2}\sqrt{\log n}`$. Jenssen–Perkins–Potukuchi, *On the evolution of structure in triangle-free graphs*, arXiv:2312.09202v2, Theorem 1.11 with $`\varepsilon=1/14`$, gives whp a unique strongly balanced max cut ($`\bigl||A|-|B|\bigr|\le10(n\log n)^{1/4}`$, capacity $`(1-o(1))n^2/4`$) whose two defect graphs are, up to $`o(1)`$ total variation, samples of $`G(\cdot,q_2,\psi)`$, a law conditioned on maximum degree $`\le50\max\{q_2n,\log n\}`$. From their (1.1)–(1.6): $`\lambda\sim4m/n^2`$, $`\lambda^2n=\Theta(\log n)`$, $`\lambda^3n,\lambda^4n\to0`$, $`q_0/(1-q_0)=\lambda e^{-\lambda^2n/2}`$, $`q_1/(1-q_1)=\lambda e^{-\lambda^2n/2+\lambda^3n-7\lambda^4n/4}`$, $`\mu=\binom{n/2}2q_1e^{\lambda^3n^2q_0}`$, $`q_2/(1-q_2)=\frac{q_1}{1-q_1}e^{4\lambda^3\mu}`$. Writing $`m=\frac c4n^{3/2}\sqrt{\log n}`$ with $`c\in[13/14,2]`$: $`q_0=n^{-1/2-c^2/2+o(1)}`$, $`\lambda^3n^2q_0=n^{-c^2/2+o(1)}\to0`$, $`\lambda^3\mu=n^{-c^2/2+o(1)}\to0`$, so $`q_2=n^{-1/2-c^2/2+o(1)}`$ and the defect maximum degree is $`\Delta_D\le50\max\{q_2n,\log n\}=o(\sqrt{n/\log n})`$. A crossing non-edge $`xz`$ is non-addable only if some crossing edge $`yz`$ or $`xw`$ meets a defect edge $`xy`$ or $`wz`$; there are at most $`2m\Delta_D=o(n^2)`$ such pairs. Hence whp $`A(G)\ge(1-o(1))n^2/4-m-o(n^2)`$ and $`a_m\gg m+1`$.

### 0.4 Above the threshold (R5)

Let $`(1+\varepsilon)t_3\le m\le(\frac18-\eta)n^2`$ with fixed $`\varepsilon,\eta>0`$. By Osthus–Prömel–Taraz (main theorem: $`\mathbb P[G\text{ bipartite}]\to1`$ for $`m\ge(1+\varepsilon)t_3`$), $`G`$ is whp bipartite. Bipartite graphs all of whose bipartitions have capacity $`\le(1-\varepsilon')M`$ number at most $`2^n\binom{(1-\varepsilon')M}{m}\le2^n(1-\varepsilon')^m\binom Mm=o(F_m)`$. For bipartite $`G`$ with a cut of capacity $`P`$, every crossing non-edge is addable, so $`A(G)\ge P-m`$. Thus $`a_m\ge(1-o(1))\bigl((1-\varepsilon')M-m\bigr)>m+1`$ once $`\varepsilon'<\eta`$.

### 0.5 Central window (R7)

(From `supporting/TRIANGLE-FREE-EXACT-MODE.md` §2; the error estimate it needs is now supplied by §2′ below.) For each $`a`$ the consecutive-binomial identity $`\binom P{m+1}-\binom Pm=\binom Pm\frac{P-2m-1}{m+1}`$ (both sides $`0`$ if $`P<m`$) with $`P=M-d`$ gives, after summing with weights $`w_a\propto\binom na\binom{a(n-a)}m`$,
```math
U_{m+1}-U_m=\frac{U_m}{m+1}\bigl(M-2m-1-\mathbb E_md\bigr). \qquad (2)
```
For $`|m-M/2|\le2n\log n`$, $`\mathbb E_md`$ converges uniformly to $`\theta_{\rm even}=\sum_jj^22^{-j^2}/\sum_j2^{-j^2}\approx0.7213`$ ($`n`$ even: $`a=n/2+j`$, $`d=j^2`$, $`j\in\mathbb Z`$) or $`\theta_{\rm odd}=\sum_{j\ge0}j(j+1)2^{-j(j+1)}/\sum_{j\ge0}2^{-j(j+1)}\approx0.4713`$ ($`n`$ odd: $`a=\lfloor n/2\rfloor-j`$ and its complement, $`d=j(j+1)`$): normalizing by $`\binom n{\lfloor n/2\rfloor}\binom Mm`$, for fixed $`j`$ the first ratio tends to $`1`$ and the second, $`\prod_{0\le i<d}\frac{M-m-i}{M-i}`$, to $`2^{-d}`$; both ratios are dominated by $`(3/5)^d`$, which allows truncation. Both limits lie in $`(0,1)`$ (for $`n`$ even the numerator minus the denominator is $`-1+2\sum_{j\ge2}(j^2-1)2^{-j^2}<0`$, the first term being $`3/8`$ and later ones decreasing faster than $`1/12`$; for $`n`$ odd it is $`-1+\sum_{j\ge1}(j(j+1)-1)2^{-j(j+1)}<0`$). So there is an absolute $`\eta_0>0`$ with $`\eta_0\le\mathbb E_md\le1-\eta_0`$ in the window for large $`n`$. Since $`M-2m-1`$ is an integer that is $`\ge1`$ for $`m<\lfloor M/2\rfloor`$ (it is $`\ge1`$ when $`M`$ is even and $`m\le M/2-1`$, $`\ge2`$ when $`M`$ is odd and $`m\le(M-3)/2`$), equals $`0`$ at $`m=\lfloor M/2\rfloor`$ for $`M`$ odd and is $`\le-1`$ for all other $`m\ge\lfloor M/2\rfloor`$, (2) gives $`U_{m+1}>U_m`$ for $`m<m^*`$ and $`U_{m+1}<U_m`$ for $`m\ge m^*`$, with $`|U_{m+1}-U_m|\ge\eta_0U_m/(m+1)\ge\eta_0U_m/n^2`$. By §2′, $`F_m=\frac12U_m(1+O(e^{-cn}))`$ uniformly in the window, and $`U_{m+1}\le2U_m`$ there, so $`F_{m+1}-F_m`$ has the sign of $`U_{m+1}-U_m`$.

### 0.6 Right tail (R8)

Lovász's form of Kruskal–Katona: for a down-set with layer sizes $`F_j`$, if $`F_{m+1}=\binom x{m+1}>0`$ ($`x\ge m+1`$ real) then $`F_m\ge\binom xm`$ (shadow bound). If moreover $`F_m\le\binom{2m}m`$ then $`x\le2m`$, so $`F_{m+1}=\binom xm\frac{x-m}{m+1}<\binom xm\le F_m`$. Thus $`F_m\le\binom{2m}m`$ and $`F_m>0`$ imply $`F_{m+1}<F_m`$, and then $`F_{m+1}<\binom{2m}m<\binom{2m+2}{m+1}`$, so the hypothesis propagates to all larger $`m`$ (and once a layer is empty all later ones are). It therefore suffices to have $`F_{m_0}\le\binom{2m_0}{m_0}`$ at $`m_0=\lfloor n^2/8\rfloor+\lfloor n\log n/2\rfloor`$, which lies in the window of §0.5. There §2′ gives $`F_{m_0}\le U_{m_0}\le2^{n+M}`$, while $`\binom{2m_0}{m_0}\ge4^{m_0}/(2m_0+1)\ge2^{M+n\log n-4}/(n^2+1)`$. (The supporting file instead uses the Erdős–Kleitman–Rothschild total-count bound $`F_m=O(2^{n^2/4+n})`$ for every $`m`$, which also suffices.)

## 1. Fixed-size critical bridge

Let a_j be the uniform F_j layer mean of A(G), the number of addable edges. The exact identities
    F_(j+1)/F_j = a_j/(j+1),
    a_j a_(j+1) = E_j[ sum_{e addable in G} A(G+e) ]
follow by counting one and two successive additions. Adding uv kills at most 1+deg(u)+deg(v) formerly addable choices, since each lost choice other than uv must close a triangle containing uv. The sum of the endpoint degree terms over addable pairs is at most (n−1)Σ_v deg(v)=2j(n−1). Jensen gives
    a_(j+1) ≥ a_j−1−2j(n−1)/a_j
whenever a_j>0. This is a fixed-layer statement and does not use a grand-canonical transfer.

Fix 0<c<C. If j≤C n^(3/2) and a_j≥δ n², the one-step loss is at most 1+(2C/δ)√n. Thus if a_m≤δ n², all a_j≤2δn² in [m−L,m], for L=floor(δ² n^(3/2)/(8C)): otherwise a descent from above 2δ n² to at most δ n² within L steps contradicts the additive loss bound on each step before the first crossing of δ n². Take δ small so L/n^(3/2)<c/2. Put p_j=F_j/binom(N,j). On this interval, N−j≥.4 n² for large n, so p_(j+1)/p_j = a_j/(N−j) ≤ 5δ for j<m. In particular
    log p_m−log p_(m−L) ≤ L log(5δ).

On the other hand [Nonlinear lower-tail large deviations at criticality, Cor. 1.2(2)](https://arxiv.org/html/2610.10233v1) at zero triangle count gives
    log p_j=−n^(3/2) Φ(j/n^(3/2))+o(n^(3/2)),
    Φ(b)=inf { b ∫W log W +(4b³/3)t_triangle(W) : W symmetric nonnegative, ∫W=1 }.
Here j may be any sequence converging in rescaled density to a positive constant, and the error is locally uniform by subsequences once Φ is continuous. Both integrands in the objective give nonnegative terms (Jensen for the entropy integral). On b in [c/2,C], approximate minimizers with error ≤1 have uniformly bounded entropy and triangle density using W=1 as competitor. Evaluate the same approximate minimizer at b' and interchange b,b': the mean value theorem gives a finite Lipschitz constant K for Φ on this compact interval, independent of δ.

*Lipschitz step written out (verification campaign).* For $`b\in[c/2,C]`$ and $`0<\varepsilon\le1`$ let $`W`$ satisfy $`b\,\mathcal E(W)+\frac43b^3t(W)\le\Phi(b)+\varepsilon`$, where $`\mathcal E(W)=\int W\log W\ge0`$ and $`t=t_{\rm triangle}`$. The competitor $`W\equiv1`$ gives $`\Phi(b)\le\frac43b^3`$, so $`\mathcal E(W)\le E_0:=(\frac43C^3+1)/(c/2)`$ and $`t(W)\le t_0:=(\frac43C^3+1)/(\frac43(c/2)^3)`$, uniformly in $`\varepsilon\le1`$. For $`b'\in[c/2,C]`$, $`\Phi(b')\le b'\mathcal E(W)+\frac43b'^3t(W)\le\Phi(b)+\varepsilon+|b'-b|(E_0+4C^2t_0)`$. Letting $`\varepsilon\to0`$ and exchanging $`b,b'`$ gives $`|\Phi(b)-\Phi(b')|\le K|b-b'|`$ with $`K=E_0+4C^2t_0`$ (an approximate minimizer with error bounded by $`1`$ alone would only give $`\Phi(b')\le\Phi(b)+1+K|b-b'|`$, which is not enough). In particular $`\Phi`$ is continuous, which is what the uniformity-by-subsequences remark needs. In the source, $`\Phi(b)`$ is $`b\,\Psi_{\rm Unif}(K_3,2b,0)`$ of Kwan–Pham, Corollary 1.2(2) (arXiv:2610.10233v2): there $`2mn^{-3/2}\to c`$, $`\psi_0(t)=t`$, and the weight $`2c^{e(H)-1}/|\mathrm{Aut}(H)|=c^2/3=\frac43b^2`$ for $`m=bn^{3/2}`$. Choose log(5δ)<−K−1. The variational estimate gives log p_m−log p_(m−L)≥−K L−o(n^(3/2)), contradicting the preceding sustained descent as L is a fixed positive multiple of n^(3/2). Therefore a_m≥δn² for every m in [c n^(3/2),C n^(3/2)] for large n, and a_m>m+1.

## 2. Dense-left bridge without a qualitative-error assumption

Fix e.g. c=.1 and c n²≤m≤M/2. Uniformly here the number of nonbipartite triangle-free graphs is at most exp(−Ω(n)) times the bipartite graph count. Derivation:

1. Standard triangle containers ([Balogh–Morris–Samotij](https://doi.org/10.1090/S0894-0347-2014-00816-X)) give exp(o(n²)) containers with at most η n³ triangles, for any fixed η>0. Triangle removal, with η small enough, gives a triangle-free remainder after deleting at most ε n²/4 edges from each. Containers with less than M−ε n²/4 edges account for exp(−Ω(n²)) binom(M,m) or fewer m-subgraphs, by the binomial capacity ratio. For each larger container the remainder has at least M−ε n²/2 edges. In a triangle-free graph with a maximum-degree Δ vertex, let A be its independent neighborhood and B the complement. Then e(H)+e(H[B])≤Δ(n−Δ)≤M by the degree bound on B, so the remainder has a cut with at most εn²/2 internal edges. Restoring deleted edges gives at most εn² internal edges for each member. Thus, except for the exponentially small first class, choose a max cut with r≤εn² internal edges. Both shores have size at least (c/2)n by the number m−r of cross edges, for ε≤c/2. The independent alternative input is the quantitative [Balogh–Morris–Samotij–Warnke sparse structure theorem](https://arxiv.org/abs/1307.5967) as detailed in posets-triangle-dense-bridge.md.
2. Freeze the cut and an internal graph T. The crossing subset has size m−r inside a universe P≤M of pairs; every such subset is counted by binom(P,m−r)≤binom(M,m) since m≤M/2. Its uniform law is the Bernoulli(p) law conditioned on exactly m−r selected pairs, p=(m−r)/P bounded below (discard impossible fibers). Conditioning costs at most P+1 by the binomial mode bound, including p=1. If some vertex has ≥κn internal neighbors, maximality of the cut gives ≥κn cross neighbors. The rectangle between those two sets must be empty. Choose the vertex and its crossing neighborhood in ≤n2^n ways; the Bernoulli rectangle cost is exp(−Ω(κ² n²)). All internal graphs with ≤εn² edges together cost at most exp(O(ε log(1/ε)n²)). Choose ε sufficiently small after κ.
3. Otherwise T has max degree ≤κn and is nonempty for nonbipartite graphs. A maximal matching of size t≥1 across the two internal graphs gives a vertex cover of 2t endpoints. The cover and at most κn neighbors of each endpoint encode T, nonuniquely, in exp(2t n h(κ)+O(t log n)) possibilities, with h the binary entropy in natural logs. At least t/2 edges of the matching are in one shore. Each creates one pair of mutually forbidden crossing incidences for every opposite vertex. These Ω(tn) pairs of crossing edge variables are disjoint, so the Bernoulli triangle-free probability is at most (1−p²)^(Ω(tn))=exp(−Ω(tn)) with constant depending only on c. Choose κ small enough that the cover entropy loses to this bound. Conditioning, then summing t≥1, costs exp(−Ω(n)) binom(M,m) per cut.
4. The union over cuts costs at most 2^n; the bipartite count is Ω(binom(n,floor(n/2)) binom(M,m)) since a balanced random crossing graph of this fixed density is connected with probability 1−exp(−Ω(n)), and connected graphs have a unique unordered bipartition. The ratio between 2^n and the central n-choose coefficient is O(√n). To verify the connectivity claim, a cut with both sides ≥n/3 has ≥ns/12 crossing pairs between any candidate component of size s≤n/2 and its complement; omitting all these from a dense fixed-size graph has probability at most (1−p)^(ns/12). The union bound over candidate component sets gives exp(−Ω(n)). The same estimate controls disconnected overcount for the bipartitions with both sides ≥n/3; all other bipartitions have capacity ≤2n²/9 and their contribution relative to balanced cuts is exp(−Ω(n²)).

Consequently F_m=U_m(1+O(exp(−Ω(n))))/2, where U_m is the ordered bicolored count. At m≥c n² its capacity deficit d=M−|A||B| has weighted mean O(1): ratio to a balanced-cut term at distance d is at most (1−m/M)^d, and deficits are j² or j(j+1), with at most two shore sizes per j. The exact binary-coefficient difference identity
    U_(m+1)−U_m = (U_m/(m+1))(M−2m−1−E_m d)
is positive with a relative gap ≫n^−2 all the way up to the old central window. The exponential comparison error cannot change the sign. Use only m and m+1≤M/2 here; the old window already includes the center.

*(Second read, verification campaign: the constant $`K`$ of regime R6.)* Since $`\binom n a\le\binom n{\lfloor n/2\rfloor}`$ and $`m/M\ge0.4`$, the bound above gives $`\mathbb E_md\le\theta^*:=2\sum_{j\ge0}(j+1)^2(3/5)^{j^2}`$ for all $`m\ge0.1n^2`$ (the balanced term alone lower-bounds the normalizing sum), an absolute constant. Fix an integer $`K`$ with $`2K-1\ge\theta^*+1`$. Then for $`m\le M/2-K`$ one has $`M-2m-1-\mathbb E_md\ge1`$, so $`U_{m+1}-U_m\ge U_m/(m+1)\ge U_m/n^2`$, which is the relative gap used above; R6 in the table means $`0.1n^2\le m\le M/2-K`$ with this $`K`$.

## 2′. The same relative error through the central window (verification-campaign repair)

`supporting/TRIANGLE-FREE-EXACT-MODE.md` (1) derives an absolute error $`O(2^{M+n}e^{-cn^{5/8}})`$ for the central window from lemma-level bounds in Erdős–Kleitman–Rothschild (1976). That source could not be opened during the review, so those constants are not relied on. Instead, the argument of §2 gives, for some absolute $`c>0`$ and uniformly in $`0.1n^2\le m\le M/2+2n\log n`$,
```math
F_m=\tfrac12U_m\bigl(1+O(e^{-cn})\bigr). \qquad (2')
```
Only one step of §2 used $`m\le M/2`$, namely $`\binom P{m-r}\le\binom Mm`$ in step 2. For $`M/2<m\le M/2+2n\log n`$ replace it by $`\binom P{m-r}\le\binom M{\lfloor M/2\rfloor}\le e^{O(\log^2n)}\binom Mm`$: with $`s=m-\lfloor M/2\rfloor\le2n\log n+1`$, $`\binom M{\lfloor M/2\rfloor}/\binom Mm=\prod_{i=1}^{s}\frac{\lfloor M/2\rfloor+i}{\lceil M/2\rceil-i+1}\le\exp\bigl(\sum_{i\le s}\frac{2i}{M/2-s}\bigr)=\exp(O(s^2/M))=e^{O(\log^2n)}`$. Every bound in steps 1–4 is $`e^{-\Omega(n)}`$ or $`e^{-\Omega(n^2)}`$ relative to $`\binom n{\lfloor n/2\rfloor}\binom Mm\le U_m`$, so the extra factor is absorbed. The other inputs are unchanged on the larger range: $`p=(m-r)/P\ge0.36`$ (and $`p\le1`$; only a lower bound on $`p`$ is used), the container count $`\binom{M-\varepsilon n^2/4}{m}\le(1-\varepsilon)^m\binom Mm`$, the unbalanced-cut bound $`\binom{2n^2/9}m\le(8/9+o(1))^m\binom Mm`$, and the connectivity bound $`(1-m/P)^{ns/12}`$ with $`m/P\ge0.4`$. In §2 step 4, comparing the union over $`2^n`$ cuts with $`U_m\ge\binom n{\lfloor n/2\rfloor}\binom Mm`$ costs only $`O(\sqrt n)`$, so any $`e^{-\Omega(n)}`$ per-cut bound suffices. This gives (2′); it is what §0.5 and §0.6 use.

## 3. Stitching and priority

Sparse deletion induction covers m≤c_0 n^(3/2) for some c_0>0. Section 1 covers all sequences with rescaled edge count bounded away from zero and infinity, overlapping the sparse estimate. For rescaled edge count tending to infinity and m=o(n²), the earlier fixed-layer defect argument covers up to t_3=(√3/4)n^(3/2)√log n, the Jenssen–Perkins–Potukuchi transfer covers the threshold neighborhood through n^(3/2)√log n/2, and Osthus–Prömel–Taraz then gives bipartiteness. Their overlap gives strict increase in all cases. The earlier above-threshold coarse argument also covers positive densities ≤.11 n², overlapping Section 2's m≥.1 n². Section 2 overlaps the old central window |m−M/2|≤n log n; the old exact central comparisons locate m*. The Lovász–Kruskal–Katona criterion and the EKR total-count estimate overlap the central window on the right, down to F_M and then the zeros. Uniform eventuality follows by subdividing any hypothetical bad sequence into those covered regimes (take subsequences of the edge-density ratios if required).

*Stitching written out (verification campaign).* Suppose the theorem fails. Then there are infinitely many $`n`$ with some $`m=m_n\in[0,M-1]`$ violating the claimed strict inequality between $`F_m`$ and $`F_{m+1}`$. Pass to a subsequence along which $`m/n^{3/2}\to\beta\in[0,\infty]`$, $`m/(n^{3/2}\sqrt{\log n})\to\beta'\in[0,\infty]`$, $`m/n^2\to\rho\in[0,\frac14]`$ and $`(m-M/2)/(n\log n)\to\sigma\in[-\infty,\infty]`$. If $`\beta<c_0`$, R1 applies eventually. If $`0<\beta<\infty`$, R2 applies (with $`c<\beta<C`$). If $`\beta=\infty`$ and $`\beta'<\sqrt3/4`$, R3 applies. If $`\beta'\in[\sqrt3/4,\frac12)`$ (in particular $`\beta'>13/56`$), R4 applies. If $`\beta'>\sqrt3/4`$ and $`\rho<\frac18`$, choose $`\varepsilon,\eta>0`$ with $`\beta'>(1+\varepsilon)\sqrt3/4`$, $`\rho<\frac18-\eta`$: R5 applies. If $`\rho=\frac18`$ and $`\sigma<-1`$, R6 applies (eventually $`m\ge0.1n^2`$ and $`M/2-m\ge n\log n\gg K`$). If $`|\sigma|<2`$, R7 applies; if $`\sigma>1/2`$ (in particular if $`\rho>\frac18`$), R8 applies (the condition $`m\ge m_0`$ holds eventually, and R8 covers every $`m\ge m_0`$). These cases cover every limit point, a contradiction. The overlaps used are $`c_0>0`$ versus arbitrary $`c>0`$; $`13/56<\sqrt3/4<1/2`$; $`0.1<1/8`$; and $`\sigma\in(-2,2)`$ versus $`\sigma<-1`$ and $`\sigma>1/2`$. The positive constant $`n_0`$ exists but is not computed.

The independent checks of Sections 1 and 2 agreed. Current [Left to Solve record](https://lefttosolve.com/p/mo-435881) presents an all-n statement and tail reduction only. Exact-number/source and keyword search found no matching eventual result, but priority is not certified. The original all-n question remains open here: the fixed-size asymptotic and the structural constants do not yield a manageable exact base range. No full-target tally change.

Native GitHub tree spot check: the complete 1337isnot1337/solved-conjectures and kolinhuang0427/open-math-results listings had no matching MO identifier or matching triangle/unimodality filename at this pass; the FlareZ123/sniper recursive listing had no hit but was truncated, so it is only a bounded screen. No exclusivity claim.

## Prior work and what is new

- **Question.** MathOverflow 435881 (Dec 2022), cross-posted from Math.SE 4590911; no answers. The Left to Solve record (lefttosolve.com/p/mo-435881, checked December 2026) lists it as open, with a reduction but no asymptotic theorem.
- **Inputs used, with locations.** (i) Kwan–Pham, *Nonlinear lower-tail large deviations at criticality*, arXiv:2610.10233v2 (Oct/Nov 2026, preprint), Corollary 1.2(2) with $`H=K_3`$, $`z=0`$ (regime R2). (ii) Osthus–Prömel–Taraz, Combinatorica 23 (2003) 105–150: Corollary 32 of the authors' preprint (near-bipartite structure for $`n^{3/2}\ll m\le t_3`$, R3) and the main theorem (bipartiteness for $`m\ge(1+\varepsilon)t_3`$, R5). (iii) Jenssen–Perkins–Potukuchi, arXiv:2312.09202v2, Theorem 1.11 and (1.1)–(1.6) (R4). (iv) Hypergraph containers for triangle-free graphs (Balogh–Morris–Samotij, J. Amer. Math. Soc. 28 (2015), Theorem 2.2; Saxton–Thomason, Invent. Math. 201 (2015)) and the triangle removal lemma (R6/R7, §2, §2′). (v) Lovász's form of the Kruskal–Katona theorem (R8). (vi) The bipartite count $`U_m`$ and the deficit weights $`2^{-j^2}`$, $`2^{-j(j+1)}`$ are the standard theta-type corrections seen in the enumeration of bipartite graphs (cf. MO 118686); Erdős–Kleitman–Rothschild (1976) is not needed after §2′.
- **What this writeup adds.** The layer-by-layer comparisons $`a_m\gtrless m+1`$ in each regime (the two-step loss bound in R2, the fiber/independent-set argument in R3, the exponentially small relative error in §2/§2′, the parity analysis of $`M-2m-1-\mathbb E_md`$) and their stitching into strict unimodality with mode $`\lfloor n^2/8\rfloor`$ for all large $`n`$. Searches (arXiv abstract and full text: "triangle-free" with unimodal/log-concave/number of edges; web; MO/MSE; OEIS A213434 and A006785; the Left to Solve record; December 2026) found no earlier eventual-unimodality result; this is a negative search result, not a priority certificate. The all-$`n`$ conjecture remains open.

## Reproducibility

The proof uses no computation. `checks/check_a6_identities.py` (added in the verification campaign) is **SANITY-ONLY**: it brute-forces $`n\le7`$ to test the exact identities of §0 and §1, and checks identity (2) and the mode $`\lfloor n^2/8\rfloor`$ of $`U_m`$ for $`n\le131`$ in exact integer arithmetic. Commands and expected output: [`checks/REPLAY.md`](checks/REPLAY.md).

## Status of the supporting files

`supporting/TRIANGLE-FREE-EXACT-MODE.md` and `supporting/posets-triangle-sign-regimes.md` are the sources of §0; their arguments are restated there, except that the central-window error bound (1) of the former is superseded by §2′. `supporting/posets-triangle-dense-bridge.md` is an alternative to §2 on $`[0.11,0.13]n^2`$ via the Balogh–Morris–Samotij–Warnke sparse stability theorem (arXiv:1307.5967); it is not used, and its inputs were not re-checked. `supporting/posets-triangle-critical-transfer.md` records an unsuccessful approach and is not used.
