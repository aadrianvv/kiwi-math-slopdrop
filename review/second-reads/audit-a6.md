---
id: Audit A6
rank: 26
path: partials/audit-a6-triangle-free-eventual-unimodality/PROOF.md
read: second
date: 2026-12-10
verdict: VERIFIED
scope_change: none
prior_work: NO-EARLIER-MATCH — not re-searched in this second read; inputs Kwan–Pham arXiv:2610.10233 Cor. 1.2(2), JPP arXiv:2312.09202 Thm 1.11, Osthus–Prömel–Taraz 2003
replay: PASS
computation_role: SANITY-ONLY
status_change: none
math_repairs: 0
open_gaps: 0
confidence: medium
depends_on: none (external: Kwan–Pham Cor. 1.2(2); Jenssen–Perkins–Potukuchi Thm 1.11; Osthus–Prömel–Taraz Cor. 32 and main theorem; triangle containers + removal lemma; Lovász–Kruskal–Katona)
summary: Second read found the eventual strict-unimodality proof correct as it stands; two expository fixes (theta_even = 0.7213, not 0.7216; the constant K of regime R6 was undefined) — no mathematical repair.
---

# Second read — Audit A6 (eventual strict unimodality of triangle-free counts)

Independence: I did not open `review/reports/audit-a6.md` or any `git log`/`git show`
output for this entry. I read `PROOF.md` and `checks/` as they stand; the supporting files
were consulted only where §0 restates them.

## 1. Statement reviewed
$`F_m`$ = number of triangle-free graphs on labelled $`[n]`$ with $`m`$ edges, $`M=\lfloor n^2/4\rfloor`$,
$`m^*=\lfloor M/2\rfloor=\lfloor n^2/8\rfloor`$. There is an (ineffective) $`n_0`$ with
$`F_0<\dots<F_{m^*}>F_{m^*+1}>\dots>F_M>0=F_{M+1}`$ for all $`n\ge n_0`$. (Check:
$`\lfloor\lfloor n^2/4\rfloor/2\rfloor=\lfloor n^2/8\rfloor`$ — OK.)

## 2. Proof read (what I re-derived)

**Layer identities.** $`(m+1)F_{m+1}=F_ma_m`$ and $`a_ja_{j+1}=\mathbb E_j\sum_{e}A(G+e)`$ by
counting triples $`(G,e,e')`$ (each $`(j+1)`$-edge graph arises from $`j+1`$ deletions since the
family is a down-set) — OK. Loss bound $`A(G+uv)\ge A(G)-1-\deg u-\deg v`$ and
$`\sum_{uv}(\deg u+\deg v)=2j(n-1)`$, Jensen $`\mathbb EA^2\ge a^2`$ — OK.

**R1 (§0.1).** $`\mathbb E_mW\le W_0F_{m-2}/F_m`$ (wedge deletion injective), inductive ratios,
$`W_0\le n^3/2`$, $`N^3\sim n^6/8`$ give $`\mathbb E_mW/N\le4m^2/(\gamma^2n^3)\le9c_0^2+o(1)`$;
$`9c_0^2<1/3\iff c_0<1/(3\sqrt3)`$; base cases — OK.

**R2 (§1), main focus.** One-step loss $`\le1+2C\sqrt n/\delta`$ when $`a_j\ge\delta n^2`$,
$`j\le Cn^{3/2}`$ — OK. Sustained-descent claim: if some $`a_j>2\delta n^2`$ on $`[m-L,m]`$ then
before the first index with $`a\le\delta n^2`$ the total loss is $`\le L(1+2C\sqrt n/\delta)\le\delta n^2/4+L<\delta n^2`$
— contradiction; OK with $`L=\lfloor\delta^2n^{3/2}/(8C)\rfloor`$. $`p_{j+1}/p_j=a_j/(N-j)\le2\delta n^2/(0.4n^2)=5\delta`$ — OK.
*Kwan–Pham import.* I fetched arXiv:2610.10233 (v1 and v2). Corollary 1.2(2) (same number in
both versions): for strictly 2-balanced $`H`$ (not the 2-edge path), $`z\in[0,1)`$, if
$`2mn^{1/d_2(H)-2}\to c`$ and $`L/\mathbb EX_H\to z`$, then for $`G\sim G(n,m)`$,
$`\log P[X_H(G)\le L]=-(\Psi_{\rm Unif}(H,c,z)+o(1))m`$ with
$`\Psi_{\rm Unif}=\min_{W\ge0,\int W=1}\{\int W\log W+\frac{2c^{e(H)-1}}{|\mathrm{Aut}H|}\psi_z(t_H(W))\}`$, $`\psi_0(t)=t`$.
For $`K_3`$: $`d_2=2`$, strictly 2-balanced, $`e=3`$, $`|\mathrm{Aut}|=6`$, weight $`c^2/3`$; with
$`m=bn^{3/2}`$, $`c=2b`$, weight $`\frac43b^2`$, and $`L=0`$, $`z=0`$. So
$`\log p_j=-n^{3/2}[b\,\mathcal E(W)+\frac43b^3t(W)]_{\inf}+o(n^{3/2})`$, exactly the $`\Phi`$ of
§1 — the import says what is used. Only the triangle-free (z=0) uniform-model case is used.
*Lipschitz estimate.* Re-derived: competitor $`W\equiv1`$ gives $`\Phi(b)\le\frac43b^3`$; an
$`\varepsilon`$-minimiser ($`\varepsilon\le1`$) has $`\mathcal E\le E_0=(\frac43C^3+1)/(c/2)`$,
$`t\le t_0=(\frac43C^3+1)/(\frac43(c/2)^3)`$; $`\frac43|b'^3-b^3|\le4C^2|b'-b|`$; so
$`|\Phi(b)-\Phi(b')|\le(E_0+4C^2t_0)|b-b'|`$ on $`[c/2,C]`$ — OK, and $`K`$ is independent of
$`\delta`$, so choosing $`\log(5\delta)<-K-1`$ afterwards is legitimate. *Uniformity.* The
Corollary is stated for sequences; uniformity on $`b\in[c/2,C]`$ follows by the
subsequence argument using continuity of $`\Phi`$ (a subsequence of $`n`$ can be completed to a
full sequence with the same limit $`b`$) — OK. Contradiction
$`-KL-o(n^{3/2})\le L\log(5\delta)<-(K+1)L`$ with $`L=\Theta(n^{3/2})`$ — OK. Interval
$`[m-L,m]\subset[\frac c2n^{3/2},Cn^{3/2}]`$ needs $`\delta^2/(8C)<c/2`$ — stated.

**R3 (§0.2).** Unbalanced cuts: $`\binom Nr\binom{xM}{m-r}\le\binom Mm x^{m-r}(4em/r)^r`$ (using
$`\binom{xM}{k}\le x^k\binom Mk`$, $`\binom M{m-r}/\binom Mm\le(2m/M)^r`$), $`r\log(Cm/r)\le\delta m\log(C/\delta)=o(m)`$ — OK.
Fibre argument: triangles in $`D\cup I`$ have exactly one defect edge; $`E\le nr`$, max degree
$`\le2n`$; recursion $`(j+1)i_{j+1}\ge(V-j)i_j-2Ei_{j-1}`$ (re-derived by double counting, using
$`\#\{I\ni u\}\le i_{j-1}`$); induction needs $`k/V\to0`$ and $`kE/V^2=O(\delta m^2/n^3)\to0`$ — OK;
$`P(U\subseteq I)\le(2k/V)^{|U|}`$ — OK; exponential moment via subset expansion and convexity
$`e^{(K/n)d}-1\le\frac d{2n}(e^{2K}-1)`$, exponent $`\frac{2k}V\frac En(e^{2K}-1)=O(\delta m^2/n^2)=o(n)`$ — OK;
$`KV/(4n)\ge3n`$ for $`K=64`$, $`V\ge3n^2/16`$ — OK; transfer with $`\le2^n`$ fibres per graph — OK.
The input (OPT Corollary 32: deletion of $`\le\delta m`$ edges, $`\delta=e^{-8(1+o(1))m^2/n^3}`$) was
**not opened** (preprint not located); only its consequences $`\delta\to0`$, $`\delta m^2/n^3\to0`$ are used.

**R4 (§0.3).** Opened JPP arXiv:2312.09202v2, Theorem 1.11 ($`\varepsilon\in(0,1/14]`$,
$`m\ge(1-\varepsilon)\frac14n^{3/2}\sqrt{\log n}`$; unique strongly balanced max cut; defect graphs
$`\approx G(\cdot,q_2,\psi)`$, which by (1.4) is conditioned on $`\Delta\le50\max\{qn,\log n\}`$) and
(1.1)–(1.6). Recomputed $`q_0=n^{-1/2-c^2/2+o(1)}`$, $`\lambda^3n^2q_0,\lambda^3\mu=n^{-c^2/2+o(1)}`$,
$`q_2n=n^{1/2-c^2/2+o(1)}=o(\sqrt{n/\log n})`$ for $`c\ge13/14`$; non-addable crossing pairs
$`\le2m\Delta_D=o(n^2)`$ — OK.

**R5 (§0.4).** $`2^n(1-\varepsilon')^m=o(1)`$ since $`m\gg n`$; crossing non-edges addable in a
bipartite graph; $`(1-\varepsilon')M-m>m+1`$ for $`m\le(\frac18-\eta)n^2`$, $`\varepsilon'<\eta`$ — OK.
OPT main theorem used as stated (not opened; it is the well-known threshold $`\frac{\sqrt3}4n^{3/2}\sqrt{\log n}`$).

**R6 (§2), main focus.** Step 1: containers with $`e(C)<M-\varepsilon n^2/4`$ give
$`(1-\varepsilon)^m\binom Mm e^{o(n^2)}`$; stability via max-degree vertex:
$`e(H)+e(H[B])\le\sum_{b\in B}\deg b\le\Delta(n-\Delta)\le M`$ — OK; restored edges
$`\le\varepsilon n^2`$; shores $`\ge(c/2)n`$ — OK. Step 2: $`\binom P{m-r}\le\binom Mm`$ for
$`m\le M/2`$; mode bound $`P(\mathrm{Bin}(P,p)=pP)\ge1/(P+1)`$; maximal-cut degree argument; empty
$`\kappa n\times\kappa n`$ rectangle costs $`(1-p)^{\kappa^2n^2}`$, $`p\ge0.36`$; internal graphs
$`e^{O(\varepsilon\log(1/\varepsilon)n^2)}`$ — OK. Step 3: cover encoding
$`e^{2tnh(\kappa)+O(t\log n)}`$; $`\ge(t/2)|T|`$ disjoint forbidden pairs, probability
$`(1-p^2)^{(t/2)(c/2)n}`$; with $`c=0.1`$, $`p\ge0.36`$ the per-$`tn`$ gain is $`\ge0.00347`$, beaten by
$`2h(\kappa)`$ only if $`\kappa\gtrsim2\cdot10^{-4}`$ — so a valid $`\kappa`$ exists (computed) — OK.
Step 4: $`2^n/\binom n{\lfloor n/2\rfloor}=O(\sqrt n)`$; connectivity: for both shores
$`\ge n/3`$ and $`|X|=s\le n/2`$ the number of crossing pairs between $`X`$ and its complement is
$`\ge ns/12`$ (I brute-forced the minimum ratio over all shapes at $`n=120`$: $`2/9\ge1/12`$),
hypergeometric omission probability $`\le(1-m/P)^{ns/12}`$; unbalanced bipartitions
$`(8/9)^m`$ — OK. Bookkeeping $`U_m=2\#\{\text{conn. bip.}\}+\sum_{\rm disc}2^{c(G)}`$ so
$`|F_m-U_m/2|\le\#\text{nonbip}+\sum_{\rm disc}2^{c(G)}=e^{-\Omega(n)}U_m`$ — OK.
$`\mathbb E_md=O(1)`$ for $`m\ge0.1n^2`$ via $`(1-m/M)^d\le0.6^d`$ — OK.

**§2′ (extension through the centre).** $`\binom M{\lfloor M/2\rfloor}/\binom Mm=\prod_{i\le s}\frac{\lfloor M/2\rfloor+i}{\lceil M/2\rceil-i+1}\le e^{s(s+1)/(M/2-s)}=e^{O(\log^2n)}`$
re-derived; it is the only place $`m\le M/2`$ was used (I checked steps 1–4 for other uses: the
container ratio, unbalanced-cut ratio, $`p`$ lower bound and connectivity bound all hold for
$`m\le M/2+2n\log n`$) — OK. So $`F_m=\frac12U_m(1+O(e^{-cn}))`$ on $`[0.1n^2,M/2+2n\log n]`$.

**R7 (§0.5).** Identity (2) re-derived (including $`P\le m`$ cases). Deficits $`d=j^2`$ ($`n`$
even), $`d=j(j+1)`$ twice ($`n`$ odd) re-derived. Limits: $`\theta_{\rm even}=0.72132\ldots`$ (the
file said 0.7216 — corrected), $`\theta_{\rm odd}=0.47137\ldots`$, both in $`(0,1)`$ — OK. Sign
analysis of $`M-2m-1`$ by parity of $`M`$ — OK; $`|U_{m+1}-U_m|\ge\eta_0U_m/n^2\gg e^{-cn}U_m`$,
$`U_{m+1}\le2U_m`$ — OK.

**R8 (§0.6).** Lovász–Kruskal–Katona step and propagation — OK;
$`F_{m_0}\le U_{m_0}\le2^{n+M}<\binom{2m_0}{m_0}`$ since $`2m_0\ge M+n\log n-4`$ — OK.

**Stitching.** Case analysis on $`(\beta,\beta',\rho,\sigma)`$ checked for coverage of all limit
points: $`[0,c_0)\cup(0,\infty)\cup\{\infty\}`$ for $`\beta`$; $`\beta'<\sqrt3/4`$, $`[\sqrt3/4,1/2)`$,
$`>\sqrt3/4`$; $`\rho<1/8`$, $`=1/8`$ with $`\sigma\in[-\infty,-1)\cup(-2,2)\cup(1/2,\infty]`$, $`\rho>1/8\Rightarrow\sigma=\infty`$ — OK.
R6 needed a definition of its constant $`K`$: added (any integer $`K`$ with
$`2K-1\ge1+2\sum_{j\ge0}(j+1)^2(3/5)^{j^2}`$), which gives $`M-2m-1-\mathbb E_md\ge1`$; expository.

Not checked line by line: the supporting files `TRIANGLE-FREE-EXACT-MODE.md`,
`posets-triangle-sign-regimes.md`, `posets-triangle-dense-bridge.md` (unused alternative),
`posets-triangle-critical-transfer.md` (unused) beyond the restatements in §0; the container
theorem's exact theorem number in Balogh–Morris–Samotij; the two Osthus–Prömel–Taraz inputs
(not opened).

## 3. Edge cases and hypotheses
$`n`$ parity and $`M`$ parity handled separately in R7; $`F_M>0`$; $`m^*`$ formula; constants
chosen in the right order ($`K`$ before $`\delta`$ in R2; $`\kappa`$ before $`\varepsilon`$ in R6).
Ineffective $`n_0`$ is stated.

## 4. Cited results
| Citation | Used for | How verified |
|---|---|---|
| Kwan–Pham arXiv:2610.10233 (v1, v2) Cor. 1.2(2) | rate function in R2 | opened PDF; statement and constants matched |
| Jenssen–Perkins–Potukuchi arXiv:2312.09202v2 Thm 1.11, (1.1)–(1.6) | R4 | opened PDF; matched |
| Osthus–Prömel–Taraz, Combinatorica 23 (2003): Cor. 32 (preprint), main theorem | R3, R5 | could not access; used as stated |
| Balogh–Morris–Samotij / Saxton–Thomason containers; removal lemma | R6 step 1 | standard; not opened |
| Lovász form of Kruskal–Katona | R8 | standard |

## 5. Prior work
Not repeated.

## 6. Reproducibility
`python3 checks/check_a6_identities.py`: ran to completion (37 s), output tail matches
REPLAY.md. Independent SANITY-ONLY computations (scratch, not bundled): $`\theta`$ values; the
connectivity constant; the step-3 entropy/probability constants; $`9c_0^2=1/3`$ at the R1 threshold.

## 7. Changes made
- `0d847ed` [Audit A6] Correct theta_even value and define the constant K of regime R6
  (PROOF.md §0.5 value 0.7216→0.7213, also in `checks/REPLAY.md` and a comment in the check
  script — the script's stdout and hash are unchanged; new paragraph after §2 defining $`K`$).

## 8. Open gaps and coordinator requests
None. Confidence is medium (not high) only because the two Osthus–Prömel–Taraz inputs could
not be opened.
