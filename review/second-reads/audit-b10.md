---
id: Audit B10
rank: 26
path: partials/audit-b10-tsuchiya-ehrhart-simultaneous-asymptotic/PROOF.md
read: second
date: 2026-12-10
verdict: VERIFIED
scope_change: none
prior_work: NO-EARLIER-MATCH — not re-searched in this second read; source Tsuchiya arXiv:1501.02138v3 Conj. 2.6 / Prop. 2.7
replay: PASS
computation_role: SANITY-ONLY
status_change: none
math_repairs: 0
open_gaps: 0
confidence: medium
depends_on: none (external: Tsuchiya Prop. 2.7, Cor. 2.5, Lemma 1.1; Hibi's inequalities via supporting/analytic-tsuchiya-growing-gap.md §1)
summary: Second read re-derived the saddle-point constants, Airy normalisations, tail and barrier estimates of PROOF.md and the two Airy supporting files; no error found; the gamma-window and growing-gap supporting files were not checked line by line.
---

# Second read — Audit B10 (Tsuchiya Conjecture 2.6 for all large d)

Independence: I did not open `review/reports/audit-b10.md` or any `git log`/`git show`
output for this entry.

## 1. Statement reviewed
There is an ineffective $`d_0`$ such that for all $`d\ge d_0`$ and $`1\le r\le d-2`$,
$`g_r(P)\ge\frac1{d!}((-1)^{d-r}\mathrm{stirl}(d+1,r+1)+(d!\mathrm{vol}P-1)N_{r,d})`$, sharp for every
volume. Odd $`g=d-r`$ is the only open case; by Tsuchiya's Prop. 2.7 it suffices to verify
his sequence condition. I opened arXiv:1501.02138v3: the definitions of $`C^d_{r,i}`$,
$`N_{r,d}`$, Conjecture 2.6, Corollary 2.5 and Proposition 2.7 are transcribed correctly, and
$`C^d_{r,i}=Q(i-d+1)`$ with $`Q(y)=[z^r]\prod_{j<d}(y+z+j)`$ — checked.

## 2. Proof read (what I re-derived)

**Reduction to a witness (PROOF.md).** With $`t`$ = first grid point above the largest zero,
the Prop. 2.7 conditions follow from: $`Q>0`$ on $`y\ge0`$ (elementary symmetric functions of
positive numbers), $`Q`$ increasing above its largest zero, witness negative with
$`|{\rm witness}|\ge`$ every positive prefix value; then prefix minimum $`=`$ prefix min of
$`-|C|`$ $`=N_{r,d}`$ — checked, including $`t\ge\lceil(d-1)/2\rceil+1`$ from interiority.

**Barrier lemma.** Re-derived $`\varphi_p(b)-1/\delta=\delta\sum a_i^2/(1+\delta a_i)`$ and
$`\varphi_p-\varphi_{p'}=\sum a_i^2/\sum a_i`$ (from $`p''/p'=\varphi+\varphi'/\varphi`$); both are
weighted means of $`a_i`$ (weights $`a_i`$, resp. $`a_i/(1+\delta a_i)`$, using
$`1/\delta=\sum a_i/(1+\delta a_i)`$), the first tilted upward — so $`\varphi_{p'}(b)\le\varphi_p(x)`$;
iteration gives maxroot $`p^{(r)}\le x-r/\varphi_p(x)`$ — OK.

**Circle comparison.** $`A_d(w-1)/A_d(w)=(w-1)/(w+d-1)`$; ratio $`\le1`$ iff
$`\mathrm{Re}\,w\ge1-d/2`$; ratio $`\le1/2`$ for $`y\in[-d/4,-d/8]`$ when $`R\le d/12`$ — OK.

**Vanishing κ.** Moments of $`T`$: $`T(1)=1`$, $`T(u)=r/L-\tau=0`$,
$`T(u^2)=r(r-1)/L^2-\tau^2=-\kappa`$ (valid for $`r=1`$) — re-derived. Weight bound
$`e^{r\cos\theta}r!/r^r\cdot d\theta/2\pi\le Ce^{-cx^2}dx`$, $`|z-\tau|\le\sqrt\kappa|x|`$, third-order
remainder with the order-1 growth of $`1/\Gamma`$ gives $`O(\kappa^{3/2})`$; Gamma-ratio error
$`O((1+\tau)^2/d)=o(\kappa)`$ as $`\kappa\ge L^{-2}`$ — OK. Root shifts: $`1/\Gamma(\varepsilon-j)=(-1)^jj!\,\varepsilon(1+\varepsilon(\gamma-H_j)+\dots)`$,
so $`f''/(2f')=\gamma-H_j`$, $`u_0=\kappa\gamma`$, $`u_1=-1+\kappa(\gamma-1)`$ — re-derived. Barrier at
$`y=1`$: $`a\le1+\tau-r/H_d=1+\kappa\gamma+o(\kappa)`$ — OK. Witness interval length $`1+\kappa/2>1`$,
interior since $`\tau\gg\kappa`$; inward samples $`O((1+\tau)/d)=o(\kappa)`$ — OK.

**Divergent κ, r/d→0.** $`(H^2/J)'=2H(HK-J^2)/J^2>0`$ (Cauchy–Schwarz); $`A\to\infty`$,
$`A/d\to0`$; $`J\sim1/A`$, $`K\sim1/(2A^2)`$, $`R\sim AH`$. Phase derivatives at $`\theta=0`$ re-derived from
$`\log(1+c(e^{i\theta}-1))`$: first $`i(RH-r)=0`$, second $`-RH+R^2J=0`$, third
$`i(-RH+3R^2J-2R^3K)=i(2r-2R^3K)`$; in $`v=H\theta`$ this is $`i(2/(HJ)-2K/J^3)\sim-iA`$ — OK. At
$`B=A+sA^{1/3}`$: first $`t`$-derivative $`\to-is`$, second $`=O(sA^{-1/3})\to0`$, third $`\to-i`$ — OK.
Limit $`\frac1{2\pi}\int e^{-i(t^3/6+st)}dt=2^{1/3}\mathrm{Ai}(2^{1/3}s)`$ — re-derived. Modulus:
$`|1+R(e^{i\theta}-1)/(B+j)|^2=1+2u_j(c-1)`$ re-derived; slope at $`c=1`$ is $`0`$ at $`s=0`$ and
$`O(A^{1/3}H^2)`$ in general; $`\sum u_j^2\asymp AH^4`$; local bound
$`\exp(CA^{-1/3}t^2-c_1A^{-1/3}t^4)=O(1)`$; far arc by the supporting line at $`c_0=\cos(\delta/H)`$:
$`f(c)\le-cA-cAH^2(c_0-c)\le-c'AH^2(1-c)`$ — OK. Integration-by-parts tails $`O(T^{-2})`$,
$`O(T^{-1})`$ for the $`s`$-derivative — OK. Barrier at $`A`$: maxroot $`\le A-r/H=A-R=y_0`$ ($`s\le0`$) —
OK. Witness/inward comparison: $`|Q(y')|/|{\rm witness}|=O(A^{1/3}(R/d)^{cA^{1/3}})\to0`$ with the
absolute angle integral $`O(A_d(B)/(R^rH))`$ — OK.

**Proportional file.** $`G(z)=(z+\frac12)\log(z+\frac12)-(z-\frac12)\log(z-\frac12)-1`$;
$`G'=L`$, $`G''=-1/D`$, $`G'''=2w/D^2`$. Saddle conditions: $`\partial_\theta\Phi(0)=i(\tau L-\rho)`$,
$`\partial^2_\theta\Phi(0)=\tau^2/D-\tau L`$, both zero iff $`\tau=DL`$, $`\rho=DL^2`$; third derivative
$`-i(2w\tau^3/D^2-3\tau^2/D+L\tau)=-2iDL^2(wL-1)=-2ib`$; $`\partial_\delta\partial_\theta\Phi(0)=-iL`$;
$`\Phi(0;\delta)\equiv0`$ — all re-derived. $`\rho'(w)=2L(wL-1)>0`$, $`\lambda'(w)=2-2wL<0`$,
$`wL>1`$, limits $`\lambda\to1/2,0`$ — OK. Airy scaling $`h=(bd)^{1/3}\theta`$ gives
$`b^{1/3}d^{1/3}A_d/E_d\to\mathrm{Ai}(s)`$ — OK. Concavity of $`\mathrm{Re}\,\Phi`$ in $`1-\cos\theta`$: the
derivative at $`0`$ is $`-\tau\int(\lambda+t)/(w+t)^2dt=-\tau(L-\tau/D)=0`$ and the second derivative
is strictly negative — re-derived. Tail: $`|\Phi'|\ge c\theta^2`$, $`|\Phi''|\le C|\theta|`$ for
$`\theta\ge Rd^{-1/3}`$; boundary and $`\int|\Phi''|/(d|\Phi'|^2)`$ are $`O(d^{-1/3}R^{-2})`$ vs the main
term $`\asymp d^{-1/3}`$; derivative version $`O(d^{-1/3}/R)`$ — OK. Far arc: upper bound
$`\sum\log|z+t_i|\le dU(z)+O(\log d)`$ (variation on far cells, sup-minus-mean on near cells),
and with one factor omitted (the omitted cell's mean is $`\ge-O(\log d)`$) — OK. Barrier at $`dw`$:
midpoint error $`O(d^{-2})`$ in $`\varphi`$, maxroot $`\le d\lambda+O(1/d)`$ — OK. Interior comparison:
$`U`$ even and increasing in $`|\mathrm{Re}z|`$ (derivative formula checked), reflection
$`\cos\theta'=|\cos\theta|`$, gap $`L(b^{1/3}/L)d^{-2/3}((1-\eta)|s_*|-|s_N|)`$ giving
$`\exp(-\Omega(d^{1/3}))`$ — OK. Witness is in the admissible half ($`0<\lambda<1/2`$) — OK.

**Upper-end file.** Expansions $`L=w^{-1}+(12w^3)^{-1}+O(w^{-5})`$, $`\eta=1/(12w^2)+O(w^{-4})`$,
$`\tau=w-1/(6w)+O(w^{-3})`$, $`\lambda=1/(6w)+O(w^{-3})`$, $`b=\eta(1+O(\eta))`$ — re-derived. Phase
identity $`G(\beta\lambda+\tau e^{i\theta})-\log\tau-i\rho\theta=i\eta\theta+\int\log(1+(\beta\lambda+t)e^{-i\theta}/\tau)dt`$
and its $`\eta`$-normalised limit $`i\theta+2\beta e^{-i\theta}-\frac12e^{-2i\theta}+O(\eta)`$ — re-derived
term by term ($`\beta\lambda/\tau\sim2\beta\eta`$, $`\frac1{24\tau^2}\sim\frac12\eta`$, cubic and quartic terms
$`O(\eta^2)`$). At $`\beta=1`$: real part $`-(1-\cos\theta)^2`$, imaginary part $`-\theta^3/3+O(\theta^5)`$ —
checked. $`s\approx2(\beta-1)g^{2/3}`$ so $`\beta-1=O(g^{-2/3})`$; large parameter $`d\eta=g`$; midpoint
error $`O(1/(d\tau^2))`$ (circle far from the interval since $`|\beta\lambda+t|/\tau<1/2`$); barrier
$`d\lambda+O(1/(dw))`$; grid mesh in $`s`$ is $`\asymp1/(wg^{1/3})\to0`$; real-direction derivative
$`\sim\cos\theta/w\sim L\cos\theta`$; far-arc loss $`e^{-\Omega(g)}`$ vs witness gap $`e^{-\Omega(g^{1/3})}`$ —
all OK.

**Regime map / compactness.** $`r/d\to\rho\in[0,1]`$; $`\rho=0`$ splits by $`\kappa\in\{0\}\cup(0,\infty)\cup\{\infty\}`$;
$`\rho=1`$ splits by $`g\to\infty`$ or a constant-$`g`$ subsequence — covers every sequence.

Not checked line by line: `supporting/analytic-tsuchiya-gamma-window.md` (compact κ; read
once, structure plausible: Gaussian-smoothed $`1/\Gamma`$ limit, heat-flow gap $`>1`$, Euler
reflection), `supporting/analytic-tsuchiya-growing-gap.md` (bounded gaps and the Hibi pairing
criterion §1). The Hibi criterion is not needed for the proportional and upper-end files
because their conclusion (absolute domination of all interior samples, negativity up to the
largest zero) already feeds Prop. 2.7 via the Reduction of PROOF.md.

## 3. Edge cases and hypotheses
$`r=1`$ in the vanishing-κ moments; $`w\to1/2`$ (edge of the proportional range) is excluded by
$`\rho\ge\varepsilon`$ and constants depend on $`\varepsilon`$ (my numerics show slow convergence
when $`d(w-\frac12)`$ is small — consistent with this dependence); $`y=0`$ excluded from
$`N_{r,d}`$; half-integer grids for even $`d`$.

## 4. Cited results
| Citation | Used for | How verified |
|---|---|---|
| Tsuchiya arXiv:1501.02138v3, Conj. 2.6, Cor. 2.5, Prop. 2.7, def. of $`C^d_{r,i}`$, $`N_{r,d}`$ | target and reduction | opened PDF; matched |
| Marcus–Spielman–Srivastava root barrier | maxroot of repeated derivatives | re-proved from the in-file lemma |
| Stirling / $`1/\Gamma`$ growth / Airy integral | asymptotics | standard |

## 5. Prior work
Not repeated.

## 6. Reproducibility
`python3 -B checks/tsuchiya_prop27_check.py 3-200` → "failures none" (0.8 s);
`EVEN=1 … 3-40` → "failures {9: [5]}" as in REPLAY.md. Independent SANITY-ONLY mpmath check
(scratch, not bundled): exact $`A_d(x)=e_{d-r}`$ of the shifted grid in integer arithmetic vs
$`\mathrm{Ai}(s)`$ from the proportional formula. $`\rho=0.75`$: at $`s\approx-1`$ the normalised value
is 0.597, 0.569, 0.558 for $`d=400,1600,3200`$ against $`\mathrm{Ai}=0.535,0.529,0.531`$ (error
shrinking roughly like $`d^{-1/3}`$); sign pattern (zero near $`a_1=-2.338`$, negative lobe, sign
change near $`a_2=-4.088`$) reproduced at $`d=3200`$; amplitudes in the negative lobe still off by
a factor $`\approx1.8`$ at $`d=3200`$, so convergence is slow there (finite-size, compatible with
the compact-$`s`$ statement). A $`d=12800`$ run was stopped unfinished (exceeded my time budget).

## 7. Changes made
None.

## 8. Open gaps and coordinator requests
None. Confidence medium: two of the four supporting files (compact-κ window and bounded gap)
were not re-derived line by line in this second read.
