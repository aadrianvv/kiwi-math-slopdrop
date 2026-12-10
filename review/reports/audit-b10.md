---
id: Audit B10
rank: 27
path: partials/audit-b10-tsuchiya-ehrhart-simultaneous-asymptotic/PROOF.md
read: first
date: 2026-12-10
verdict: VERIFIED
scope_change: none
prior_work: NEW-EXTENSION — Tsuchiya Eur. J. Combin. 51 (2016) Cor 2.5/Prop 2.7 (even gaps, r∈{1,2,3,d−3,d−2}, d≤1000 by computer)
replay: ADDED-PASS
computation_role: SANITY-ONLY
status_change: ⬜→⚙️
math_repairs: 0
open_gaps: 0
confidence: medium
depends_on: none (external: Tsuchiya Prop 2.7 / Lemma 1.1; Hibi's inequalities; real-rooted derivative root barrier)
summary: The eventual theorem (an ineffective d_0 with Tsuchiya's Conjecture 2.6 for all d≥d_0 and all r) is supported by a complete regime decomposition whose six asymptotic analyses I checked, two of them (proportional and upper-end Airy tails) at the level of constants and structure rather than every inequality; the finite bridge 1000<d<d_0 remains open as already stated.
---

## 1. Statement reviewed

Tsuchiya (arXiv:1501.02138v3, Eur. J. Combin. 51 (2016)), Conjecture 2.6 (p. 10): for $`d\ge3`$,
$`1\le r\le d-2`$ and every lattice $`d`$-polytope,
$`g_r(P)\ge\frac1{d!}\bigl((-1)^{d-r}\mathrm{stirl}(d+1,r+1)+(d!\mathrm{vol}P-1)N_{r,d}\bigr)`$, sharp for
every volume. Claimed: there is (ineffective) $`d_0`$ such that this holds for every $`d\ge d_0`$ and
every $`r`$. Even $`d-r`$ and $`r\in\{1,2,3,d-3,d-2\}`$ are Tsuchiya's (Cor. 2.5); odd gaps follow from
his Prop. 2.7 condition (checked by him for $`d\le1000`$). The entry is a partial result and says so;
the header scope is now precise.

## 2. Proof read

- **Reduction** (main file) to Prop. 2.7 via a negative interior witness: checked against the
  exact wording of Prop. 2.7; I added the missing details ($`Q>0`$ on $`y\ge0`$ so the
  monotone tail starts at $`t\le d-1`$; why prefix minimum $`=N_{r,d}=`$ min of $`-|Q|`$). OK.
- **Barrier lemma** ($`\varphi_{p'}(x-1/\varphi_p(x))\le\varphi_p(x)`$, iterate): weighted-mean
  comparison checked. OK.
- **Circle comparison** of $`|A_d(w-1)/A_d(w)|`$: checked the three step classes. OK.
- **Vanishing κ:** Gamma-ratio normalisation, centered moments $`1,0,-\kappa`$, $`O(\kappa^{3/2})`$
  Taylor remainder, $`o(\kappa)`$ Gamma error, limit $`f-\kappa f''/2`$, roots $`u_0=\kappa\gamma`$,
  $`u_1=-1+\kappa(\gamma-1)`$ from $`f''/(2f')(-j)=\gamma-H_j`$, witness of size $`\ge c\kappa`$ vs
  $`O((1+\tau)/d)`$ inward samples. OK.
- **Divergent κ, r/d→0:** definition of $`A`$ by $`r=H^2/J`$ (monotonicity via $`HK\ge J^2`$),
  asymptotics $`J\sim1/A`$, $`K\sim1/(2A^2)`$, $`R\sim AH`$; vanishing first two derivatives at
  $`s=0`$; third derivative $`\to-iA`$ in $`v`$; limit $`2^{1/3}\mathrm{Ai}(2^{1/3}s)`$ (I rederived the
  factor from $`t^3/6+st`$). Concavity-in-$`\cos\theta`$ bound for the modulus, far-arc Gaussian,
  integration by parts on intermediate arcs. OK at the level of each displayed estimate.
- **Gamma window** (supporting): normalisation and the heat-flow/sign-gap argument for compact
  positive κ. OK.
- **Growing gap** (supporting): Hermite expansion, items (1), (3)–(5), monotonicity of
  $`He^2+He'^2/g`$ at fixed $`g`$; Hibi pairing criterion §1. OK.
- **Proportional Airy** (supporting): I verified $`\Phi'(0)=\Phi''(0)=0`$ from $`\tau L=\rho`$,
  $`\tau/D=L`$; $`\Phi'''(0)=-2ib`$ with $`b=\rho(wL-1)`$; the $`-iL\delta\theta`$ term; the Airy
  scaling $`s=Ld^{2/3}\delta/b^{1/3}`$; the barrier $`\xi\le d\lambda+O(1/d)`$; log-affine concavity in
  $`1-\cos\theta`$; the reflection/monotonicity comparison giving an $`\exp(-\Omega(d^{1/3}))`$ gap.
  The integration-by-parts tail bounds and the $`\sum\log|z+t_i|\le dU(z)+O(\log d)`$ estimate were
  checked for plausibility, not line by line.
- **Upper-end Airy** (supporting): verified $`\eta=1/(12w^2)`$, $`\tau=w-1/(6w)`$, $`\lambda=1/(6w)`$,
  $`b\sim\eta`$, the normalized phase $`i\theta+2\beta e^{-i\theta}-\frac12e^{-2i\theta}+O(\eta)`$,
  $`\mathrm{Re}=-(1-\cos\theta)^2`$, cubic coefficient $`-i/3`$, midpoint error $`O(1/(d\tau^2))`$, Airy
  scale $`\approx wg^{1/3}\to\infty`$, and the subsequence argument. Tails as above.
- **Combination:** every sequence $`d\to\infty`$ with odd gaps has a subsequence in one of the six
  regimes (regime map now in the file); a counterexample sequence is impossible. OK.

## 3. Edge cases and hypotheses

- Bounded $`r`$ (including $`r=1`$) is inside "vanishing κ"; bounded odd $`g\ge3`$ inside the
  growing-gap window; $`g=1`$ is outside the conjecture ($`r\le d-2`$).
- Witness must be interior ($`i\le d-2`$) and inside the sample range in each regime: checked in
  each file ($`\lambda<1/2`$ bounded away in the proportional range, $`d\lambda\sim\sqrt{dg/3}`$ at the
  upper end, $`a_s\le O(\kappa)\ll\tau`$ for vanishing κ, $`R\gg A`$ for divergent κ).
- Ineffectiveness: no $`d_0`$; the file says so.

## 4. Cited results

| Citation | Used for | Verification |
|---|---|---|
| Tsuchiya arXiv:1501.02138v3 Conj 2.6, Cor 2.5, Prop 2.7, Lemma 1.1 | target, reduction, sharpness | opened and read |
| Tsuchiya, Eur. J. Combin. 51 (2016) | publication data | search snippet only |
| Henk–Tagami, Eur. J. Combin. 30 (2009), arXiv:0710.2665 | original bound (credit) | abstract only |
| Hibi's inequalities | pairing criterion (supporting) | standard; argument in growing-gap §1 read |
| MSS root barrier | largest root of derivatives | proved in the main file; proof checked |
| Stirling, Airy integral | asymptotics | standard |

## 5. Prior work

Queries: web searches for Tsuchiya Conjecture 2.6 and for "Best possible lower bounds on the
coefficients of Ehrhart polynomials" and citing work; arXiv API abstract query
`Ehrhart AND "lower bound" AND coefficients` (7 hits: Henk–Tagami, Tsuchiya, and unrelated
papers). No resolution of the conjecture beyond Tsuchiya's cases found. Classification
`NEW-EXTENSION`: extends Tsuchiya's proved cases to all indices for large $`d`$; credited in the new
"Prior work and what is new" section. (The supporting files' remark on bulk zero distributions
of repeated derivatives is credited there to the cited Constr. Approx. paper; I did not open it.)

## 6. Reproducibility

Proof is computation-free. Added `checks/tsuchiya_prop27_check.py` (`SANITY-ONLY`, stdlib, exact
integers): Prop. 2.7 condition holds for all odd gaps at $`3\le d\le500`$ (18 s) and
$`d\in\{1001,1201,1500,2000\}`$ (16 s); the even-gap negative control fails at $`d=9,r=5`$, so the
checker is not vacuous. `checks/REPLAY.md` has commands and outputs. Status ⬜→⚙️.

## 7. Changes made

- `d9eeaa0` [Audit B10] Add statement, regime map, reduction detail and prior work
- `b5619fb` [Audit B10] Make the scope and credit line precise
- `bd806b6` [Audit B10] Add sanity-only exact Prop 2.7 check and replay instructions
- (this commit) [Audit B10] Add first-read review report (adds the campaign header line)

## 8. Open gaps and coordinator requests

No new gaps; the already-declared open part (explicit $`d_0`$, the range $`1000<d<d_0`$, full
conjecture) remains. Recommend that the second read concentrate on the intermediate-arc
integration-by-parts tails and the finite-product/potential $`O(\log d)`$ bound in the two Airy
supporting files.

Shared-file requests:

- `catalog.tsv`, Audit B10, `credit_and_scope_notes` → `Tsuchiya (2016) proves r∈{1,2,3,d−3,d−2} and all even d−r, gives the sufficient condition of Prop. 2.7 and checks it by computer for d≤1000; retained scope: an ineffective d_0 such that Conj. 2.6 holds for all d≥d_0 and all r (the range 1000<d<d_0 and the full conjecture remain open).`
- `catalog.tsv`, Audit B10: `status` ⬜ → ⚙️, `has_checks` — → ⚙️; `RANKING.md` row 27: ⬜ → ⚙️.
