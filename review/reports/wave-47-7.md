---
id: Wave 47.7
rank: 141
path: self-posed/wave-47-7-gaussian-square-no-finite-period/PROOF.md
date: 2026-12-11
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NEW-EXTENSION — Speyer's MO 165884 hope already refuted (denominator-2 triangle, any period, affine correction) by Gh0stBlock/CubeJerry, Left to Solve PR 30498 (29 Nov 2026)
replay: PASS
computation_role: SANITY-ONLY
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: The slice asymptotic h=(u²+v²)/N²+(u/v)[s(1−2r)+(s+r−1)_+−(s−r)_+]+O(1) for the square [0,1/N]² and the resulting impossibility of any residue-class polynomial (odd N≥3, any modulus, both coprimality hypotheses) are correct; the file now states the quantifiers and records that the original MO question had already been refuted on Left to Solve.
---

## 1. Statement reviewed

Odd $N\ge3$, $P_N=[0,1/N]^2$, $h(u,v)=\#((u+iv)P_N\cap\mathbb Z[i])$. For every $M\ge1$, $D\ne0$: on some residue pair mod $M$, $h$ restricted to positive primitive $(u,v)$ with $\gcd(D,u+iv)=1$ is not a polynomial. Source: Speyer, MO 165884 (12 May 2014), opened via the SE API: asks whether, for $D$-coprime primitive $(u,v)$, $h_P=(u^2+v^2)\mathrm{Area}+a u+b v+c$ with $a,b,c$ periodic mod $N$. No answers; comments (Pasechnik, Speyer, efs 2022) do not settle it. The entry is a self-posed strengthening of a question already refuted elsewhere; it says so. Statement with quantifiers added.

## 2. Correctness

Read in full. Recomputed by hand: row formulas from the side equations $x=-(B/A)y$, $x=A-(B/A)(y-B)$; middle-row excess $1-\{r-Bj/A+B^2/A\}-\{Bj/A\}$; the two fractional integrals $\int_0^B\{t\}=J/2+s^2/2$ and $\int_0^B\{r-t\}=J/2+rs-s^2/2+(s-r)_+$ (case split $s\le r$, $s>r$); the trapezoid sum identity; combining with $J=B-s$ gives the linear coefficient $(A/B)[s(1-2r)+(s+r-1)_+-(s-r)_+]$ — matches the display. Error terms: $B^2/A$ per row over $A$ rows, $O(B)$ jumps, Riemann-sum error bounded by variation $O(B)$, $O(B)$ edge rows — all $O_{v,N}(1)$. Refutation: at $r=s=1/N$ coefficient $(1-2/N)/(Nv)\neq0$ for $N\ge3$; CRT choice gives norm $\equiv1$ or $2$ modulo each prime of $\mathrm{Norm}(D)$ (2 handled since $N$ odd forces $u$ even, $v$ odd), so $\gcd(D,u+iv)=1$; $u\equiv1\bmod v$ gives primitivity; a polynomial's $u$-coefficient cannot equal $K/v$ on infinitely many $v$. Correct.

## 3. Edge cases and hypotheses

$N=2$ (and even $N$) excluded: coefficient vanishes at $r=s=1/2$, and $u\equiv v\equiv1$ would make the norm even. Closed square counted (boundary included), consistent with the script's `<=`. Only $u,v>0$, $u>v$ used — restricting the domain only strengthens the impossibility.

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| MO 165884 (Speyer 2014) | question | opened (API: body, comments) |
| Left to Solve PR 30498 (CubeJerry, 2026-11-29); Gh0stBlock refutation | prior refutation (credited, not used) | problem page lefttosolve.com/p/mo-165884 opened: Lean statement with `gaussianCoprime` and `primitive` hypotheses, credit and date match the file. GitHub not reachable from this environment: PR and Gh0stBlock file not opened |

The platform labels the problem "Known result · now refuted in Lean — This result was already proved in the mathematical literature" but gives no reference; no such reference was found (§5).

## 5. Prior work

Queries. Zenodo API (newest, 25): `Ehrhart AND Gaussian` (1, unrelated), `Ehrhart AND "Gaussian integers"` (0), `"lattice points" AND "Gaussian integer" AND dilat*` (0), `Ehrhart AND rotation AND "lattice points" AND square` (0), `Ehrhart AND Gaussian AND Speyer`, `"Gaussian integer" AND "lattice points" AND polygon`, `Ehrhart AND "quartic residue"`, `"Gaussian Ehrhart"`, `"165884"` (all 0 relevant). arXiv API (date-sorted): `abs:Ehrhart AND abs:"Gaussian integers"`, `abs:Ehrhart AND abs:"Gaussian integer"`, `abs:Ehrhart AND abs:Gaussian`, `abs:"lattice points" AND abs:"Gaussian integer" AND abs:polygon`, `abs:"lattice points" AND abs:"Gaussian integers"`, `abs:Ehrhart AND abs:rotation AND abs:dilation`, `abs:"quartic reciprocity" AND abs:"lattice points"`, `abs:"power residue" AND abs:"lattice points"` — nothing relevant. Web: "Ehrhart quasi-polynomial Gaussian integer dilation lattice points polygon" — only rational/irrational dilation literature (Linke 1006.5612 etc.), not Gaussian dilation. Classification NEW-EXTENSION of the credited Left to Solve refutation: what is added is a different polygon family (all odd-denominator squares), an explicit linear term, and impossibility for polynomials of any degree. The strengthening is modest.

## 6. Reproducibility

`python3 self-posed/wave-47-7-gaussian-square-no-finite-period/checks/check-gaussian-square-slices.py` → exit 0, 8.6 s here (baseline 29.9 s), output identical to baseline. Code read: exact `Fraction` row counts vs brute-force point counts; residual of the asymptotic checked $<2v+N+5$ on sampled $u\in[1200,1300)$. SANITY-ONLY. Command and expected output added to the file.

## 7. Changes made

- 20a139f [Wave 47.7] Add a quantified statement, prior-work and replay sections

## 8. Open gaps and coordinator requests

None mathematical. Rank 141 is generous for a strengthening of an already-refuted question; consider moving it down. If the coordinator can reach GitHub, confirm PR 30498 content (triangle, any period).
