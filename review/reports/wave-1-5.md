---
id: Wave 1.5
rank: 52
path: partials/wave-1-5-wilf-quartic-bound-draft/PROOF.md
date: 2026-12-11
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NEW-EXTENSION — removes the arithmetic hypothesis of Chatterjee–Mandal–Mohan 2026 Thm 1.3 / Moscariello–Sammartano 2014
replay: NONE-NEEDED
computation_role: NONE
status_change: none
math_repairs: 0
open_gaps: 0
confidence: medium
depends_on: Eliahou 2020 (e ≥ m/3) for ρ ≤ 3
summary: The subgroup-chain reserve argument correctly proves Wilf's inequality for ρ=⌈m/e⌉≥4 and m≥12ρ⁴ without arithmetic hypotheses (and the supporting note proves e≥m/4, m≥414); credit was updated for two December-2026 preprints and a garbled Eliahou citation.
---

## 1. Statement reviewed

For every numerical semigroup with multiplicity $m$, embedding dimension $e$, conductor $c$,
$n=|S\cap[0,c)|$ and $\rho=\lceil m/e\rceil$: if $\rho\ge4$ and $m\ge12\rho^4$ then $en\ge c$.
Corollary: Wilf holds when $e\ge Cm^{3/4}$ (I made $C=5/2$ explicit). Supporting note
(05-wilf-quarter-density-preliminary-proof.md, part of the catalog scope line): $en\ge c$ when
$m\ge414$ and $e\ge m/4$. Source: Wilf, AMM 85 (1978) 562–565 (DOI resolved via Crossref; the question
$en\ge c$ is the standard formulation). The entry is a partial result on Wilf's question; the header
and catalog say so.

## 2. Correctness

Read in full: the whole PROOF.md and the quarter-density note. Read for coherence only: the
supporting high-type separation family (a scope illustration, not used by any theorem) and the
internal audit note.

- Counting: residue with Apéry value $w$ contributes $\lfloor (W-w)/m\rfloor$; $c=W-m+1\le mq$;
  $n\ge\rho q\Rightarrow en\ge mq\ge c$; first $\rho$ residues give $\ge\rho q-(\rho-1)-\Phi$. OK.
- Coset lemma: composites with a positive $H_{i-1}$-summand are non-minimal in their $H_{i-1}$-coset,
  so $\ge m/h_i-e$ composites have both summands $\ge b_i$. OK. Chain
  $m/h_i-e>m(\rho-1-h_i)/(h_i(\rho-1))\ge12\rho^4(\rho-2)/(h_i^2(\rho-1))>8\rho^4/h_i^2>\binom{Y_i}2$:
  uses $e<m/(\rho-1)$, concavity of $h(\rho-1-h)$ on $[1,\rho-2]$, $Y_i\le4\rho^2/h_i$ (needs $h_i\le\rho$),
  $12(\rho-2)/(\rho-1)\ge8\iff\rho\ge4$. Rechecked. Pair-count ⇒ $W\ge w_{Y_i}+b_i$ ⇒ $w_l$ ($\rho\le l\le Y_i$)
  contributes $\ge f_i$; incremental (telescoping) assignment of $\Delta_i$ is valid. OK.
- Radix case ($h_j\le\rho-2$): mixed-radix uniqueness; $d_j\ge\lceil\rho/h_j\rceil$; digit-cap sum
  $\le(h_j/h_i-1)+(\lceil\rho/h_j\rceil-1)\le\rho/h_i$ (equivalent to $h_j\le\rho$); $L_i\le\rho^2/h_i$;
  $\Phi\le\sum_i C_i(f_i+1)=\sum_k L_k\Delta_k+L_1$ by Abel summation; at $i=1$:
  $\rho^2+\rho-1\le2\rho^2\Delta_1$. OK.
- Critical case $h_j=\rho-1=k\ge3$ (forces $j\ge2$): $W\ge2b$, $\lfloor b/m\rfloor\le\lfloor q/2\rfloor$; BFS layer
  argument (a stalled layer is closed under all generator translations, hence the whole subgroup); 2k
  residues contribute $\ge2kq-k\lfloor q/2\rfloor-k(k-1)(f+1)-k$ by my own recount (the file's $-2k$ is a
  weaker valid bound) $\ge\tfrac32kq-2k^2f$ (uses $f\ge1$); first subcase threshold OK. Second subcase:
  $\lfloor b/m\rfloor<Df$, $L_i\le k^2/h_i$, $h_i\le k/2$ for $i<j$; inequalities $k^2+k^3/(k-2)\le3(k+1)^2$
  and $2k^2+2k^2/(k-2)+k\le3(k+1)^2$ checked at $k=3,4$ and asymptotically. OK.
- Quarter-density note: order $\ge4$, $=2$, $=3$ cases recomputed ($140>105$, $55$ pairs, $276=\binom{24}2$,
  $6q-3\lfloor q/2\rfloor-6f-9\ge4q$ for $q\ge12f+18$, $4q+12f-12\ge4q$). OK.

No error found. Confidence medium only because this is a single targeted read of an intricate,
never-refereed argument with no Lean or computational cross-check.

## 3. Edge cases and hypotheses

$\rho\ge4$ is used exactly in $12(\rho-2)/(\rho-1)\ge8$; $k\ge3$ in the critical case. $f_1\ge1$ always
($w_1>m$). $Y_i\le m-1$ is justified. $j\ge2$ in the critical case since $h_1=1<\rho-1$. Order of $a_2$
mod $m$ is $\ge2$ in the quarter note. Nothing depends on $m\mid c$.

## 4. Cited results

| Citation | Used for | Verified |
|---|---|---|
| Eliahou, EJC 27(2) (2020) P2.15, arXiv:1909.03699 | $\rho\le3$ | abstract read; DOI via Crossref |
| Chatterjee–Mandal–Mohan arXiv:2612.02495 Thms 1.1, 1.3, 1.4, Rem. 1.5–1.6 | scope comparison | opened and read (pp. 1–8) |
| Moscariello–Sammartano arXiv:1408.5331 | scope comparison | abstract + CMM restatement |
| Svoray arXiv:2612.15621 Thms A, B | scope comparison | opened and read (pp. 1–4) |
| Eliahou IMNS 2024 abstract | quarter-density credit | opened and read |
| Eliahou hal-04234167v4 (cited in supporting note) | same | could not access (bot wall) |
| Marashdeh arXiv:2608.12531 (supporting note) | type criterion | abstract read |

## 5. Prior work

Queries: arXiv API `abs:Wilf AND abs:numerical AND abs:semigroup` sorted by date (all 51 titles
screened, abstracts read for 2612.15621, 2612.02495, 2608.12531, 2609.32078, 2502.17989, 2208.14090,
1909.03699); web search "Eliahou Wilf's conjecture m/4 divsets conductor"; Crossref for Wilf 1978 and
Eliahou 2020. Closest: CMM 2612.02495 (same counting frame; explicitly leave the arithmetic-free
threshold open, "a criterion rather than a threshold") and Svoray 2612.15621 (finiteness with an
absolute but astronomically large bound, posted two days ago). Neither contains the explicit
arithmetic-free threshold, so NEW-EXTENSION of CMM Thm 1.3 / Moscariello–Sammartano. Fixed: the credit
line's "Eliahou (2024, e >= m/4 when m/c)" — the announcement is for $m\mid c$; added CMM and Svoray.
GitHub search not reachable from this environment.

## 6. Reproducibility

Pure proof; no bundled or needed computation.

## 7. Changes made

- 540d1cb [Wave 1.5] Add statement, prior-work section and corrected credit line

## 8. Open gaps and coordinator requests

No gaps. `catalog.tsv` row Wave 1.5, credit column, replace with:
"Extends Moscariello–Sammartano (2014) and Chatterjee–Mandal–Mohan (2026, Thm 1.3, m ≳ ρ⁴/2 under m/gcd(m,a₂) ≥ ρ) by removing the arithmetic hypothesis at threshold m ≥ 12ρ⁴; the quarter-density note extends Eliahou's 2024 announcement (e ≥ m/4 when m | c) to all c for m ≥ 414. Svoray (arXiv:2612.15621) bounds counterexamples by an absolute but astronomically large m, not covering this range."
Rank 52 looks reasonable; note that Svoray's finiteness theorem (if it survives review) lowers the
relative interest of all fixed-ρ thresholds, which might justify a modest downward move later.
