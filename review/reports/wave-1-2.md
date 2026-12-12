---
id: Wave 1.2
rank: 103
path: results/number-theory-and-additive/wave-1-2-ouyang-logarithmic-missing-sums/PROOF.md
date: 2026-12-11
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NO-EARLIER-MATCH — answers both alternatives of Ouyang (Mathematika 2025) §5; Lev 2000 Sidon bound √p
replay: NONE-NEEDED
computation_role: NONE
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: The 9-adic matching gadget gives log_9 p − O(1) missing sums with |A|>p/2, and the Lev-rectangle plus Pollard argument gives |F| ≤ (4p)^{1/3}+O(1) (any finite group: (360N)^{1/3}); both checked in full, the construction also by a scratch computation; the proof file gained a statement covering both bounds and a prior-work section.
---

## 1. Statement reviewed

Setting of Ouyang, *On restricted sumsets with bounded degree relations*, Mathematika 71(4) (2025)
e70045 (arXiv:2503.09121v3; DOI checked via Crossref): $A+_RB=\{a+b:(a,b)\notin R\}$, $R$ a matching,
$F=\mathbf F_p\setminus(A+_RB)$, $|A|+|B|>p$. §5 (opened, quoted verbatim in the proof file): "Any
construction achieving $|F|=\omega(1)$, or any improvement proving $|F|=o(\sqrt p)$, would be of
interest." Claims: (1) $A=B$, $|A|>p/2$, symmetric matching, $|F|\ge\log_9p-O(1)$; (2) $k=|F|\ge8\Rightarrow
p\ge k(k(k-1)+2)/4+(k-1)\delta$, hence $|F|\le(4p)^{1/3}+O(1)$; (2') in any finite group of order $N$,
$|F|\le(360N)^{1/3}$. The ranked claim is (1)+(2); the proof file only stated (1), now fixed.
Also checked: Remark 4.2 / Lemma 4.1 (private translates of a palette, density > 1/2), which the
gadget supplies for palettes of size $2k+1$.

## 2. Correctness

All three arguments read in full.
- **Gadget.** Recomputed the colour table (residues $y\equiv1,2,5,8$ reach $4,3,6,0$ via colours
  $3,1,1,1$; the other low colour lands on $2,5,8,2$; from residue 7 the low colours reach $8,1$);
  multiples of 9 preserve residues mod 9 and act only on the fibre $7+9\mathbf Z_m$. Perfect matching
  and $|P'|=|Q'|=(9m+1)/2$. OK.
- **Lift.** $2L\le p-M-1$ excludes $s\pm p$ from $[-2L,2L]$; same-sign sums exceed $M$; opposite-sign
  sums hitting $S_k$ are exactly $x-y=s$; one residue mate and one colour (colours distinct mod $m$)
  give degree $\le1$, so the symmetric deletion is a matching; size bound
  $|A|\ge p/2+p/(2m)-(2m+4)>p/2$ for $m\le\sqrt p/10$. OK.
- **Cube-root bound (02c).** $|U|=n-\delta$, $|(C+s)\triangle U|=2e_s-\delta$, $\beta(s-t)\le e_s+e_t-\delta$,
  $\sum e_s\le n$, $e_s\ge\delta$; Sidon property from Lev's no-rectangle argument (checked against
  Lev's proof of Theorem 3); Pollard at threshold $n-u$ gives $\sum_{d\in D}\beta(d)\ge um-u^2$;
  $n\le2p/3$; the capped case forces $m\le8(k-1)$; $\lfloor m^2/4\rfloor=k(k-1)(k(k-1)+2)/4$ since $m$ is
  odd. Final inequality re-derived. OK.
- **Finite groups (02d).** $g_0\ge4k/5$, $|D|=g_0(g_0-1)+1\ge k^2/4$ (discriminant check redone),
  shortest-path packing $\ell<3N/|D|$, average boundary $\ge n/3$, subgroup descent with a coset of
  excess $>|H|$, and $(4/5)^3\cdot2>1$. OK.
- **Scratch check (not shipped).** Python: for $k\le4$ the iterated gadget is a perfect matching with
  $|S_k|=2k+1$, $\max S_k=m/3$; prime lift at $p=2003,k=1$: $|A|=1107>p/2$, $R$ a symmetric matching,
  missing set exactly $\{0,1,3\}$; at $p=4999,k=2$ (where $m>\sqrt p/10$, so $|A|=2488<p/2$ as the size
  condition predicts) missing set exactly $\{0,1,3,9,27\}$.

## 3. Edge cases and hypotheses

$k\ge1$ needs $p$ large ($\sqrt p/10\ge9$). The upper bound needs $k\ge8$ (stated) and $\delta>0$.
The density excess of the construction tends to 0, consistent with Ouyang's Theorem 1.14 (a fixed
excess bounds $|F|$); the file says so.

## 4. Cited results

| Citation | Used for | Verified |
|---|---|---|
| Ouyang, Mathematika 71 e70045 / arXiv:2503.09121v3, Def. 1.1, Lemma 4.1, Rem. 4.2, Thm 1.14, §5 | question, conventions | opened and read |
| Lev, EJC 7 (2000) R4, proof of Theorem 3 | no-rectangle / Sidon | opened and read |
| Pollard, J. London Math. Soc. (2) 8 (1974) 460–462 | truncated representation inequality | DOI via Crossref; statement standard |

## 5. Prior work

Queries (arXiv API): `abs:"restricted sumset"` (by date, 2024–2026 titles screened), `all:Ouyang AND
abs:sumset`, `abs:Lev AND abs:matching AND abs:sumset`; web search "restricted sumset matching
|A|+|B|>p missing sums Sidon set Lev bound improvement Ouyang bounded degree relations". Nothing on
§5 besides the source. NO-EARLIER-MATCH. GitHub not reachable from this environment.

## 6. Reproducibility

Pure proofs; no bundled code. The independent audit note mentions a "replay through k=6" that is not
bundled; it is not needed by the proof.

## 7. Changes made

- ed18529 [Wave 1.2] Add statement covering both bounds and a prior-work section
- 259a046 [Wave 1.2] Fix math markup in the prior-work section

## 8. Open gaps and coordinator requests

None. Credit column in `catalog.tsv` is accurate; optionally append "(Lev 2000, EJC 7 R4, Thm 3; Pollard 1974)" after "Sidon/Pollard antecedents credited". Rank 103 looks low for an entry that answers both alternatives of a published question with short, complete proofs (an exponent improvement √p → p^{1/3} and the first unbounded construction); suggest considering a move up.
