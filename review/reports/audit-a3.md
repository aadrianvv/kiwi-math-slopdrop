---
id: Audit A3
rank: 1672
path: results/algebra-and-coding/audit-a3-monic-padic-root-stabilization/PROOF.md
read: first
date: 2026-12-10
verdict: VERIFIED
correctness_basis: Lean
scope_change: none
prior_work: NO-EARLIER-MATCH — the recurrence, saturation and p>=d case are the MO 515610 asker's; no earlier proof of the exact onset found
replay: formalization/replays/check-audit-a3-cold.sh — strict 16-module cold replay, 32 allowed-axiom reports
computation_role: MIXED for the original written proof; SANITY-ONLY for the Lean closure
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: The induction proving M_d(k+d)=p^(d-1)M_d(k) iff k>=v_p((d-1)!) is correct; its finite bridge (29 binary triples, 4 by exact ratio) replays, and an independent brute-force/recurrence sweep agrees.
---

## 1. Statement reviewed

For every prime $p$, $d\ge1$, $k\ge0$: $M_d(k+d)=p^{d-1}M_d(k)$ iff $k\ge\kappa_d=v_p((d-1)!)$,
where $M_d(k)$ is the maximum number of roots mod $p^k$ of a monic degree-$d$ integer
polynomial. This is exactly the conjecture of MO 515610 (Question 2, "Can the conjecture be
proved?"; question body read via the SE API: score 0, no answers, one close vote, AI-use
disclosure). Questions 1 and 3 are not addressed. Equivalent form: $m_d(k+d)=m_d(k)/p$ with
$m_d(t)=M_d(t)/p^t$.

## 2. Proof read

- Monotonicity of $m_d$ in $t$: OK.
- Split reduction: verified the ultrametric argument (choose $a_i\in\mathbb Z_p$ closest to
  $\alpha_i$; then $v(x-a_i)\ge v(x-\alpha_i)$ for all $x\in\mathbb Z_p$); added the
  existence of a closest point. OK.
- Residue-class recurrence: OK (also the asker's; brute-force confirmed in 36 cases).
- Saturation $m_d(t)=1\iff t\le v_p(d!)$: falling factorial / $d$-th difference. OK.
- Consecutive-block bound ($t>v_p((L-1)!)\Rightarrow m_d(t)\le d/L$): averaging over
  translates gives a block of $L$ integers with $d+1$ good points; Lagrange formula for the
  leading coefficient $1=\sum f(x_i)/\prod_{j\ne i}(x_i-x_j)$; the denominator divides
  $i!(L-1-i)!$ which divides $(L-1)!$; all terms divisible by $p$. OK.
- Translated-product bound $m_{e+q}(k)\ge A+(1-A)m_q(k)$: Fubini over a uniform translate.
  OK.
- Induction step: one-part split gives $\ge$; Case 1 (all parts $a$ with
  $k+d-2a\ge\kappa_a$): rescaled optimal sets in distinct residue classes, precision
  $k+d-a\ge k$; OK. Only a part $e>d/2$ can fail; remaining parts bounded by
  $p\,m_q(k+d)=m_q(k+e)$ (recurrence for degree $q$ at $t=k+d$ plus period, $k+e\ge\kappa_q$).
  $A=m_e(k+q)\le e/d$ by the block bound with $L=d$ ($k+q>\kappa_d$). Reduction to (∗)
  $m_q(k+e)/m_q(k)\le q/d$. OK.
- $p^{-j}$ bound with $j=\lfloor e/q\rfloor$: settles $p\ge3$ and $e\ge2q$. OK.
- Binary exceptional range: recomputed $\kappa_d=3q-b-1-S$, $\kappa_e+e-q=3q-2b-1-s(e-1)$,
  $b\le S-2$, $r\le\kappa_q+q$ (needs $s(q-1)\le s(e-1)+b-1$; derivation added),
  $r-b\ge2q-3S+3$; for $q\ge64$, $S\le9+h$ and $q/2\ge3(9+h)$ give $r-b\ge\lceil3q/2\rceil$;
  periods give ratio $m_q(r-b)/(4m_q(r))\le(2/3)/(4\cdot\frac12)=1/3<q/(3q-b)$. OK.
- $q<64$: 29 triples; 25 satisfy the three conditions; four direct ratios
  ($5/16$, $3/10$, $35/138$, $23/86$) recomputed independently. OK.
- Necessity for $k<\kappa_d$: the $(d-1,1)$ split gives $>1/p$. OK.

No error found.

## 3. Edge cases and hypotheses

$d=1$ ($\kappa=0$), $d=2$ (always periodic), $p\ge d$ ($\kappa=0$), $k=0$, $k=\kappa_d-1$;
all covered by the sweep (3640 $(p,d,k)$ cases, $p\in\{2,3,5,7\}$, $d\le24$). Splits into
more than $p$ parts are excluded by the recurrence (at most $p$ residue classes), which the
asker flagged as the difficulty; the proof's Case 1/Case 2 analysis covers all $\le p$-part
splits.

## 4. Cited results

| Citation | Use | Verified |
|---|---|---|
| MO 515610 (question body) | statement, recurrence, saturation (all reproved inline) | opened via SE API |
| Bhargava, Amer. Math. Monthly 107 (2000) | classical fixed-divisor fact (context) | not opened; fact proved inline |
| Stewart; Schmidt–Stewart; Konyagin; Huxley; Dearden–Metzger 1997; Maulik 2001 | context (different questions) | not opened; first four from memory, last two named by the asker |

## 5. Prior work

Queries: OEIS for the three rows of data in the question (no match); arXiv
`abs:"modulo prime powers" AND abs:roots AND abs:maximum`, `abs:"maximal number of roots"
AND abs:"prime power"`, `abs:"number of roots" AND abs:"p-orderings"`, `abs:"roots" AND
abs:"modulo p^k" AND abs:monic`, `abs:"root sets" AND abs:"prime power"`; MathOverflow and
MSE searches ("roots modulo prime power", "maximum number of solutions congruence", etc.);
web search "maximum number of roots of a monic polynomial modulo prime power p^k degree d".
Nothing determines $M_d(k)$ or the onset. Classification NO-EARLIER-MATCH; the entry
correctly attributes the recurrence, split reduction, saturation and $p\ge d$ case to the
asker and notes the weak status of the source.

## 6. Reproducibility

MIXED. `verify-monic-sharp-onset.py` is THEOREM-CRITICAL: read in full; it enumerates
exactly the exceptional range ($q<64$, $q<e<2q$, $\kappa_d\le k<\kappa_e+e-q$), asserts the
count 29, tests the three conditions exactly as used in the proof, and computes the four
remaining ratios from the exact binary recurrence with `Fraction` (no floating point, no
hard-coded ratios). Ran: PASS, <1 s. Added `sanity_bruteforce_and_sweep.py` (independent,
general $p$, knapsack over $\le p$ parts): brute force vs recurrence in 36 cases, the iff in
3640 cases, recount of the triples; ~2 s. `checks/REPLAY.md` added.

## 7. Changes made

- 05c40b3 [Audit A3] Add precise statement, notation and omitted proof details
- 5c374c0 [Audit A3] Add prior-work section and campaign header
- 060aeae [Audit A3] Add replay instructions and an independent brute-force sweep

## 8. Open gaps and coordinator requests

None.

## Ranked-closure campaign audit (2026-12-25)

Audited the actual Lean maximum: `rootsMod` contains residues in `range (p^k)` with divisibility of the integer evaluation, and `maxRoots_attained` plus `rootCount_le_maxRoots` prove that `maxRoots` is the genuine maximum over monic integer polynomials of the prescribed degree. Added `audit_a3_ranked_closure` for the complete prime/positive-degree/all-precision iff.

The first strict replay passed, but review found that the large `smallCheck_all` certificate used plain `by decide`. It was changed to `decide +kernel`, and the entire replay was rerun from empty local oleans with fresh hashes. The final 16-module replay exited zero with 32 reports using only `propext`, `Classical.choice`, and `Quot.sound`.

The Python finite bridge described in the original review was theorem-critical for that written proof, but it is **not** a premise of the Lean closure: the residual enumeration, recurrence table, and four exceptional ratios are all kernel-checked locally. See `formalization/AUDIT-A3-SCOPE.md`.
