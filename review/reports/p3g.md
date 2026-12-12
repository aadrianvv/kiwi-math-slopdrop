---
id: P3g
rank: 271
path: projects/sarkozy-sos-problem-7-1/mixed-sign-quartic-universal-clean-lift.md
date: 2026-12-11
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NO-EARLIER-MATCH — no work on the opposite-pair quartic found; scale-separation technique standard (Nathanson 2007, Hegarty 2008)
replay: PASS
computation_role: MIXED
status_change: none
math_repairs: 0
open_gaps: 0
confidence: medium
depends_on: none outside the group (uses the notions of P3e only informally)
summary: A proportionate targeted read of the eight finite-tool notes found the obstructions and the filler lemma correct and the finite certificates reproducible (both root scripts pass; an added check confirms the 58/64 certificate down to U = 211 and the bound 48 to m = 16); scope wording now says plainly that nothing here constructs an eventual constant.
---

## 1. Statement reviewed

The group consists of the notes in three README register rows: "Exact conditional 8/12 quartic increments and an obstruction to one specific increasing repair", "The specific six-label seed cannot be kept fixed…", and "Exact finite clean lifts and shared/in-band repairs". These are eight notes: universal lift, dyadic reservoir, 8/12 fillers, three-protected/32-36 fillers, 58/64 certificate, first-shadow repair, protected-site obstruction, monotone-shadow obstruction. I added a scope summary listing each result to the ranked note. In short:

- finite lift identities, with $`R_{A_0\cup V}=R_{A_0}+2rR_E`$ on a window and clean bands with multipliers $`4h`$, resp. $`\le48`$;
- exact additive fillers $`+8`$/$`+12`$ (general coprime $`a\ne b`$, $`a\ne2b`$, $`b\ne2a`$) and $`+32`$/$`+36`$ for $`(2,2,-3,-3)`$ preserving protected counts;
- two explicit finite repair certificates;
- three obstructions to specific repair strategies.

The ranking blurb ("Exact finite local constructions and limits on monotone repair. Not a construction of an infinite set with eventual constant benchmark count") is accurate. Nothing here addresses the source question beyond tools; no scope change is needed.

## 2. Correctness

**Read in full:**
- *Protected-site obstruction.* I checked the fixed-$`13`$ graph at 19: it is loopless by parity, its degrees are $`g(-7+3y)`$, and handshaking forces $`g(-4)`$ even, so $`R(7)`$ increases. $`R_E(7)=8`$ was recomputed.
- *Monotone-shadow obstruction.* $`f(0),f(1),f(2)=1,1,0`$ from preservation at $`n`$. The degree of $`Y_j`$ at $`m_\delta`$ is $`g(d_0+(\delta+j)B)`$, which I re-derived. Bipartite handshake gives $`f(\delta)+f(\delta+1)+f(\delta+2)=0`$, so the pattern is $`1,1,0`$ and $`f(18)=1`$. The source $`d_0+18B=2B-n>0`$ has the old complement $`(P_0,Y_2)`$, which I recomputed as $`14B+2n`$. OK.
- *8/12 lemma.* Sign locking via $`(a-b)(ai+bj)`$ and the proper-sublist resonance list. I recomputed that the only rational resonances of the two-plus-one and one-plus-two leading coefficients are $`t=a/b\in\{1/2,2\}`$. The tag rule $`p+p'=q`$ and the $`d(p')`$ values $`(2,2)`$ and $`(2,2,2,0)`$ also check out. OK.
- *Universal lift.* Coarse equation $`(p-q)ab+ua^2-vb^2=0`$ with $`b\mid u`$, $`a\mid v`$ and $`\max(a,b)>r`$; fine coefficient $`r\ell-k`$ vanishes only for $`k=r`$, $`\ell=1`$, which gives $`2r`$ marked slots. OK, and checked numerically on one instance.
- *First-shadow graph argument.* $`Q\cap D=\{0\}`$, $`A`$-side degree sum odd, $`D`$-side even. OK.

**Read for coherence only:**
- the dyadic bound-48 binary-partition case analysis (machine-checked for $`m\le16`$ and attained at $`h=40`$, but not re-derived for all $`m`$);
- the band-by-band monotone repair in the lift note;
- the 58/64 row-template obstruction paragraph;
- the 32/36 lemma's avoidance argument. Its certificate tables are machine-checked, and the semigroup claim $`8x+9y\supseteq\{56,57,\dots\}`$ holds (Frobenius number 55).

The exact numerical tables (58/64, three-protected) were checked only by computation, not by hand. No errors found.

## 3. Edge cases and hypotheses

- The lift needs $`\max(a,b)>r`$; for $`(2,2,-3,-3)`$, $`3>2`$.
- The 58/64 certificate is claimed for every integer $`U>210`$. The root script checks $`U=1000`$; I added $`U=211,212,500,997,5000`$, and all pass.
- The 8/12 lemma excludes $`a=b`$ and the ratio 2. For the benchmark ($`t=2/3`$) it applies.
- The monotone obstruction allows arbitrary added labels above $`\max E`$, but only for the stated six-label seed.

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| Sárközy–Sós 1997, Problem 7.1 | context | link as in P3a/P3b |
| Nathanson 2007, Hegarty 2008 | credit for scale-separation technique (added) | opened in P3d review (Hegarty); arXiv abstract (Nathanson) |
| sibling notes of the group | definitions (clean, six-label filler) | read |

## 5. Prior work

The queries are those of the P3d and P3e reports (arXiv full-text and author listings newest first, including Kiss/Sándor Oct–Dec 2026; Zenodo; web search including the exact form $`(2,2,-3,-3)`$). Nothing on the opposite-pair quartic or on parity-clean repair schedules was found. GitHub was not reachable. Classification **NO-EARLIER-MATCH**. The scale-separation technique is standard and is now credited. Given the lowest rank in the repository, I ran no further searches beyond these.

## 6. Reproducibility

- `python3 verify_finite_quartics.py`: PASS, < 0.1 s, as in the baseline. **THEOREM-CRITICAL** for the exact certificates (58/64 counts 20/44, three-protected 4/8/8 and 10/40, the 32/36 sets). Sanity only for the dyadic bound (m ≤ 10). I read the code: exact integer arithmetic, and it asserts the stated numbers, not proxies. The parity assertion at 64 tests all positive sources with a represented complement.
- `python3 verify_fillers.py`: PASS (384 placements), 0.3 s, as in the baseline. **SANITY-ONLY**; it covers small $`a,b`$, a fixed $`E`$ and targets below 55.
- Added `checks/p3g_finite_quartics_check.py` (SANITY-ONLY): PASS, < 0.1 s. It checks the 58/64 certificate at the boundary $`U=211`$, the dyadic shape and bound for $`m\le16`$, the protected-site example, the first-shadow block with its in-band repair, and one instance of the lift identity.
- Added `checks/REPLAY-P3g.md` with roles, commands, expected output and hashes. Overall computation role: MIXED. Replay: PASS (the existing scripts pass as shipped).

## 7. Changes made

- `5291255` [P3g] Add replay documentation and a sanity check for the finite quartic tools
- `cd68938` [P3g] Add scope statement and prior-work credit to the finite quartic tools
- (this report) [P3g] Add review report

## 8. Open gaps and coordinator requests

No open gaps.
- `review/computation-roles.tsv`: P3g should be marked 🖥️ (the exact certificates depend on `verify_finite_quartics.py`); P3d, P3e and P3f are ⚙️ (sanity checks only).
- The project README line 4 could list all campaign replays (`checks/REPLAY-P3a.md` … `REPLAY-P3g.md`).
- Rank 271 (lowest) is appropriate: finite tools and counterexamples to repair strategies.
