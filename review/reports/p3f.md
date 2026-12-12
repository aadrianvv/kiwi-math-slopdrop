---
id: P3f
rank: 207
path: projects/sarkozy-sos-problem-7-1/mixed-sign-composite-graded-fillers.md
date: 2026-12-11
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NO-EARLIER-MATCH — closest Hegarty 2008 (greedy method), 04-ordered-divisibility (C_0), Rué–Spiegel parity; Frobenius lifting standard
replay: ADDED-PASS
computation_role: SANITY-ONLY
status_change: none
math_repairs: 0
open_gaps: 0
confidence: medium
depends_on: P3b (04-ordered-divisibility.md: C_0; 01: primitive pure-profile gcd); P3d (05-signed-families.md safe block)
summary: The universal fixed-target carry congruence, the one-positive repair theorem (used by P3c for (−1,−1,−2,2)) and the sharpness of C_0 = Pt for the explicit composite families were checked at their likeliest failure points and by an added replay (the note's own grouped-count checks were never bundled); the "full occupancy" sentence is now labelled a remark about method.
---

## 1. Statement reviewed

The group consists of four notes. Three are in the README register row "Explicit composite eventual divisors…": `mixed-sign-composite-graded-fillers.md`, `universal-carry-certificate.md` and `composite-scheduling.md`. The fourth, `mixed-sign-prime-carries.md`, is not in the README register. It is attributed to P3f by P3c's dependency note and by the ranking title ("prime-carry congruences"). I reviewed it here because P3c relies on it.

Conventions: indexed lists, ordered counts, $`A\subseteq\mathbb Z_{>0}`$ infinite, $`C_0`$ as in 04.

1. **Universal congruence.** For a primitive mixed-sign list, prime $`p`$, $`e\ge1`$, $`n>0`$: $`p^e\mid r_A(n)`$ for every finite $`A`$ iff $`d_{p,e}\nmid n`$, where $`d_{p,e}`$ is the gcd after carrying modulo $`p^e`$.
2. **One positive coefficient.** Let the list have one positive coefficient $`b`$, with $`L>b`$, $`C_0=p`$ prime and $`(g-1)(S-B)<\min K_i`$ for the mod-$`p`$ terminal list. Then the eventual constants include every sufficiently large multiple of $`p`$ and are all multiples of $`p`$.
3. **Composite families.** The family is $`(PtB_i;\ (-a)^{[Pt]};\ (-aP)^{[(p-1)t]})`$ with $`P=p^e`$, $`a=P-1`$, $`B=P-p-1`$, $`1<t<p`$, $`\gcd(t,a)=1`$; the note gives two generalisations for arbitrary $`t`$ coprime to $`p`$. For each, every sufficiently large multiple of $`C_0=Pt`$ is realized at every $`n\ge1`$, and only multiples of $`Pt`$ occur.

The theorem's third sentence ("the full occupancy criterion has a same-rank positive feedback loop") refers to a criterion that is not defined anywhere in the repository. I did not treat it as a theorem. The note now says it is a remark about method and states the concrete fact actually proved: a pure profile with increment of $`p`$-valuation $`t<e`$ whose strict placement admits a base-increasing exchange. This is a clarification, not a narrowing; the representation-count claims are unchanged.

Relation to the source: these are sharp large-constant results for specific mixed-sign families of Problem 7.1 with composite $`C_0>1`$, which P3d does not cover. The RANKING blurb ("Eventual divisors for the stated occupancy and scheduling setup… No unrestricted mixed-sign existence claim") is accurate.

## 2. Correctness

**Read in full (likeliest failure points):**
- *Universal congruence (certificate note).* I checked the Frobenius lifting $`L_k^{p^e}\equiv L_{pk}^{p^{e-1}}\pmod{p^e}`$, the substitution, and that $`d_{p,e}`$ is a power of $`p`$. Converse: a distinguished $`p`$-unit $`k`$ of minimum valuation $`v<e`$ (smallest magnitude), and the two allocation cases (the binomial factor $`(m/t)\binom{m-1}{t-1}`$ vanishing mod $`p^{v+1}`$ versus $`m_k'`$ times a $`p`$-unit residual count). Mixed-sign allocations cannot give the profile, by absolute weight. A finite generic set attains exactly $`\mu(s)`$, by the block lemma of 05 (verified in P3d). OK.
- *One-positive theorem.* Mod-$`p`$ reduction $`r_A(gd)\equiv H_A(d)`$. Constant fresh outputs have multiplier $`\ell>0`$. Context weight is $`(g-j)(S-B)`$. The rigidity chain ($`u_i`$ must be source positions because context $`<\min K_i`$; bijection; $`\ell\le j`$ from $`w`$; $`\ell\ge j`$ from the $`u_i`$; so $`\ell=j`$ with old context). The constant outputs of a correction at $`d`$ are witness outputs of $`d`$ with old contexts, hence $`\ge`$ the least witness $`n`$, so no finalized target moves. Fillers create no witnesses (purity, primitivity). OK. For P3c: $`(-1,-1,-2,2)`$ has terminal list $`(2,-4)`$, $`g=2`$, $`B=1`$, $`K=2`$, $`(g-1)(S-B)=1<2`$, $`C_0=2`$ (recomputed and machine-checked).
- *Composite family (first section).* Total negative; no zero-sum subset ($`a\nmid\sum_IB_i`$ since $`0<\sum_IB_i<a`$ and $`\gcd(Pt,a)=1`$); primitivity ($`\gcd(a,B)=\gcd(P-1,p)=1`$); $`C_0=Pt`$ prime by prime. Carry gcds: $`d_{p,1}=P`$ (terminal $`(PtB_i,(-aPp)^{[t]})`$; I re-derived that the gcd is $`P`$, not $`Pt`$, because the negative coefficient is $`-aPp`$ with multiplicity $`t`$), $`d_{p,h}=p^{e-h+1}<a`$ for $`h\ge2`$, and the $`q`$-certificates. Certificate safety via $`j\equiv g\pmod a`$, which forces $`j=g`$. Low source: multipliers $`\equiv P\pmod a`$ in $`[1,P]`$ are $`1,P`$. At $`j=1`$ the positive slots are fixed by residues mod $`a`$, ties $`tB_i`$, $`p`$ raw slots per negative label and spare stock $`t<p`$, so rigid. Increment $`t!`$. Cycle valuation $`v_p\big((pt)!/t!\cdot(Pt)!/(P!)^t\big)=t`$. OK.
- *No-progression family.* CRT choice; $`a\equiv-1\pmod p`$, $`a\equiv1\pmod M`$; $`\gcd(a,B)=\gcd(P-j,jL)=1`$; spare stock $`jt<jL`$; residues $`jtB_i`$ select positive slots. OK.

**Read for coherence only:**
- the progression family ("Arbitrary fixed complementary factor"): I checked $`\gcd(a,B)=\gcd(a,\Delta)`$ and $`a\equiv1\pmod q`$, but not its carry details;
- `composite-scheduling.md` and the scheduling/uniform-bound paragraphs of the prime-carry note. They follow the same pattern as 05 and 01 (side avoidance, at most one side operation per output, charging roots to side tuples, induction on arity). I found no gap, but did not re-derive every clause of the induction closure.

No errors found.

## 3. Edge cases and hypotheses

- $`h=1`$ is the only prime power whose certificate gcd ($`P`$) exceeds $`a`$. That is why exactly one repair type is needed.
- $`t=1`$ is allowed only in the last family, with $`M=1`$.
- The first family needs $`\gcd(t,P-1)=1`$; e.g. $`p=5`$, $`t=3`$ forces $`e`$ odd. The note says so.
- Large-$`e`$ thresholds ($`0<B<a`$, group sizes $`<P`$, $`tB_i<P`$) are explicit.

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| 04-ordered-divisibility.md, 01-ordered-total-zero.md (P3b) | $`C_0`$; primitive pure-profile gcd | verified by P3b; statements reread |
| 05-signed-families.md (P3d) | safe block lemma | verified in P3d |
| Sárközy–Sós 1997, Problem 7.1 | question | link as in P3a/P3b |
| Hegarty 2008 | credit (method) | opened in P3d review |

## 5. Prior work

Queries: as recorded in the P3d report (arXiv full-text and author listings newest first, including Kiss/Sándor Oct–Dec 2026; Zenodo title and full-text; web search). Additional query: web search on Sárközy–Sós Problem 7.1 with signed coefficients, which returned only the positive-coefficient literature. GitHub was not reachable and was not searched. None of the located works treats ordered eventual constants for mixed-sign lists with composite $`C_0`$, fixed-target congruences modulo prime powers for signed lists, or one-positive repairs. PRIORITY.md's "Supplemental prior-art checks" reaches the same conclusion with Kiss–Sándor (identical representation functions) and Nathanson (complementing sets). Classification **NO-EARLIER-MATCH**; the techniques (Frobenius lifting, greedy affine blocks) are standard and are now credited.

## 6. Reproducibility

The proofs use no computation. The note cites grouped-count checks on 116, 46 and 790 parameter choices. **None of these is bundled**, and no script in the project root concerns P3f (`verify_*.py` concern P3a and P3g; baseline in `review/replay-baseline.tsv`). I added `checks/p3f_composite_check.py` (SANITY-ONLY, stdlib, seeded) and `checks/REPLAY-P3f.md`. Ran `python3 checks/p3f_composite_check.py` → `ALL PASS`, exit 0, 7 s, stdout sha256 `c3ac5930…`. It covers 10 + 94 parameter choices of two of the three families (not the progression family), the stated example, 7051 instances of the universal congruence on random sets, the one-positive reduction, and the P3c hypothesis.

## 7. Changes made

- `1eaf9f2` [P3f] Add sanity replay for the composite family and prime carries
- `8ac9e37` [P3f] Add statement, scope of the occupancy remark and prior-work credit
- (this report) [P3f] Add review report

## 8. Open gaps and coordinator requests

No open gaps. **P3c's dependency on P3f (one-positive carry theorem for $`(-1,-1,-2,2)`$) is discharged.** P3c's other dependency, P3d, is discharged in the P3d report, so P3c's verdict is now unconditional.

Requests:
- `ARCHIVE-REQUESTS.md`: the grouped-count checks quoted in `mixed-sign-composite-graded-fillers.md` (116 admissible choices with 32 having $`e>t`$; 46 choices with $`2\le p\le7`$, $`2\le t\le17`$; 790 choices in the no-progression version) are not bundled. Ask the original agent for them; the campaign replacement does not cover the progression family.
- Project `README.md` register row "Explicit composite eventual divisors…": append "; the one-positive repair theorem in prime carries", with "prime carries" linked to `mixed-sign-prime-carries.md` (same folder), so that the note has a group.
- Project `README.md` line 4: list the campaign replays `checks/REPLAY-P3d.md` … `REPLAY-P3f.md`.
- Rank 207 looks right: narrow explicit families, though they are the only nonzero-total lists in the project for which a composite $`C_0`$ is shown to be sharp.
