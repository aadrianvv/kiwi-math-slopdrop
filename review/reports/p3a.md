---
id: P3a
rank: 5
path: projects/sarkozy-sos-problem-7-1/weighted-representations-all-lengths.md
read: first
date: 2026-12-10
verdict: VERIFIED
scope_change: none
prior_work: NEW-EXTENSION — extends Cilleruelo–Rué 2009 (d=2), Rué–Spiegel 2020 Thm 1.1, Kiss–Sándor 2025 Thm 1.1 (c=1); refutes Rué–Spiegel Conj. 5.1
replay: PASS
computation_role: MIXED
status_change: none
math_repairs: 0
open_gaps: 0
confidence: medium
depends_on: none (constants file depends on the all-lengths file, incl. its automaticity corollary; external: Evertse–Schlickewei–Schmidt unit equations, Boyd/Smyth multivariate Kronecker, Adamczewski–Bell–Smertnig)
summary: Every step of the very compressed necessity proof was reconstructed with no error found, the constant criterion and the (1,2,32) onsets were re-derived and checked by an independent exhaustive computation, and two citations were corrected.
---

## 1. Statement reviewed

Notation: indexed list $`k_1,\dots,k_d`$ of positive integers ($`d\ge2`$); $`A\subseteq\mathbb Z_{>0}`$ infinite; $`R_A(n)=\#\{(a_i)\in A^d:\sum k_ia_i=n\}`$ (ordered tuples, repetition allowed).

**Theorem A (all-lengths file).** Some $`A`$ has $`R_A(n)=c\ge1`$ for all large $`n`$ iff $`\{k_i\}=\{b^\beta:\beta\in B\}`$ for some integer $`b\ge2`$ and a set $`B`$ of $`d`$ distinct exponents (hence $`0\in B`$, weights distinct) that tiles some $`\mathbb Z/N`$.

**Theorem B (constants file).** For such a list, $`c`$ is achievable iff (1) for every prime $`p\mid b`$, $`v_p(c)`$ lies in the $`v_p(b)`$-fold sumset of $`\mathcal E(B)`$, the set of total excesses $`\sum_j(m_j-1)`$ of Boolean covers $`T`$ of $`\mathbb N_0`$ by $`B+T`$ that are exact eventually; and (2) for every prime $`\ell\nmid b`$, $`v_\ell(c)\in(d-1)\mathbb N_0+d\mathbb N_0`$. $`\mathcal E(B)`$ is a computable finite union of progressions of difference $`d`$.

**Onset statements ("strictly at the quantified archive scope").** These are (i) for every admissible list and achievable $`c`$, the least onset is computable by a finite procedure that also lists all optimal sets (a decidability result, not a formula); and (ii) for $`(1,2,32)`$ the least onsets over positive sets at $`c=4,8,16`$ are exactly $`101,331,201`$, each attained by a unique set. Nothing else about onsets is claimed. This is now stated in the constants file.

## 2. Proof read

All-lengths file:
- §1 normalization, $`F(r)\asymp(1-r)^{-1/d}`$: OK (monotonicity).
- §1 nontorsion recursion $`m(\alpha)`$: OK. A fixed root of $`P`$ can occur at only one depth because $`\alpha`$ is nontorsion. A hit forces $`\alpha^{-1}`$ integral, Kronecker gives a conjugate inside the disk, and transporting the choice tree by Galois automorphisms gives choice independence and integrality. $`U\in\mathbb Z[z]`$ and $`\prod U(z^{k_i})`$ carries the whole nontorsion divisor: OK.
- §1 Euler exponents, $`DE=E_R`$, vanishing off $`S`$ (domain argument, valid even if no weight is 1): OK.
- §1 radial averages $`f(n)\ge-1/d`$, $`\sum_if(n/\gcd(n,k_i))=s_n`$: OK. Equal-fiber powering maps, $`O(X)`$ shift errors.
- §1 $`G_S=(-1)^m\mathbf x^{\mathbf1}E`$: I recomputed it (clipped shifts act as ordinary shifts on face-vanishing arrays; $`\Delta`$ of an orthant tail). OK; written out as expansion E1.
- §2 constant terms $`\pm1`$ (faithful flatness, Stacks 00MC), zero-freeness, Jensen, Mahler measure 0, Boyd/Smyth Prop. 5, $`h>1`$, survival of factors with $`|V(\mathbf1)|>1`$: OK.
- §2 Parseval and the $`O((T+1)^2)`$ support bound: OK.
- §3 piecewise quasi-polynomial structure, bounded implies constant on recession grids, so pieces have dimension at most 2: OK. This is standard vector-partition-function theory; the sketch is acceptable.
- §3 $`o(\log^2X)`$ claim via the unit equation: OK. I checked the partition into minimal vanishing blocks, the ESS finiteness for blocks of size at least 3, the pairing main term with the overlap error, the Paley–Zygmund step, and the order of quantifiers ($`\delta_0`$ before $`L`$). Written out as expansion E2.
- §3 ray groups, regularity at $`\mathbf1`$, $`\prod d_{\mathbf u}=d`$: OK.
- §4 tails $`\ge-1/d`$: OK once "rational value" is read as a coset-by-coset Abel sum (expansion E3). The box/averaging argument is OK: maximality gives each competitor a coordinate with smaller normalized entry, a generic small box fixes the controllers, periods average to zero, and $`-1/d_{\mathbf u}<-1/d`$ because $`d_{\mathbf u}<d`$.
- §5 one coset (Gauss lemma, expansion E4), minima zero by gcd 1, distinctness from the $`h`$-recurrence, eventual periodicity, and tiling of $`\mathbb Z/N`$: OK. The converse digit construction: OK; product identity recomputed.
- Corollary (ratio rational, automatic): OK. $`W_G`$ is a polynomial because each $`\Phi_r`$ divides $`(1-z^{\beta M_r})/(1-z^{M_r})`$.

Constants file:
- §1 base primes: stream recurrence (same-stream indices, padding consistent with $`h_0=0`$), collapse $`-d`$, closure $`+d`$: OK.
- §2 off-base primes: I re-derived the eigenvalue equation $`A(\zeta)\tau=\lambda\beta^{-h}\tau`$, the bound $`|\alpha|\le\beta^{1/d}`$ from the kernel counting bound, the conjugate argument (same $`h`$ since $`T_i\in\mathbb Q(z)`$), the norm identity $`\prod_eW(\zeta^{b^e})=\beta^{-s_n}`$, hence $`0\le-dh-s_n\le1`$: OK.
- §3 mixed-radix construction, disjoint translates ($`|(A_0-A_0)\bmod b^N|\le\prod(2q_i-1)^{N/d+O(1)}=o(b^N)`$), dilation $`\times q^{d-1}`$: OK; checked numerically.
- §4 residues (shift by $`r`$ and add $`r`$ positions gives $`E+(d-1)r`$): OK. $`(1,2,32)`$: factorization $`1+x+x^5=(x^2+x+1)(x^3-x^2+1)`$ and $`S(\rho)=-\rho^2`$ recomputed; excess 0 and 1 excluded; $`\mathcal E=\{2,3,\dots\}`$: OK.
- §5 decision procedure: OK. Finitely many candidate $`P`$; uniqueness of $`U,E,C,V,W_G,G`$; finite digit-section closure with Boolean-prefix states. The onset lower bound $`\deg P\ge\sum_t(m_t-1)2^t`$ and its attainment: OK (expansion added). Uniqueness argument: OK.

## 3. Edge cases and hypotheses

- $`d=2`$: recovers Dirac/Erdős–Turán $`(1,1)`$, Moser $`(1,k)`$, Cilleruelo–Rué. $`d=1`$: weight 1. All weights equal: excluded by the content-of-$`D`$ argument. Repeated weights (e.g. $`(1,1,2)`$, the first open case of Rué–Spiegel §5): excluded by the $`h`$-recurrence.
- The base $`b`$ need not be primitive; the criterion is consistent under $`b\mapsto b^s`$ because $`\mathcal E(sB)`$ is the $`s`$-fold sumset of $`\mathcal E(B)`$.
- $`0\in A`$ versus $`A\subseteq\mathbb Z_{>0}`$ is immaterial (translation); the onset values account for the shift by $`35`$.
- Window searches (rigorous on the stated finite windows only) find no set with $`r(n)=c`$ on $`[12,60]`$–$`[12,300]`$ for $`(1,1,2)`$, $`(1,2,3)`$, $`(1,2,6)`$, $`(1,2,8)`$, $`(1,4,8)`$, or for $`(1,2,4)`$ with $`c=3`$, $`(1,3,9)`$ with $`c=2`$, $`(1,2,32)`$ with $`c=1,2,4`$. Admissible pairs do have such sets.

## 4. Cited results

| Citation | Used for | Verified |
|---|---|---|
| Sárközy–Sós 1997, Problem 7.1 (p. 145) | the question | opened and read (PDF p. 17) |
| Cilleruelo–Rué 2009, Thm 1.1 | binary credit | opened (author PDF) |
| Rué–Spiegel 2020 (arXiv 1802.07597), Thm 1.1, §5, Conj. 5.1 | credit; refuted conjecture | opened and read |
| Rué 2013 (EJC; arXiv 1104.2716), Thm 1 | credit (multiplicity gcd) | opened |
| Li–Ma 2011 (arXiv 1108.5832), Thm 1.2, §7 conjecture | credit; citation fixed (§7, not §6) | opened |
| Kiss–Sándor 2025 JCTA 213, Thm 1.1 (arXiv 2303.09878) | c=1 class | opened (arXiv v1); journal data via Crossref |
| Táfula 2026 (arXiv 2609.11848), Thm 1.2, Lemmas 3.1–3.2 | digit/tiling overlap | opened and read |
| Evertse–Schlickewei–Schmidt 2002 (Annals 155) | finiteness of nondegenerate unit-equation solutions | not re-opened; standard statement |
| Smyth survey, Prop. 5 (Boyd 1981 Thm 1) | Mahler measure 0 polynomials | opened, statement checked |
| Adamczewski–Bell–Smertnig (JEMS 1244) | finite kernel (direct proof also given) | metadata via Crossref only |
| Stacks Tag 00MC | faithful flatness contraction | not re-opened (standard) |

## 5. Prior work

Queries: arXiv API id lookups for all cited preprints. arXiv API searches: `abs:"representation function" AND abs:"linear form"`, `abs:Sarkozy AND abs:Sos`, `ti:"linear forms" AND abs:representation AND abs:constant`. zbMATH API: "Sárközy Sós representation function linear form", "representation function linear form constant", "Sarkozy Sos linear forms", "representation functions linear forms". Web search (extended): positive-coefficient eventual-constancy classification, and "Rué Spiegel conjecture counterexample 2025/2026". I found no classification for arity $`\ge3`$. Closest works: Kiss–Sándor 2025 (count exactly 1 everywhere); Tang 2022 (J. Math. Res. Appl. 42; exact uniqueness for consecutive powers); Táfula 2026 (bounded counts; he remarks that eventual constancy is more rigid); Kuang–Wang arXiv 2607.16613 (other Sárközy–Sós problems, 3.1/3.3, irrelevant). Classification: **NEW-EXTENSION**. The necessity theorem (and with it the refutation of Rué–Spiegel Conj. 5.1 and the Li–Ma conjecture by $`(1,2,32)`$) and the constant criterion appear new. The sufficiency digit construction is close to Kiss–Sándor/Táfula, and the binary case is old. Public AI-proof repositories were not searched (github not queried).

## 6. Reproducibility

- `verify_125.py` (THEOREM-CRITICAL for the three onsets only). Coverage: indices $`\le8`$ suffice for budget $`\le296`$. Exact integer arithmetic in $`\mathbb Z[\rho]`$, with $`x^3-x^2+1`$ irreducible. The expected lists are asserted, not vacuous. The forced-cover periodicity test runs over more than memory+period terms. Ran: PASS, <1 s, output hash in `checks/REPLAY-P3a.md`.
- Added `checks/p3a_positive_weights_check.py` (SANITY-ONLY, independent, stdlib): tilings by backtracking; $`\mathcal E(B)`$ by exhaustive cover search; the minima 66/296/166 and their uniqueness by exhaustive search without $`\rho`$; witnesses with exact counts and onsets 101/331/201 up to $`n<1400`$; the $`(1,2)`$ example; the translate, dilation and mixed-radix constructions; finite-window DFS. Ran: ALL PASS, about 1 s.
- Added `checks/REPLAY-P3a.md` with commands, roles, expected output and hashes. Proof files now carry Reproducibility sections.

## 7. Changes made

- c7afa74 [P3a] Add independent sanity checks and replay instructions
- 64b0c84 [P3a] Correct citations of Li-Ma, Kiss-Sandor and Rue-Spiegel
- bc3f16c [P3a] Make the positive-weight files self-contained

## 8. Open gaps and coordinator requests

No open gaps. Confidence is medium, not high, because the necessity proof is extremely compressed and relies on heavy external theorems. I reconstructed every step, but a full written-out version (for Lean) will be long; the second read should re-derive §§3–4.

Requests:
- `projects/sarkozy-sos-problem-7-1/README.md` header line 5: replace "Onset and c >= 88 are claimed strictly at the quantified archive scope;" with "Onset results are (i) decidability of the least onset for every admissible positive list and attainable constant and (ii) the exact least onsets 101, 331, 201 for (1,2,32) at constants 4, 8, 16; c >= 88 is claimed only under the stated loopless-progression scope;". Make the same change in the `catalog.tsv` P3 credit column.
- `RANKING.md` rank 5 blurb: append "Disproves Rué–Spiegel's Conjecture 5.1 (e.g. (1,2,32) has eventual constant 4); the digit-tiling sufficiency overlaps Kiss–Sándor and Táfula."
- `PRIORITY.md` item 2: "Li–Ma (2011), Thm. 1.2 and §§4–7" is fine; the Boolean-decision remark is in §7 (the constants file now says so).
- Checks were placed in `projects/sarkozy-sos-problem-7-1/checks/` with group-specific names (`REPLAY-P3a.md`) to avoid collisions with other reviewers of this project. The project README line 4 ("scripts sit directly in this project root") should then add: "Campaign checks: `checks/REPLAY-P3a.md`, `checks/REPLAY-P3b.md`."
