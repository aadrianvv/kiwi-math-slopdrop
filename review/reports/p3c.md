---
id: P3c
rank: 36
path: projects/sarkozy-sos-problem-7-1/mixed-sign-arity-four.md
read: first
date: 2026-12-10
verdict: VERIFIED
scope_change: none
prior_work: NEW-EXTENSION — binary signed constants known (Hegarty 2008 Thm 2.1(ii); Nathanson 2007; classical for x−y); lengths 3–4 no earlier match
replay: ADDED-PASS
computation_role: SANITY-ONLY
status_change: none
math_repairs: 0
open_gaps: 0
confidence: medium
depends_on: P3b (01-ordered-total-zero.md); P3d (05-signed-families.md); P3f (mixed-sign-prime-carries.md: Frobenius congruence, one-positive carry theorem used for (−1,−1,−2,2)); quartic-loopless-structural-proof.md (parity, 4 | c)
summary: The reduction of signed quartics to proved cases, the signed pair/triple constructions with the exact spectra for (1,1,−3) and ±(1,1,−2), the (1,1,−q,−q) construction and the six exceptional quartic repairs were read line by line and agree with an exact enumeration of their fixed outputs; only expository additions (statement, a written-out justification of the imprimitive-block step, credit, replay) were made.
---

## 1. Statement reviewed

Notation as in the new *Statement* section of `mixed-sign-arity-four.md`. The list is indexed, the counts are ordered, and $`A\subseteq\mathbb Z_{>0}`$ is infinite. *Admissible* means primitive with no nonempty zero-sum sublist leaving a positive coefficient outside it.

1. Every admissible mixed-sign list of length 2 or 3 has an eventual constant. A length-4 list has one unless it is $`(a,a,-b,-b)`$ with $`a\ge2`$, which is left open.
2. Exact spectra: coprime $`(a,-b)`$, all $`c\ge1`$; $`(1,1,-3)`$, exactly $`c\ge2`$; $`(1,1,-2)`$ and $`(-1,-1,2)`$, exactly the even $`c\ge6`$. For the other repeated triples only existence is proved ($`c=948`$).
3. $`(1,1,-q,-q)`$, $`q\ge2`$: every sufficiently large multiple of 4, with a threshold independent of $`q`$; $`4\mid c`$ is necessary for every admissible $`(a,a,-b,-b)`$.
4. $`\pm(2,2,2,-3)`$: large multiples of 3. $`\pm(3,3,6,-4)`$ and $`\pm(3,3,6,-8)`$: large even numbers. In each case the divisibility is necessary.

All constructions realize $`c`$ at every $`n\ge1`$.

## 2. Proof read

**`signed-pairs-and-triples.md`.**
- Necessity and essential tuples: OK. A full tuple with a zero-net value leaves only negative slots outside the zero-sum group.
- Block lemma, side bounds $`15`$ and $`945=63\cdot15`$: OK. I recounted the placements ($`4^3-1`$ and $`4^2-1`$).
- Distinct-weight lemma: OK.
- Repeated triples $`\epsilon(a,a,-b)`$, $`b\ne2a`$: I recomputed the zero-gradient equations $`q^2=mq+2k`$ and $`(2-m)q=2k`$ for $`m+k\le2`$; only $`q\in\{1,2\}`$ survive. $`q=1`$ forces $`\epsilon=-1`$ and a negative extra output. The binary subforms require $`q=\sqrt2`$. For gcd 2 the parity of odd targets follows from swapping the repeated slots. OK.
- $`\epsilon(1,1,-2)`$ with $`c\ge948`$: I checked the translated block (+2 at $`h`$, +1 at $`2h`$, both orientations), the parity schedule and the bound $`B+3\le948`$. OK.
- Obstructions to $`c\le4`$: I checked both orientations, including that the extra untied tuple $`(l,h',l')`$ (resp. $`(h;l,h')`$) gives at least six. OK.
- $`(1,1,-3)`$: I recomputed the slopes $`\{3,2,6,5,4\}`$ for the full form and $`\{3,2,-9,-6\}`$, $`\{-6,-3,-7,-4\}`$ for $`G=x-3y`$. The one collision has difference $`-n-x\ne0`$. Count 1 is impossible. OK.
- $`\pm(1,1,-2)`$ with $`c=6`$: I checked the four invariants and the comparison-vector argument (four slots, total-zero proportionality). For each gradient class $`q\in\{1,-2,2,-1,0\}`$ I re-derived the bounds 2, 4, 3, 4, 2 by subtracting multiples of $`(1,1,-2)`$. For the translated block I re-derived the $`x-2y`$ offsets, the sums at slopes 1 and 2, the new $`Q`$ values and $`(Q-Q)\cap2D=\varnothing`$. In the reverse orientation I checked the $`\eta\in\{-1,0,1,2\}`$ argument: any three of the four values span a difference of $`2d`$ or $`3d`$. The $`4+2`$ bound uses $`2d\notin Q-Q`$. I followed the final accounting (unfinalized counts $`\le6`$, counts in $`D`$ $`\le4`$; a correction at $`2d`$ cannot hit $`D`$). OK.
- Binary $`(a,-b)`$: I recomputed the slope list $`ab,a^2,b(a-b),a(a-b),a^2-b^2`$. The only coincidence is $`a=2b`$, which needs $`x=n\in A`$. OK.

**`mixed-sign-arity-four.md`.**
- Case split by multiplicity pattern ({1,1,1,1}, {2,1,1}, {3,1}, {2,2}, total zero): complete.
- $`C_0`$ computations: I recomputed them in each case.
- One pair, even singletons, neither equal to $`2k`$: gcd exactly 2, by primitivity. A proportional proper vector would need three singleton slots, and the weight ratio lies strictly between 1 and 2. The case of a singleton $`-2k`$ is included. OK.
- $`(a,a,2a,-b)`$: I re-derived the $`(m,j)`$ list, $`(4-m)b=4ja`$ giving $`(3,4),(3,8),(1,2)`$, and $`r^2-jr-4m=0`$ giving only $`r=2`$. The terminal gcd may be 4 (when $`4\mid b`$), which is harmless. Added as a remark.
- $`(a,a,a,-3B)`$: $`(3-m)B=ja`$ gives only $`(2,1)`$, and $`mr^2+jr=3`$ has no rational root. OK.
- The general step "an imprimitive profile with no essential proportional proper subform is usable" was stated without proof. I wrote it out in full in the file: $`\lambda\in g^{-1}\mathbb Z`$, $`|\lambda|\le1`$, and nonzero total forces $`\lambda=1`$ for full tuples; then the Frobenius congruence and filling by primitive profiles. This is an expository expansion of a correct step, not a repair.
- $`(1,1,2,-2)`$ is excluded by the zero-sum $`\{1,1,-2\}`$. $`(-1,-1,-2,2)`$ satisfies the hypothesis of the one-positive carry theorem ($`g=2`$, $`B=1`$, $`K=2`$, $`(g-1)(S-B)=1<2`$). That theorem lies in entry P3f and was not re-read here.
- Two pairs: the parity argument for $`4\mid c`$ is re-derived in the structural proof. OK.

**`mixed-sign-quadruple.md`.**
- I recomputed the five table rows, the three paired equalities, $`1_{n=2t}+14g(n-t)\le16r(n)`$ and the fillers ($`4k`$ tuples).
- The zero-gradient classification ($`q=2`$ and $`q\ge3`$) was checked by hand on the key cases and then by exact enumeration (§6).
- I read the side-bound argument with $`K=33^4`$ and the scheduling. OK.

**`mixed-sign-one-positive-quartics.md`.**
- Mod-3 and mod-2 carries: recomputed.
- Forward gadget: gradients $`e_v`$, $`2e_U`$, $`2(e_i+e_j)`$. I checked that the only constant outputs are $`3d`$ (1) and $`s_a`$ ($`6+7\cdot6=48`$), that each new base $`s_a+2v`$ has exactly three sources (degree three), and that no new source joins an old base. Constant primary witnesses are only $`(W;U,U,U)`$.
- Reverse and $`(1,-3)`$, $`(3,-2)`$ two-value repairs: I recomputed the multipliers $`j\in\{1,4\}`$ or $`\{1,3\}`$ and the parity and mod-3 obstructions to reversed multipliers.
- I read the uniform-bound arguments (bounded support of formal gradients; visible coordinates). They are terse but complete for these blocks. OK.

**`mixed-sign-four-residue-repairs.md`** ($`(8,-3,-3,-6)`$).
- Congruence: recomputed.
- At each level $`s=d-3z`$ the degree of $`z`$ is $`g_A(d)`$, so it is odd, and every odd vertex gets exactly one new edge.
- Odd $`s`$: the graph is bipartite with even handshake; I checked the path lengths and parities. Even $`s`$: I checked the loop termination; every new vertex has degree 2 and the labels are integral.
- I read the zero-gradient case list (root label, nonloop edge, loop) and the scheduling, where "involved odd sources only decrease". OK.

## 3. Edge cases and hypotheses

- Mixed signs are needed. Without them, item 1's sufficiency fails, e.g. for $`(1,1)`$; this is now stated in `signed-pairs-and-triples.md`.
- Total-zero lists ($`(1,1,2,-4)`$, $`(1,1,1,-3)`$) are exactly where a full fresh vector with $`\lambda\ne1`$ occurs. They are correctly delegated to 01; I made this explicit.
- $`a=b=1`$ binary, $`q=1`$ triple, and $`q=2`$ in the quadruple are treated separately in the text.
- "Up to common sign" is legitimate for the profile arguments, which are sign-symmetric. The orientation-dependent zero-sum condition and the exceptions are handled in both orientations.

## 4. Cited results

| Citation | Used for | Verified |
|---|---|---|
| Sárközy–Sós 1997, Problem 7.1 | question | link as in P3a/P3b reports; not re-opened |
| Hegarty 2008, arXiv 0712.4399, Thm 2.1(ii) | credit (constant 1 for distinct-subset-sum lists) | abstract opened via arXiv API; theorem number as in P3b report |
| Nathanson 2007, arXiv 0709.0717 | credit (binary inverse problem on ℤ) | abstract opened via arXiv API |
| Pollington–Vanden Eynden, Lev, Fang (for x−y) | credit, via PRIORITY.md | not opened |
| 01, 04, 05, prime-carries, structural proof (in-project) | dependencies | 01/04 verified (P3b); 05 and prime-carries para. 1 read; one-positive carry theorem not re-read |

## 5. Prior work

Queries (arXiv API): `abs:"representation function" AND abs:"linear form"`, `abs:Sarkozy AND abs:Sos AND abs:representation`, `abs:"x-y" AND abs:"representation function" AND abs:constant`, `ti:"perfect difference"`; the P3a/P3b queries cover zbMATH. Closest: Hegarty 2008 (class counts, constant 1 for distinct subset sums), Nathanson 2007 (binary forms on ℤ), Kiss–Sándor 2025 (identical representation functions), Rué–Spiegel 2020 (positive forms). No ordered exact-constant results for signed lists of length 3–4 and no spectra for $`(1,1,-3)`$ or $`\pm(1,1,-2)`$ were found. Classification: **NEW-EXTENSION**. The binary part is known or an adaptation, and the method is the standard affine-block technique. GitHub was not searched (unreachable).

## 6. Reproducibility

The proofs rely on no computation. I added `checks/p3c_short_signed_check.py` (standard library, about 5 s, SANITY-ONLY), documented in `checks/REPLAY-P3c.md`. Ran from a clean worktree: `python3 checks/p3c_short_signed_check.py` → `ALL PASS`, exit 0, stdout sha256 `4ec7e63a…`.

- Part 1: an independent brute force over all slot-to-label assignments, which confirms the exceptional lists.
- Part 2: exact zero-gradient enumeration of every repair block except the $`(8,-3,-3,-6)`$ graph repair, which is **not** machine-checked.
- Part 3: short greedy runs.

The root scripts do not concern P3c.

## 7. Changes made

- `ce7eaa5` [P3c] Add sanity replay for short signed lists and quartic repair blocks
- `c6fe168` [P3c] Add self-contained statement, imprimitive-block justification and credit
- (this report) [P3c] Add first-read review report

## 8. Open gaps and coordinator requests

No open gaps. No scope change. Dependencies: P3d (05) and P3f (the one-positive carry theorem, used only for $`(-1,-1,-2,2)`$) should be verified for this verdict to be unconditional. Suggested `RANKING.md` blurb (optional, only clarifies): "The short-list existence classification for mixed-sign lists, with the opposite-pair quartic family $`(a,a,-b,-b)`$, $`a\ge2`$, still unresolved. Exact constants for $`(a,-b)`$, $`(1,1,-3)`$ and $`\pm(1,1,-2)`$; the binary constants are essentially known (Hegarty 2008, Nathanson 2007)."
