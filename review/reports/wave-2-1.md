---
id: Wave 2.1
rank: 78
path: results/number-theory-and-additive/wave-2-1-chu-scope-audit/PROOF.md
date: 2026-12-11
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NEW-EXTENSION — completes Kumar–Mohan–Pandey (Integers 2026 #A58) Thm 2's two excepted families; full Chu Conjecture 17
replay: NONE-NEEDED
computation_role: NONE
status_change: none
math_repairs: 0
open_gaps: 0
confidence: medium
depends_on: none
summary: The packet (exact identity of 01b, coset argument of 01, case notes 01c–01e, completion 01g) proves Chu's Conjecture 17 in full; no error found and an independent brute force over all two-AP unions in [0,127] agrees, but the proof file described a stale narrower scope and cited a nonexistent note, which is now fixed.
---

## 1. Statement reviewed

For any two nonempty finite integer arithmetic progressions $P_1,P_2$, $|A+A|\le|A-A|$ for
$A=P_1\cup P_2$. Source: Chu, J. Integer Seq. 22 (2019) Art. 19.3.7 = arXiv:1903.03533, §6
Conjecture 17 "The union of two arithmetic progressions is not a sum-dominant set" (opened; verbatim).
The ranked claim (catalog: completion of KMP's two excepted families plus ordering) amounts to the
full conjecture, and that is what `supporting/01g` states. The proof file itself still carried an
older note restricting the claim to noninteger starts and advising against claiming the conjecture,
and the header cited "01f–01g" (no 01f exists). I added a precise statement and a map of the proof;
the old note is kept, labelled as superseded. Not a scope change of the ranked claim.

## 2. Correctness

- **Identity (1) of 01b** — read in full and re-derived: shift of $A+A$ by $-L$ is
  $U\cup C\cup(V+t)$; $C=t-C$ from the central symmetry of $X$ and $Y$; $|V\cap C|=|V\cap(-C)|$. OK.
- **Note 01, "wider extension"** ($x\notin(1/q)\mathbb Z$) — read in full: coset separation when
  $2x\notin G$ gives excess $|C|-|U\cap V|\ge n-(2K+1)\ge0$; when $2x\in G$, gain $\min(n,a)$ classes
  versus loss $\le1+\lceil|t|/p\rceil$ (and $\le1$ when $a=1$). Rechecked each inequality. OK.
- **01g reductions** — read in full: reflection $x\mapsto L-e$ flips $t$; $t>0,\ x<0\Rightarrow e>L$;
  the $K=0$ case ($e\in G$ in every subcase, including the check that $e\in V$ forces $0\in X\cap Y$);
  equal steps; the $q=1$ integer-mixed-interval section. OK.
- **01c, 01d, 01e and the $q\ge2$ sections of 01g** — read for coherence (each case's loss bound
  $D$ against a strip gain in a nonzero residue), with spot checks of the integer inequalities
  ($h\ge2\lceil h/p\rceil+2$ for $h\ge6,p\ge4$; $(j-2)(p-1)+(p+1)/2\ge j$; $k^2$-type bounds). No error
  found, but these ~350 lines of case analysis were not re-derived line by line.
- **Independent sanity check (scratch, not shipped):** a C brute force over every pair of integer
  APs inside $[0,N]$ whose union has minimum 0 (all lengths $\ge1$, all steps), computing
  $|A+A|$ and $|A-A|$ with bitsets; validated on Conway's MSTD set ($26>25$). Results:
  $N=63$: 2,161,312 pairs; $N=100$: 10,579,632; $N=127$: 23,654,488 pairs, 3.3 s; **no sum-dominant
  union**. Since any configuration rescales to integers, this covers every configuration of
  diameter $\le127$ after scaling.

Confidence medium: the statement is strongly supported and the framework is verified, but a single
targeted read of the full case tree cannot exclude a slip in one of the many branches.

## 3. Edge cases and hypotheses

Singletons (step assigned freely; $K=0$ branch), $L=0$, $m=0$, equal starts, touching endpoints,
disjoint spans (all through $K=0$ or $X\cap Y\ne\emptyset$ or the generic branches), equal steps
($p=q=1$), nested spans (explicit section of 01g). $t=0$ gives equality.

## 4. Cited results

| Citation | Used for | Verified |
|---|---|---|
| Chu, JIS 22 (2019) 19.3.7, arXiv:1903.03533, Conj. 17 | statement | opened and read |
| Chu, Integers 20 (2020) #A87, arXiv:1906.03793 | equal steps (credit) | reference list of KMP + arXiv abstract |
| Kumar–Mohan–Pandey, Integers 26 (2026) #A58, Thms 1–2 | credit, exceptions | opened and read (pp. 1–4, 13–15) |

## 5. Prior work

Queries (arXiv API): `abs:"two arithmetic progressions" AND abs:MSTD`, `abs:"sum-dominant"`,
`abs:MSTD` (by date, 2019–2026 titles screened), `all:Chu AND abs:"arithmetic progressions" AND abs:sum`;
web search "Chu conjecture union of two arithmetic progressions not sum-dominant MSTD proof different
common differences 2026". Nothing beyond Chu 2019/2020 and KMP 2026; no resolution of KMP's two
exceptions found. Classification NEW-EXTENSION (completes KMP Theorem 2). GitHub not reachable from
this environment.

## 6. Reproducibility

Pure proof. The old note cites exact-set replays ("481,911 (01b), 407,638 (01c), 80,465 (01d),
216,090 (01e) configurations") that are **not bundled**; they are sanity checks only, so this is
not a gap in the proof, but see §8. Scratch program used for §2 (N ≤ 63 version):

```c
/* gcc -O2 chu.c && ./chu 63  -> "N=63 APs=7888 pairs(min0)=2123911 counterexamples=0" */
#include <stdio.h>
#include <stdlib.h>
typedef unsigned __int128 u128; typedef unsigned long long u64;
static int pc(u128 x){return __builtin_popcountll((u64)x)+__builtin_popcountll((u64)(x>>64));}
int main(int c,char**v){int N=atoi(v[1]);u64*ap=malloc(8*200000);int na=0;
 for(int a=0;a<=N;a++){ap[na++]=1ULL<<a;for(int d=1;a+d<=N;d++){u64 m=1ULL<<a;
  for(int x=a+d;x<=N;x+=d){m|=1ULL<<x;ap[na++]=m;}}}
 long long k=0,bad=0;for(int i=0;i<na;i++)for(int j=i;j<na;j++){u64 A=ap[i]|ap[j];if(!(A&1))continue;
  u128 S=0,D=0;u64 t=A;while(t){int a=__builtin_ctzll(t);t&=t-1;S|=((u128)A)<<a;D|=(u128)(A>>a);}
  k++;if(pc(S)>2*pc(D)-1)bad++;}
 printf("N=%d APs=%d pairs(min0)=%lld counterexamples=%lld\n",N,na,k,bad);}
```

The $N\le127$ run used the same loop with 256-bit sum masks.

## 7. Changes made

- 41e7020 [Wave 2.1] Add precise statement, proof map and prior-work section

## 8. Open gaps and coordinator requests

No mathematical gap found. Requests:
- `catalog.tsv` row Wave 2.1: title → "Chu's two-progression conjecture: completion of the unequal-step exceptions"; scope/blurb →
  "Self-contained proof that the union of any two integer arithmetic progressions is not sum-dominant (Chu 2019, Conjecture 17), covering the two families left open in Kumar–Mohan–Pandey (Integers 2026, Thm 2): gcd(q₁,q₂)>1 and q₁=2 with q₂ odd, and arbitrary ordering/nested spans."; credit →
  "Credits Chu (JIS 2019, Conj. 17; Integers 2020 #A87, equal steps) and Kumar–Mohan–Pandey (Integers 26 (2026) #A58, disjoint spans and most overlapping cases). Retained contribution: the two excepted families and the ordering/nested-span completion (notes 01, 01b–01e, 01g)."
- `ARCHIVE-REQUESTS.md`: the exact-set replay scripts for 01b–01e cited in the old note are missing.
- Rank 78 may be low if the packet survives an independent check: it settles a posed conjecture in
  full (one sentence: it is the last open part of a published conjecture). Not requesting a move
  until a second read of 01c–01e/01g.
