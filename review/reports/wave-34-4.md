---
id: Wave 34.4
rank: 220
path: results/analysis-probability-and-optimization/wave-34-4-discrete-cosine-convolution-sign/PROOF.md
date: 2026-12-12
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: PARALLEL-WORK — same theorem in Z. He, Zenodo 10.5281/zenodo.25030156 (created 10 Dec 2026, 03:11 UTC), Thm 1–2, for any reflection-invariant measure, different proof
replay: PASS
computation_role: SANITY-ONLY
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: The proof that the discrete convolution of odd cosine powers on Z/kZ has exactly the sign of cos(2πz/k) (all k), with the consequences for Dror's double sum, is correct; the same theorem and consequences are in He's Zenodo record 25030156 with a shorter expansion proof, now credited with a content comparison.
---

## 1. Statement reviewed

For $k\ge1$ and odd $a,b\ge1$, $D(z)=\sum_{x\in\mathbb Z/k}\cos^a(2\pi x/k)\cos^b(2\pi(z-x)/k)$ has
exactly the sign of $\cos(2\pi z/k)$, zero only where that cosine is zero ($4\mid k$).
Consequences: Dror's double sum is $\ge1$ ($k$ odd) and $\ge4$ ($k$ even), equality exactly at
$k=1,2,4$, bounds approached as all exponents $\to\infty$.

Source: MO 419169 (T. Dror, 29 Mar 2022; fetched via the Stack Exchange API: 0 answers; one
comment, the even bound 4). The question asks for an analytic proof of the double sum (Dror had
a combinatorial one); the edit asks for the pointwise claim with multiplier printed "$\cos(z)$".
The entry proves the pointwise claim for the reading $\cos(2\pi z/k)$; I added a sentence fixing
that reading (the literal radian reading fails at $k=3$, $a=b=1$, $z=1$: $D=-3/4$, recomputed).
The entry also covers even $k$, beyond the source's odd $k$.

## 2. Correctness

Read in full (short proof); all steps checked:
- Kernel lemma: for $j\ge0$, wrap $j+K$ impossible; wrap $j-K$ forces $u,v<0$; with
  $x=-u$, $y=-v\in[K-j-m,m]$ the map $u'=x-(K-j-m)$, $v'=y-(m-j)$ is injective, sums to $j$, has
  $0\le u'<x$, $1\le v'\le y$ (using $K\ge2m+1$), and $u'\le j-1$ leaves $(j,0)$ unused; so the
  signed sum is $\ge F(j)G(0)>0$.
- Odd $k$: $x\mapsto$ centered representative of $2x$ is a bijection, $t\equiv u$ (mod 2) gives
  $f_a(x)=(-1)^u\cos^a(\pi u/k)$, signs $(-1)^j(-1)^s$; lemma with $K=k$.
- Even $k=2K$: antiperiodicity pairs $x,x+K$; $K$ odd ($m=(K-1)/2$) and $K$ even (omit the
  zero residue $\pm K/2$, $m=K/2-1$, $K\ge2m+1$) both reduce to the lemma; at $z\equiv K/2$
  evenness plus antiperiodicity give $D=0$.
- Consequences: grouping by $z=x+y$; $z=0$ term $\sum\cos^{a+b}\ge1$, and for even $k$ the
  $z=k/2$ term equals it ($\ge2$ each); equality cases $k=1,2,4$ and strictness otherwise
  recomputed; limit as exponents $\to\infty$ checked for odd and even $k$.
No error found.

## 3. Edge cases and hypotheses

$k=1,2$ (all cosines $\pm1$), $k=4$ (zeros at $x=1,3$) checked by hand; $a=b=1$ included.
Zeros of $D$ occur only for $4\mid k$, matching the zeros of the cosine.

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| MO 419169 (Dror 2022) | question, even-$k$ comment | opened (API) |
| Left to Solve record mo-419169 (29 Nov 2026) | prior Lean proof of the odd-$k$ double sum, classified there as a known result | page opened, Lean statement read; pull request not reachable (GitHub) |
| He, Zenodo 10.5281/zenodo.25030156 (added) | — (same theorem) | opened: metadata (created 2026-12-10T03:11:14 UTC) and PDF, Theorems 1–2 with proofs read |

## 5. Prior work

Queries: Zenodo API (newest first) `"419169"` (0), `"discrete cosines"` (3, signal-processing),
`cosine AND convolution AND "odd powers"` → **He, 25030156**, `"product of discrete cosines"` (0),
`Dror AND Sidorenko` (0), `cosine AND convolution AND sign AND cyclic` (3, unrelated); arXiv API
`au:Dror_T` (0), `abs:"discrete cosines"` (615, DCT papers, top titles read, none relevant);
MO answers/comments; Left to Solve page.

He, Theorem 1: for a finite reflection-invariant measure $\mu$ on the circle and odd $a,b$,
$\cos\theta\,C(\theta)\ge0$, exact sign and zeros if $\int\cos^{a+b}d\mu>0$; §3 specializes to
counting measure on $k$-th roots of unity, every $k$. Theorem 2: bounds 1/4, equality exactly at
$k=1,2,4$, limit as exponents $\to\infty$. Proof: binomial expansion of $\cos(\theta-u)$,
reflection kills odd powers of $\sin u$. He also notes the literal $\cos(z)$ reading is false.
Same theorem: both statements. Only in He: general reflection-invariant measures; the expansion
proof. Only in the entry: the combinatorial kernel-lemma proof with the quantitative bound
$F(j)G(0)$. Record created 10 Dec 2026, 03:11 UTC, inside the 2 Dec – 10 Dec 07:26 UTC window,
so the class is PARALLEL-WORK under the campaign rule.

## 6. Reproducibility

`python3 …/checks/discrete_cosine_sign.py` → exit 0, 0.64 s,
`19110 exact antiperiodic weight checks; 72192 trigonometric checks passed.` (matches
baseline). Code read: exact-integer test of the kernel lemma bound on random nonincreasing
weights; floating-point sign test for $k\le47$, odd $a,b\le15$, with exact zeros. Not used by the
proof: SANITY-ONLY. Reproducibility section added to the file.

## 7. Changes made

- 7c0497f [Wave 34.4] Credit He's December 2026 note containing the same pointwise theorem
- 2bfc339 [Wave 34.4] State the comparison with He's record by content and UTC creation time

## 8. Open gaps and coordinator requests

No mathematical gap. Requests:
- `catalog.tsv` credit column: "Odd-k double sum: Dror (MO 419169), Lean record on Left to Solve (29 Nov 2026). The same pointwise sign theorem, with the bounds 1 and 4, equality at k = 1, 2, 4 and sharpness, is in Z. He, Zenodo 10.5281/zenodo.25030156 (created 10 Dec 2026, 03:11 UTC), for any reflection-invariant measure and with a different proof."
- `catalog.tsv` scope / `RANKING.md` blurb: "Dror MO419169 pointwise clause: the convolution of odd cosine powers on Z/kZ has exactly the sign of cos(2πz/k), for every k; combinatorial kernel-lemma proof. The same theorem is in He (Zenodo, Dec 2026)."
- Rank 220 is already low; leave it or move it with the other parallel-work entries.
