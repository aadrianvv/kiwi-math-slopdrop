---
id: Wave 20.4
rank: 42
path: results/enumerative-combinatorics/wave-20-4-involutions-4321-4231-non-d-finite/PROOF.md
date: 2026-12-11
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none in the mathematics; on 12 Dec 2026 the entry was rescoped to its Section 4 (every fixed y0 > 0) because the answer to Q8.17 is in an earlier record
prior_work: NEW-EXTENSION — both clauses of Q8.17 are in He, Zenodo 10.5281/zenodo.24700524 (created 1 Dec 2026), same method; the retained part, F(x,y0) for every fixed y0 > 0, is not in it; source arXiv:2609.39952 poses it; method kin Zinn-Justin 2608.09078
replay: NONE-NEEDED
computation_role: NONE
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: The Jacobi-resolvent / eigenvalue-crossing argument gives infinitely many simple poles of F(s/(1+s^2)) on (0,1), answering both clauses of Barnabei–Castronuovo–Silimbani Question 8.17; edits were a self-contained statement with the verbatim question, and credit for the finite-singularity criterion and related work.
---

## 1. Statement reviewed

$F(x,y)=\sum_n\sum_{\pi\in\mathrm{In}_n(4321,4231)}x^ny^{\mathrm{des}\,\pi}$. Claim: $F(x,1)$ is not
D-finite in $x$; $F(x,y)$ is not D-finite (not even in $x$ over $\mathbb Q(x,y)$); moreover (§4)
$F(x,y_0)$ is not D-finite for every real $y_0>0$. Source: arXiv:2609.39952v1 (Barnabei,
Castronuovo, Silimbani, 30 Sep 2026), §8.2.7 p. 41, Question 8.17, opened and quoted verbatim
in the file: "Is $F_T(x,1)$ … non-D-finite? More generally, is $F_T(x,y)$ D-finite?" The
entry answers both clauses; §9 of the source lists this as the first open problem. The second
open problem there (combinatorial proof of the continued fraction) is correctly disclaimed.
Scope line in header is accurate.

## 2. Correctness

Read every section for coherence; checked in full the identification steps, operator facts
and the D-finiteness transfer.

- §1: matched $d_0=1-q-s$, $d_n=B_n=(1-q)^2-sq^n(1+q)$, $b_n^2=s^2q^{2n+2}$ and prefactor
  $1-q^2=1-s^4$ with the source's Corollary 8.19 (pp. 43–44, $s=(1-\sqrt{1-4x^2})/(2x)$, i.e.
  $x=s/(1+s^2)$). Truncation/Schur-complement argument and analytic Fredholm on $|s|<1$
  ($J-AI$ compact since $d_n-A,b_n\to0$; $A\ne0$; $J(0)=I$). **OK.**
- §2: recomputed $J=A(I-K)$ entrywise by hand ($A-As/(1+s)-s^3=1-s-s^2=d_0$). Positivity,
  strictly positive form derivative, no cross terms on $e_2,e_4,\dots$, diagonal $\to\infty$.
  Distinctness of crossings: a common crossing for $m\ne m'$ would make eigenvalue 1 double,
  contradicting the one-dimensional kernel (tridiagonal recurrence, $b_n\ne0$). **OK.**
- §3: Kato continuation of a simple isolated eigenvalue, $\lambda'(s_0)=\langle v,K'v\rangle>0$,
  $P(s_0)_{00}=|v_0|^2>0$ ⇒ simple pole, residue sign negative (rechecked). Finite-singularity
  criterion + rational substitution; bivariate → $y=1$ specialization after dividing out the
  common power of $(y-1)$ (valid in the domain $\mathbb Q[y][[x]]$). **OK.**
- §4 (strengthening, not needed for the ranked claim): rechecked $R=1/(1+\sqrt y)$ as the
  double root, monotonicity of $1/x+(1-y)x$ on $(0,R)$, $\sqrt q=\sqrt y\,x/(1-xu)\in(0,1)$, the
  Jacobi data against Theorem 8.18 (p. 42), diagonal limits $\to-2y$, essential spectrum
  $\{A\}$, $A>0$; count-changes-by-one argument. The displayed rewrite of $F$ verified with
  sympy (difference simplifies to 0). **OK.**

Scratch sanity checks (not bundled): brute force of $\mathrm{In}_n(4321,4231)$ with descents
for $n\le9$ reproduces the source's Remark 8.16 polynomials, and $F(s/(1+s^2))$ from the
truncated CF matches brute force through $s^9$; a $400\times400$ truncation of $K(s)$ has its
count of eigenvalues $>1$ increase at $s\approx0.560,0.684,0.742,0.777,\dots$. The first
crossing corresponds to $x\approx0.4258=1/2.348$, matching the dominant simple pole
$1/\mu_1$, $\mu_1\approx2.3482$, recorded from differential approximants in OEIS A399659.

## 3. Edge cases and hypotheses

$y=0$ is rational (noted in file). Crossings accumulate only at $s=1$ ($x=1/2$), inside the
disk where continuation is single-valued. The pole points must be away from zeros of $A$,
$1-s^4$ (true on $(0,1)$). For §4, positivity of $P$, $\sigma$, $1-C$ on $(0,R)$ checked.

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| Barnabei–Castronuovo–Silimbani arXiv:2609.39952v1, Q 8.17, Thm 8.18, Cor 8.19, Rem 8.16 | question; continued fractions | opened and read (pp. 41–44) |
| Flajolet–Gerhold–Salvy, EJC 11(2) 2005, arXiv:math/0501379, Thm 1 | D-finite ⇒ finitely many singularities | opened, Thm 1 located (added by review) |
| Analytic Fredholm theorem (Reed–Simon I, Thm VI.14); Kato Ch. VII | meromorphic inverse; analytic simple eigenvalue | standard textbook results |
| OEIS A399659 | sequence, numerical pole location | opened |

## 5. Prior work

Queries: arXiv API `all:Silimbani` (source is the newest of their papers; nothing later),
`all:"4321" AND all:"4231" AND all:involutions`, `all:involutions AND all:"D-finite"`,
`abs:"non-D-finite" AND abs:"continued fraction"`, `abs:"Jacobi matrix" AND abs:"D-finite"`
(no relevant hits); Semantic Scholar citations of arXiv:2609.39952 (none); web searches
"involutions avoiding 4321 and 4231 generating function not D-finite proof" and "continued
fraction generating function non-D-finite infinitely many poles Jacobi operator…"; OEIS
search of 1,1,2,4,8,18,38,87,192,440 (A399659, says "conjectured not to be D-finite").
Closest method: Zinn-Justin arXiv:2608.09078 (Aug 2026) proves non-D-finiteness of
Av(4123,4231,4312) via $q$-difference equations and infinitely many poles — different class
and different route. Classification NO-EARLIER-MATCH. GitHub search not reachable from this
environment.

## 6. Reproducibility

No computation is used by the proof; nothing bundled; the file now says so. Scratch checks
above took < 1 min.

## 7. Changes made

- bfcd734 [Wave 20.4] Add self-contained statement and source quote
- 2572947 [Wave 20.4] Credit the singularity criterion and related work; add reproducibility note

## 8. Open gaps and coordinator requests

None. Catalog/ranking text is accurate; no change requested. Rank 42 looks reasonable (a
fresh, explicitly posed open question answered by a clean argument).

## Addendum (11 December 2026): Zenodo comparison

Z. He, Zenodo 10.5281/zenodo.24700524 (record created 1 December 2026, 00:51 UTC, before this
repository's first commit), Theorem 1, answers both clauses of Question 8.17 with the same
tridiagonal-resolvent and eigenvalue-crossing argument, including infinitely many simple poles of
$F(s/(1+s^2),1)$ on $(0,1)$. The entry's §4 (every fixed real $y_0>0$) is not in the record. The
verdict is unchanged; the prior-work class is now KNOWN-RESULT. The comparison is recorded in `review/notes/zenodo-compare-reviewed.md`.
