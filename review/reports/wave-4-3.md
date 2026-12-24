---
id: Wave 4.3
rank: 52
path: results/graphs-and-algorithms/wave-4-3-q4-unrestricted-inducibility/PROOF.md
date: 2026-12-11
verdict: VERIFIED
correctness_basis: Lean
scope_change: none
prior_work: NO-EARLIER-MATCH — Dossou-Olory–Wagner DMTCS 2019 leave J(Q4) open (bound I3 only); nothing later found
replay: PASS
computation_role: THEOREM-CRITICAL
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: Lean's unrestricted_half states exactly limsup density of Q4 = 1/2 over all rooted hosts (with a recursive shape recognizer); the Bernstein certificate replays; edits add definitions, the source quote and location, replay role and credit for the copy-count recursion.
---

## 1. Statement reviewed

$J(Q_4)=1/2$, where $Q_4$ = root with branches (leaf, $S_3$) and $J$ is the limsup over all
topological trees of the fraction of 4-leaf subsets inducing $Q_4$. Source: Dossou-Olory–Wagner,
*On the inducibility of small trees* (arXiv:1811.12010v3, DMTCS 21(4) 2019 #13), §2: "the 4-leaf
ternary tree Q4 is the only one for which we are yet to determine an exact inducibility. What
is the inducibility of Q4 (at least in ternary trees)?"; abstract: "the only tree among 4-leaf
topological trees for which the inducibility is unknown". $J(Q_4)$ is that question; the
ternary-host $I_3(Q_4)$ (their Theorem 2 bounds) is excluded, as the scope line says.

**Lean.** `KiwiLean.Wave4_3Bridge.unrestricted_half`: (∀ε>0 ∃N≥4 ∀ host H with ≥N leaves,
`H.density ≤ 1/2+ε`) ∧ (∀N ∀ε>0 ∃H with ≥max 4 N leaves, `1/2-ε < H.density`). `Host` = rooted
trees with any positive outdegree (unary nodes allowed — a superset of topological trees for
the upper bound; witnesses are two stars, genuinely topological); `density` = ordered distinct
quadruples satisfying `qEvent` / all ordered distinct quadruples. `qEvent`/`starEvent` are
recursive recognizers: 3-star = three leaves in pairwise different branches (or recursively in
one branch); Q4 = all four recursively in one branch, or exactly one outside the branch of the
other three which form a 3-star there. I checked these encode "induces $Q_4$". With $J$ defined
as limsup (source, §1), the two conjuncts give $J(Q_4)=1/2$. Lean statement = entry's theorem;
badge text accurate.

## 2. Correctness

Basis `Lean`. Coherence checks: recomputed with SymPy the identity
$(L(w)-\phi(w)-g_w(x))/t=$ the displayed polynomial (difference 0), $B'(w)=w(4w-3)^2$,
$B(3/4)=\phi(3/4)$, $B(1)=1/2$; two-star density $2\cdot4\cdot2^{-4}=1/2$. Not re-read line by line.

## 3. Edge cases and hypotheses

Leaf base case, unary nodes (handled in Lean), finite hosts with arbitrary branch counts.
Sampling with replacement vs without: the $O(1/n)$ correction (Lean: `1/2 + 6/n`).

## 4. Cited results

| Citation | Use | Verified |
|---|---|---|
| Dossou-Olory–Wagner arXiv:1811.12010 | question, $I_3$ bounds, two-branch copy count (§5) | opened and read |
| Dossou-Olory–Wagner arXiv:1802.06696 (Quaest. Math. 2019) | $J(S)$, Theorem 3 (limit exists) | opened, theorem located |

## 5. Prior work

Queries: arXiv `ti:inducibility`, `abs:"inducibility" AND abs:tree`, author search; web search
"inducibility of the tree Q4 topological trees 1/2 …". Opened and grepped for Q4/1/2:
1811.11235 (Further results on d-ary trees), 1802.06696, 2102.02010 (Chan–Král'–Mohar–Wood,
universality), 2404.12838 (Brosch–Puges, flag algebras for binary trees). None determines
$J(Q_4)$. GitHub not reachable. `NO-EARLIER-MATCH`.

## 6. Reproducibility

Lean closure: `formalization/KiwiLean/Wave4_3Closure.lean` adds the explicit `Host.Topological` no-outdegree-one predicate and proves both tail bounds over that exact ranked host class, with topological two-star witnesses. `formalization/replays/check-wave4-3.sh` rebuilds all three local modules from empty local oleans with warnings as errors and `--error=hasSorry`; all 25 axiom reports use only `propext`, `Classical.choice`, and `Quot.sound`, and the witness theorem is axiom-free. See `formalization/WAVE4-3-SCOPE.md`.

`python3 checks/check_q4_certificate.py` from the entry folder: exit 0, 0.02 s, output
`0 0 19/384`, `0 1 19/128`, `1 0 43/768`, `1 1 849/2048` (matches the table and the baseline).
Code read: patch reparametrisations $t=(i+X)/8$, $z=1+3(j+Y)/2$ correct; polynomial matches the
display; degree bound asserted; Bernstein conversion formula standard; exact `Fraction`
arithmetic; strict positivity asserted. THEOREM-CRITICAL for the written proof (Lean is
independent of it). Added the command, expected output and role to the file.

## 7. Changes made

- 1062a5a [Wave 4.3] Add precise statement, source quote, replay line and prior-work credit

## 8. Open gaps and coordinator requests

None. Rank 52 reasonable (small but genuinely open case, cleanly settled).
