> **ID:** `Wave 51.7` · **Category:** Result on Externally Posed Problem
> **Field:** Number theory and additive combinatorics · **Source Year:** 2025
> **Target / Source:** [Aragão–Chapman–Ortega–Souza Conjecture 6.4](https://doi.org/10.1007/s00493-025-00183-x)
> **Verification Status:** ✅ Lean 4 kernel verification of the matching upper bound, the exact threshold $I(4)=41$, and the strict interval/discrete gap. The kernel checks the quarter-grid resolution certificate and both lower-bound colourings. [Lean scope and replay](../../../formalization/SCOPES.md).
> **Scope & Prior-Work Credit:** Aragão–Chapman–Ortega–Souza (2025) already establish S*(4)=41, S(4)=45, and interval lower bound 41; retained contribution is the matching upper bound I(4) <= 41.
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed.
> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/wave-51-7.md)

---

# The interval Schur conjecture fails at four colors

## Setup, definitions and the source conjecture

Source: L. Aragão, J. Chapman, M. Ortega and V. Souza, *On the number of monochromatic solutions to multiplicative equations*, Combinatorica 45 (2025), no. 6, article 64; arXiv:2311.18742v2, §4.1–4.2 and §6.3. All colourings are arbitrary maps (no measurability or interval structure is assumed), and in "a solution of $`x+y=z`$" the summands may coincide ($`x=y`$ is allowed), exactly as in the source.

```math
S(r)=\min\{N\in\mathbb N:\ \text{every }r\text{-colouring of }\{1,\dots,N\}\text{ has a monochromatic }x+y=z\},
```

```math
I(r)=\inf\{T\in\mathbb R:\ \text{every }r\text{-colouring of the real interval }[1,T]\text{ has a monochromatic }x+y=z\text{ with }x,y,z\in[1,T]\},
```

```math
S^*(r)=\min\{N:\ \text{every }r\text{-colouring of }\{1,\dots,N\}\text{ has a monochromatic solution of }x+y=z\text{ or of }x+y+1=z\}.
```

Known values: $`S(1),\dots,S(4)=2,5,14,45`$ (the source §4.1). The source proves $`S^*(r)\le I(r)\le S(r)`$ for every $`r`$ (Lemma 4.2), $`S^*(r)=I(r)=S(r)`$ for $`r\le3`$ (Lemma 4.3), and reports by computer search that $`S^*(4)=41`$ (§4.2, 576 optimal colourings of $`[40]`$). Its Conjecture 6.4 (§6.3 of arXiv v2; the journal numbering was not checked, the version of record being paywalled) reads: "For all $`r`$, we have $`I(r)=S(r)`$." The conjecture is still listed as open (Conjecture 3.25) in M. Ortega's PhD thesis *Arithmetic patterns in unstructured sets* (UPC Barcelona, June 2026).

*How a finite computation bounds $`I(4)`$.* If the integers $`\{4,5,\dots,164\}`$ admit no 4-colouring without a monochromatic $`x+y=z`$, then neither does the grid $`G=\{k/4: 4\le k\le164\}\subseteq[1,41]`$ (multiply by 4), so every 4-colouring of $`[1,41]`$, restricted to $`G`$, contains a monochromatic solution inside $`[1,41]`$. Hence $`T=41`$ belongs to the set in the definition of $`I(4)`$ and $`I(4)\le41`$. Conversely, if $`[1,41)`$ has a 4-colouring with no monochromatic solution, then so does $`[1,T]`$ for every $`T<41`$, so no $`T<41`$ is in that set and $`I(4)\ge41`$.

## Theorem

**Theorem.** In the convention of [Aragão–Chapman–Ortega–Souza, Combinatorica (2025), Conjecture 6.4](https://doi.org/10.1007/s00493-025-00183-x), the continuous threshold satisfies $`I(4)=41<45=S(4)`$. In particular four colors refute the claim $`I(r)=S(r)`$ for every $`r`$, and four is the first failing color count (the paper proved equality for $`r\le3`$).

The upper bound is a finite, exhaustive proof, not sampling: the obstruction is the quarter-step grid $`1,5/4,3/2,\ldots,41`$. On multiplying by four, there is no four-coloring of integers $`4,\ldots,164`$ avoiding all monochromatic equations $`x+y=z`$, allowing $`x=y`$. The direct Boolean SMT model of this full interval and the native recursive proof independently returned UNSAT. The coarser $`[2,84]`$ certificate below gives $`I(4)\le42`$ independently.

## Exact quarter-grid proof

In the grid $`[4,164]`$ every even-color restriction, divided by two, is a valid coloring of $`[2,82]`$; restricting again to evens and dividing gives a Schur-free coloring of $`[1,41]`$. The replay first enumerates canonical colorings of this last interval and finds 74,484. The ordinary sum-mask recurrence in the next section proves this enumerator exhaustive.

More generally for a scaled domain $`[a,b]`$ with even $`a`$, once its evens are colored, the forbidden combinations on the remaining odds are exactly the following: at odd $`x`$, disallow the color of $`2x`$ if $`2x\le b`$; at odd $`x<y`$, disallow their common color if it is the color of $`y-x`$ when $`y-x\ge a`$, or of $`x+y`$ when $`x+y\le b`$. No other parity profile is possible. Use this rule to list every extension to $`[2,82]`$ of the scaled integer coloring, then to test every resulting extension on $`[4,164]`$. The native code uses 128-bit masks for the odd positions and exact arithmetic throughout. It finds 10,496 half-grid colorings under the canonicalization inherited from the integer vertices, and all are rejected on the quarter grid. There is no assumption of piecewise constant coloring in this upper bound: the points are a restriction of any hypothetical coloring.

Replay the exact upper bound:

```bash
g++ -std=c++17 -O3 checks/check-interval-schur-quarter.cpp -o /tmp/check-schur-quarter
/tmp/check-schur-quarter
```

## Exhaustive certificate and completeness

Every allowable coloring of the scaled evens $`2,4,\ldots,84`$, divided by two, is a Schur-free coloring of $`1,\ldots,42`$. Relabel the colors in order of their first appearance on the evens. Assign the even labels (in divided notation $`j=1,\ldots,42`$) in order. Within each color maintain the set of members and the set of all sums of two assigned members, with repetitions. A label $`j`$ cannot be assigned a color whose sum set already contains $`j`$. Conversely, there are no other triplets that become fully determined by this step: in any equation of positive integers the largest element is the sum. When $`j`$ is assigned, add $`j`$ and all sums of $`j`$ with the current members, including $`j+j`$, to the respective sets. The mask routine implements these literal sets; bits above 63 can be dropped because only labels at most 42 will be tested. The color-label rule branches to all used labels and the next unused one, so it loses no coloring. The enumeration finds 65,901 canonical valid even colorings.

For each even coloring, write $`c(j)`$ for the color of scaled integer $`2j`$. The remaining equations reduce to these unary and equality-forbidden binary conditions on odd integers:

* For each odd $`x`$ with $`2x\le84`$, the color $`c(x)`$ is forbidden at $`x`$.
* For odd $`x<y`$, the equal color $`c((y-x)/2)`$ is forbidden at the pair, because $`2((y-x)/2)+x=y`$ and $`y-x\ge2`$.
* For odd $`x<y`$ with $`x+y\le84`$, the equal color $`c((x+y)/2)`$ is forbidden at the pair.

These exhaust the parity possibilities outside the all-even equations. Assign odd variables using any order, trying every allowed color and deleting that color from each unassigned neighbor with the corresponding prohibition. An empty domain refutes the branch; crossing an already assigned neighbor causes no lost test because it removed the color from the current domain when first assigned. Induction on the unassigned set shows that the recursion succeeds precisely if the fixed even coloring extends. It rejects all 65,901 cases. The native checker is standalone (standard C++17 and no solver); the direct Boolean SMT model in the screens is an independent reproduction: variables encode colors on each of the 83 points, with the three negated color literals for every Schur triple and color, using only two distinct literals when $`x=y`$.

Replay from the wave directory:
    
```bash
g++ -std=c++17 -O3 checks/check-interval-schur.cpp -o /tmp/check-interval-schur
/tmp/check-interval-schur
python checks/check-interval-schur-lower.py
```

## Lower bounds and relation to prior work

An explicit coloring of $`j=1,\ldots,40`$, in order, is
    0110220220110330330110330330110220220110
for which no same-color $`x+y=z`$ or $`x+y+1=z`$ occurs on those indices, checked by the small independent Python witness verifier. Color each interval $`[j,j+1)`$ with the color of $`j`$ in this word. The floor of a real sum is the sum of the floors or one more, so this colors $`[1,41)`$ as needed (a monochromatic real solution $`x+y=z`$ in $`[1,41)`$ would give a monochromatic solution of $`\lfloor x\rfloor+\lfloor y\rfloor=\lfloor z\rfloor`$ or $`\lfloor x\rfloor+\lfloor y\rfloor+1=\lfloor z\rfloor`$ in $`\{1,\dots,40\}`$). This is the construction in the proof of Lemma 4.2 of the source; the word is the case $`x=v=y=z=t=u=R`$, $`w=s=B`$ of the source's display (4.7) with $`R,B,G,P=0,1,2,3`$. This lower bound $`41`$ also follows from the prior Abbott–Hanson inequality in Theorem 6.3 of the source; it is not presented as new. Their integer Schur convention $`S(4)=45`$ is prior. The witness script includes an integer four-coloring of $`[1,44]`$ as a direct sanity check for the strict inequality (the familiar upper $`S(4)\le45`$ is not needed to refute equality). Exact DOI/conjecture/title and public proof-repository checks found no earlier same-scope counterexample at admission. The bounded-interval Schur ratio project found on GitHub studies Schur polynomials, not this equation.

## Prior work and what is new

- *Prior (source).* Definitions of $`I(r)`$, $`S^*(r)`$; $`S^*(r)\le I(r)\le S(r)`$ (Lemma 4.2, whose proof is the floor-colouring argument above); equality for $`r\le3`$ (Lemma 4.3); $`S^*(4)=41`$ by computer search, hence $`41\le I(4)\le45`$ (§4.2); Conjecture 6.4. The bound $`S^*(4)\ge41`$ also follows from Abbott–Hanson's inequality $`S^*(r+t)\ge2S(r)S^*(t)-S(r)-S^*(t)+1`$ (source Theorem 6.3, quoting Abbott–Hanson [1, Theorem 4.1]) with $`r=3`$, $`t=1`$: $`2\cdot14\cdot2-14-2+1=41`$.
- *Prior (classical).* $`S(4)=45`$ (a 1960s computer result of Baumert, cf. Golomb–Baumert, *Backtrack programming*, J. ACM 1965; quoted in the source §4.1 — the reference was not re-opened in this review). Only $`S(4)\ge45`$, witnessed by the bundled colouring of $`[1,44]`$, is used.
- *New here.* The matching upper bound $`I(4)\le41`$, by the exhaustive finite obstruction on the quarter grid $`\{1,\tfrac54,\dots,41\}`$, hence $`I(4)=41<45=S(4)`$ and Conjecture 6.4 fails at $`r=4`$. No earlier determination of $`I(4)`$ or disproof of Conjecture 6.4 was found (searches in the verification report); the conjecture is still stated as open in Ortega's June 2026 thesis.

## Reproducibility

The upper bound $`I(4)\le41`$ is **THEOREM-CRITICAL** computation: it rests on the finite statement "the integers $`4,\dots,164`$ have no 4-colouring without a monochromatic $`x+y=z`$ ($`x=y`$ allowed)". It is established by two independent methods, both bundled:
1. [`checks/check-interval-schur-quarter.cpp`](checks/check-interval-schur-quarter.cpp) — the layered exhaustive search described above (integers, then half-integers, then quarter-integers); about 2 s.
2. [`checks/check-interval-schur-z3.py`](checks/check-interval-schur-z3.py) — added in the 2026-12 verification campaign: a direct Boolean encoding of the whole interval solved by z3, with the control instance $`[4,163]`$ (the quarter grid of $`[1,41)`$) returning SAT with a verified model; a few minutes.

[`checks/check-interval-schur.cpp`](checks/check-interval-schur.cpp) (the weaker $`I(4)\le42`$ via $`[2,84]`$) is a further cross-check, and [`checks/check-interval-schur-lower.py`](checks/check-interval-schur-lower.py) verifies the explicit lower-bound and $`[1,44]`$ witnesses (both SANITY-level for the theorem, since the lower bound is prior). Exact commands, expected outputs and runtimes: [`checks/REPLAY.md`](checks/REPLAY.md).
