# Referee report on `shadow-petty-compact/PROOF.md`

*AI-generated review of an AI-generated research draft. Not peer reviewed. The reviewed folder was not edited.*

## Verdict

I rederived every step and found no mathematical error. The corrections needed concern attribution and novelty.

| part | proof | novelty |
|---|---|---|
| A, inequality (1), any finite `μ` | correct | **Known.** Abas [arXiv:2612.37526](https://arxiv.org/abs/2612.37526): Theorem 5 for positive continuous weights and **Proposition 11.1 for every finite even measure not carried by a great subsphere**, which is the full generality of (1). The draft cites only Theorem 5. The transport proof is a different proof. |
| A, equality, density `>0` a.e. | correct | Abas's Theorem 5 has the same conclusion for *positive continuous* densities. The extension to integrable densities positive a.e. is not there. I found no other source. Modest extension. |
| B | correct | **Known**: Abas, Theorem 6 (the draft says so). |
| C | correct | Not found stated for `n ≥ 3`. But it is a **three-line corollary of two earlier preprints**: Milman–Yehudayoff, Remark 8.2, plus Karasev–Petrunin–Plakhov [arXiv:2606.10608](https://arxiv.org/abs/2606.10608) (June 2026), Theorem 1.1 and Corollary 1.2. See point 4. Theorem A is not needed. |
| D | correct | Not found for `n ≥ 3`. For `n=2` it is Milman–Yehudayoff's body `K̃`. It is equivalent, by convex duality, to Abas's Proposition 11.1. This is the most original statement in the draft. |
| E | correct | **Essentially known.** For convex bodies it is Milman–Yehudayoff, **Remark 7.7, formula (7.7)**, with the same proof and the same exponent. The compact case is that remark with Abas's Theorem 6 in place of Petty's inequality. For `k=1` it is weaker than Milman–Yehudayoff's Theorem 8.1. |

The label PARTIAL is right: `A_k(K) ≥ A_k(B_K)` for `2 ≤ k ≤ n−2` is not touched.

### Changes I ask for
1. E: cite Milman–Yehudayoff Remark 7.7 and call E an immediate extension of it. "Not found stated" should not suggest novelty.
2. A: cite Abas's Proposition 11.1 for general `μ`.
3. C: say that it follows from Karasev–Petrunin–Plakhov. The draft credits them only with the inequality; their Theorem 1.1 also contains the equality case for compact sets, which is all that C uses.
4. D: mention the case `n=2` (`K̃`) and the equivalence with (1).
5. Say that Gardner's own status report treats `i=1` as settled by the inequality alone (point 4).

## 1. Theorem A, equality case

*Step 1.* Equality in (1) forces equality in `∫_K p_u ≤ 2ψ_K(u)` for a.e. `u`, hence on a.e. line meeting `K`. The derivative of the
nondecreasing function `σ∘w'` on `int I` has total mass at most 2. Its density over `ℓ∩K` already has mass 2. So its jump part, its
Cantor part and its density off `K` vanish. Since `σ'>0`, the same holds for `w''`. Correct.

*Step 2.* I checked it as follows.
- `D²ψ` is a Radon matrix measure on `Ω`, `D²ψ=Mν`, `M ≥ 0`, `tr M=1`. Testing against `φ∈C_c^∞(Ω)` and using Fubini gives
  `(u·Mu)ν=∫_{u^⊥}w''_{ℓ_y}dy`, first on test functions, then on Borel sets.
- `Σ` can be taken Borel and Lebesgue null, so a.e. line meets it in a null set of the line. As `w''` is absolutely continuous on a.e. line
  meeting `K`, with density zero off `K`, it gives mass zero to `A∩ℓ`. This includes the part of `Σ` outside `K`, which lies in `Ω∖K`.
- `{(u,x): x+Ru meets K}` is closed, so Tonelli applies to `∫∫1_A(x)1_{G_u}(x)(u·M(x)u)dν(x)du=0`. For `ν`-a.e. `x∈A` the
  form vanishes for a.e. `u∈Θ_x`.
- `Θ_x` has positive measure: write `|K|>0` in polar coordinates about `x`. A quadratic form that vanishes on a set of positive measure of the
  sphere is zero, against `tr M=1`. Hence `ν(A)=0`.

It is essential that only lines meeting `K` are used, and the draft respects this. Correct.

*Steps 3 and 4.* `∇ψ` is locally bounded and in `W^{1,1}_loc`, `∇H` is smooth, so the chain rule gives `DT=PQ` a.e. The equality case of
AM–GM gives `P^{1/2}QP^{1/2}=cI`, so `PQ=cI` on `K`, and `DT=0` off `K`. Then `c∂_i1_K=∂_j∂_iT_j=0` for `j≠i`; this uses `n ≥ 2`. An open convex
subset of full measure in the open convex set `int Z_μ` equals it. The rest is as written. Correct.

The hypothesis on the density cannot simply be dropped. For `K=U^n`, `U` two disjoint intervals, and `μ` equal atoms on the axes, (1) is an
equality with `K` disconnected (Abas notes this; test T3 reproduces ratio 1).

*Inequality part.* Also checked: `∇H` maps onto `int Z_μ`; `tr(PQ)=∫p_u dμ`; a second-order expansion of a convex function of one variable at
a point implies that `w'` is differentiable there; the increase of `σ∘w'` is at most 2 whatever the number of components of `ℓ∩K`.

## 2. McCann's equation with a target density on all of `R^n`

No problem. McCann's change of variables theorem (Adv. Math. 128 (1997), Theorem 4.4) is for two arbitrary absolutely continuous probability
measures on `R^n`, with no condition on supports or moments. It gives a.e. on the source `f(x)=g(∇ψ(x))det D²ψ(x)`, with the Aleksandrov Hessian and
`D²ψ` invertible. Here `g=det D²H/|Z_μ|` is smooth and positive everywhere, with total mass one because `∇H` is a bijection onto
`int Z_μ`. The constant `|Z_μ|/|K|` is right. (I recalled this theorem; I did not reopen the paper.)

## 3. The Lagrange multiplier in Theorem D

Correct. The problem maximises the concave functional `S ↦ |L_S|^{(n−1)/n}` (Kneser–Süss) over even surface area measures `S`, subject to the affine
constraint `½∫|u·v|dS(v) ≤ g_j(u)` in `C(S^{n−1})`. The positive cone there has interior points. A small ball is a strict Slater
point because `g_j ≥ ψ_K ≥ |K|/diam K > 0`. The standard theorem then gives a finite nonnegative multiplier `μ` with the displayed
inequality. I also checked:
- existence of the maximiser (`|L| ≤ r·S(L)` for the inradius `r`, and bounded shadows bound the diameter once `r` is bounded below);
- the cylinder test: volume of order `t`, shadows of constant order for `u ⊥ v`, also for `n=2`;
- `½∫h_{Z_μ}dS_L=(n/2)|L|^{(n−1)/n}|Z_μ|^{1/n}` for a dilate `L` of `Z_μ`, so (1) gives `|L_j| ≥ |K|`;
- the limit: `ψ_{L_j}→ψ_{L_∞}` pointwise and `g_j↓ψ_K` everywhere, so the conclusion holds for **every** `u`. Shrinking is harmless.

Conversely D implies (1), since `2∫ψ_K dμ ≥ 2∫ψ_L dμ=nV(L,…,L,Z_μ) ≥ n|L|^{(n−1)/n}|Z_μ|^{1/n}`. So D and the inequality in A are equivalent. D and Petty's inequality for
convex bodies also give B without the centroid inequality for non-convex star bodies.

## 4. The sources

**Milman–Yehudayoff** (arXiv v4 text read).
- §8.1: "In [28, Problem 9.4], Gardner asks whether it would be possible to extend Lutwak's Conjecture 1.2 to arbitrary compact sets."
- Theorem 8.1: the inequality for `k=1` and arbitrary compact sets, through `K̃`.
- Remark 8.2: equality in the chain forces `K̃` to be an ellipsoid and `|K̃|=|K|`; "Utilizing the first equality is non-trivial, see [21], and so we
  leave the analysis of equality for another occasion." The draft reports this correctly. ([21] is Christ, arXiv:1706.02778, on equality in
  Brascamp–Lieb–Luttinger; it is for finite families under genericity hypotheses and does not state C.)
- Remark 8.3: they do not know how to treat `k>1`, including `k=n−1`. They announce the case of exponent 0 (`Q_{k,0}`) for compact sets, "will
  be verified elsewhere". E implies that announced statement, by Jensen.
- Remark 7.7, (7.7): `I_{k,−(k+1)}(K) ≥ 1` for convex `K`, "without relying on Theorem 1.3 and only using Petty's inequality". This is E, with the
  same chain. §8.2 mentions "the wrong power −(k+1)" again.

**Abas** (read: introduction, §§11–12, statements). Theorem 1: equality for the mean shadow, Borel sets. Theorem 5: (1) for
positive continuous weights, with equality iff `|E△C|=0` and `|π_uE∖π_uC|=0` a.e., `C` homothetic to the zonoid, and `C⊂E` for compact `E`. Proposition
11.1: (1) for all finite even spanning measures. Theorem 6: the case `k=n−1` with equality. He writes that Milman–Yehudayoff "left equality for lines
open" and does not settle it for `n ≥ 3`; for `n=2` his Theorem 6 is the line case. D and E are not in his paper. His open questions ask what rigidity
survives for densities vanishing on a set of positive measure; the draft does not answer that.

**C from the earlier papers.** By Remark 8.2 and an affine map, `|P_θK|=2r` for a.e. `θ` and `|K|=κ_nr^n`. In the notation of
Karasev–Petrunin–Plakhov, `r_1(K)=r_n(K)=r`. Their Corollary 1.2, `r_1 ≥ r_2 ≥ … ≥ r_n`, gives `r_{n−1}(K)=r`. Their Theorem 1.1 then
says that `K` contains a ball of radius `r` and the rest has volume zero. This proves C. Their paper predates Abas's and, like his, is an unrefereed
preprint; the draft's route through Theorem A is independent of both, which has some value.

**Gardner's wording.** I could not obtain the book's text (Google Books refused the query, quota). Best available:
- Milman–Yehudayoff's sentence above, and Abas: "asked whether the affine quermassintegral inequalities conjectured by Lutwak extend to arbitrary compact
  sets".
- [Gardner's update 3.0](https://faculty.gardner.wwu.edu/Update%20Version%203_0.pdf), p. 48: "Milman and Yehudayoff [209, Theorem 8.2]
  provide an affirmative answer when i = 1, … they comment on the possibility of similarly extending their results for convex bodies to compact sets when
  1 < i ≤ n − 1, but leave these cases open." His summary list has "Problem 9.4 (when i = 1)" under "Solved in significant special cases".

So **equality for `k=1` is, on this evidence, not an open part of Problem 9.4**; Gardner counts `i=1` as answered by the inequality. The open question that C
settles is the one in Remark 8.2. Lutwak's conjecture does include "equality iff ellipsoid", but that wording is false for compact sets (add a point),
so an equality clause for Problem 9.4 would in any case need a reformulation like C.

## 5. Definitions

`|P_FK|` is the `k`-dimensional measure of the projected set, not the Euler-characteristic version of Remark 8.3 and not the
boundary integral of Zhang, Wang and Lin, which counts multiplicity. This agrees with Milman–Yehudayoff and Abas. For `k=1` it is the length of
the projection, not the width; `K̃` is defined with this length. `{(F,y): y∈P_FK}` is closed, so `F↦|P_FK|` is upper semicontinuous and
measurable. The shadows are bounded below by a positive constant when `|K|>0`. The draft drops the factor `κ_n/κ_k` of `Φ_k`, which
cancels in `A_k(K) ≥ A_k(B_K)`.

## 6. Theorem C

- *If*: `|K|=|C|` and equal shadows a.e. give `A_1(K)=A_1(C)=A_1(B_K)`. Correct.
- *Only if*: `|P_θTK|=|T^tθ||P_{θ'}K|` with `θ'=T^tθ/|T^tθ|`, and `θ↦θ'` preserves null sets, so the reduction to a ball is
  legitimate. Fubini on pairs `θ ⊥ u`, and Theorem 8.1 in dimension `n−1`, give `ψ_K(u) ≤ κ_{n−1}r^{n−1}` for a.e. `u`; (1) with uniform `μ`
  gives the reverse on average. Equality in (1) follows, and Theorem A applies. For `n=2` the middle step is trivial.
- "A.e." is needed. Add to a ball a far purely unrectifiable planar Cantor set of finite length. Its line shadows are null for a.e. direction in the
  plane, but in some directions it projects onto an interval, so the shadows differ in an exceptional null set of `θ`.
- Examples: ball plus a point, equality (every line shadow changes by a null set). Ball plus a far segment, strict (T1: 1.02 for length 0.1). Ball minus a small open ball, same
  line shadows and smaller volume, strict (T1: 1.0003 for radius 0.1). Two balls, strict (≥ 1.10). All agree with C.

## 7. Theorem D

- Two unit balls in `R^3` at distance `D ≥ 2`: the ellipsoid with semi-axes `1,1,2` along the axis has the same volume, and its shadows are dominated in every direction
  (T2). The bound is attained in the axis direction and at right angles to it, so this is a real test.
- Thin shell: the ball of the same volume works, since the shell has the shadows of the full ball.
- Shephard's problem: counterexamples are pairs of convex bodies with `ψ_K ≤ ψ_L` and `|K|>|L|`. D only asserts that *some* convex `L` with `|L|=|K|` lies below, so there is no conflict.
  For convex non-symmetric `K`, the Blaschke body of `K` has the same shadows and at least the same volume, in agreement with D.

## 8. Theorem E

In dimension `m=k+1` Theorem B has inner exponent `−(k+1)` and volume exponent `−(m−1)=−k`. Jensen from `−k` to `−(k+2)` is in the right
direction, and `−(k+2)` is the exponent of the induction hypothesis at `k+1`. The bookkeeping is correct. E is Theorem B plus Jensen and nothing more. It is new content only for `n ≥ 4`,
`2 ≤ k ≤ n−2`, `K` not convex. The draft gives no equality case for E. It does not approach exponent `−n`; Milman–Yehudayoff say that bootstrapping of this kind does not seem able to.

## 9. Numerical tests (floating point only)

`python review_checks.py` (numpy, about 15 s). Observed:
- T1 line shadows in `R^3`: ratios as in point 6; two balls 1.10 to 1.59.
- T2: `min(ψ_K−ψ_L) ≥ 0` for `D=2, 2.5, 4, 50`.
- T3 near-extremal data in (1): eight cubes, directions near the axes: ratio 1.0000, 1.057, 1.30, 1.51 as the directions are tilted further. This is much sharper than the draft's random test (minimum 1.2055).
- T4, `R^4`, `k=2`, two balls: ratios ≥ 1.18 for exponent −3 and ≥ 1.16 for the open exponent −4.
- T5: constants in B are right for the ball and two ellipsoids.

The author's `check_shadows.py` reruns and gives 1.2055 as stated.

## Literature search

Queried: arXiv API (affine quermassintegrals, mean shadow, Petty projection inequality, Brascamp–Lieb–Luttinger, Loomis–Whitney), zbMATH Open API, Crossref, OpenAlex (28 recorded citations of
Milman–Yehudayoff, titles checked), Zenodo (only Abas's paper), general web including 2026, web search restricted to hexagonmath.org (nothing relevant). Looked at for overlap by keyword search, not read in full: arXiv 1902.09076,
2501.00253, 2503.00949, 2503.21494, 2604.26828, 2608.24081, 2610.05890, 1706.02778. arXiv 2610.05890 has a non-sharp averaged Loomis–Whitney inequality for compact sets. I found none of C, D, E
stated for compact sets. The finite-perimeter Petty inequalities (Zhang, Wang, Lin) bound the integral with multiplicity and do not imply B, C or D.

Not reached: Semantic Scholar citation lists (rate limited for two of three queries), some Crossref and OpenAlex queries (rate limited), Google Books, MathSciNet, the text of Gardner's book. The search for D is
the weakest: such a duality statement could be in an older convexity paper under a different name.

## Not checked

The proofs in Abas and in Karasev–Petrunin–Plakhov (statements only, plus Abas's proofs of Proposition 11.1 and Theorem 6 and an outline of the equality argument in the latter); the classical theorems used as black boxes
(McCann, Aleksandrov, Kneser–Süss, Busemann–Petty, Petty's equality case, Milman–Yehudayoff's convex theorem).
