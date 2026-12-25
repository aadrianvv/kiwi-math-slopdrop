> **ID:** `Audit C3` · **Category:** Self-Posed Follow-Up
> **Field:** Graphs, algorithms and games · **Source Year:** 2013
> **Target / Source:** [MathOverflow 150906 (sharp follow-up)](https://mathoverflow.net/questions/150906/expected-value-for-a-connected-graph)
> **Verification Status:** ✅ Full ranked theorem, including equality, checked in the Lean kernel. [Reproducibility](checks/LEAN-REPLAY.md).
> **Supporting Proofs:** [`supporting/density-neighborhood-final-certificate-audit.md`](supporting/density-neighborhood-final-certificate-audit.md)
> **Scope & Prior-Work Credit:** [Reclassified to Self-Posed Sharp Follow-up] Bogdanov (2013) already answered the original MO 150906 linear-growth question with constant 3/4 (and lefttosolve formalizes c>0); our contribution is the exact sharp constant 81215/144144 and full equality characterization.
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed.
> **Verification campaign (2026-12):** VERIFIED — [report](../../review/reports/audit-c3.md)
>
> **Lean ranked closure (2026-12-25):** `KiwiLean.AuditC3.sharp_ratio_kernel` proves the exact ratio bound and full equality classification unconditionally. The [strict 127-module cold replay](../../formalization/AUDIT-C3-SCOPE.md) rebuilt every certificate batch and passed with 79 reports using only `propext`, `Classical.choice`, and `Quot.sound`.

---

# The exact universal constant for distinct closed-neighborhood maxima

For every finite connected simple graph on n≥2 vertices given independent uniform labels, let X count the distinct vertices maximizing a closed neighborhood. Then

```math
\frac{\mathbb E X}{n}\le Q=\frac{81215}{144144}
=\frac{9}{16}+\frac14\left(\frac{2}{504}-\frac{1}{4004}\right).
```

Equality holds exactly for the graphs formed from a cycle of length at least five by adjoining three leaves to each vertex. This determines the unrestricted best constant asked for in the follow-up investigation of [MO 150906](https://mathoverflow.net/questions/150906/expected-value-for-a-connected-graph). The original post asked for a linear upper bound; its 3/4 answer is prior (on connected graphs of order at least two). No novelty is claimed for that coarse answer.

**Statement and source (added in the verification campaign).** Labels that are a uniformly random bijection onto $`\{1,\ldots,n\}`$ (the source's model) and independent uniform $`[0,1]`$ labels give the same distribution of $`X`$, because only the relative order matters and ties have probability zero; $`X`$ equals the number of distinct closed-neighborhood maximum *values*. The source question, MathOverflow 150906 (2013), reads: "Consider a connected graph of N nodes. Assign randomly to each node a distinct number from 1 to N. For each node consider the maximum adjacent value or itself if all adjacent values are smaller. Define the set that contains these distinct values. Can you deliver an upper bound for the expected value of the cardinality of this set like c\*N for any connected graph of N nodes?" Its only answer (I. Bogdanov) proves $`3N/4`$ asymptotically ("We need to be a bit more careful with odd N") and adds "Surely this estimate is quite rough". The restriction $`n\ge2`$ is necessary ($`K_1`$ has ratio $`1`$). Lean: `KiwiLean.AuditC3.sharp_ratio_kernel` proves the bound and the equality classification unconditionally after `checkedCertificate` discharges the two finite predicates `LowProfileCertificate` and `MediumProfileCertificate`; the older `sharp_ratio_iff` remains as the general conditional interface. See [`checks/LEAN-REPLAY.md`](checks/LEAN-REPLAY.md).

All computations below certify local inequalities for every graph; no graph census, probabilistic numeric optimization, or restriction on order/maximum degree enters the proof. Replay from the repository root with `python3 -I self-posed/audit-c3-closed-neighborhood-maxima-sharp-constant/checks/verify.py` (reads the adjacent `checks/data.json`; about 20–80 s; theorem-critical, since it discharges the Lean premise `Certificate`; expected last line `Sharp value: 81215/144144`). Python integer arithmetic suffices, with optional system GMP acceleration. The optimizer is not used by the verifier.

## 1. Leaf grouping and local probability

For n≥3 a leaf is chosen iff its label exceeds its parent label, since choosing it in its own two-vertex neighborhood suffices and any larger neighborhood containing it includes its parent. It contributes 1/2. If the graph is a star, the ratio is 1/2+(l−1)/(2(l+1)^2)≤9/16, where l is the number of leaves. For K2 the ratio is 1/2. Otherwise group each parent with its l attached leaves; all non-leaf vertices have m=d−l≥1 non-leaf neighbors. Call degrees d and e_i below *total* degrees in the graph.

For fixed parent label x, winning some non-leaf neighbor's closed neighborhood is a union of conjunctions of Bernoulli(x) comparisons, after conditioning on x. Replacing a shared comparison in several conjunctions by independent copies cannot decrease that union probability: fixing all other outcomes gives either 0, 1, x, or 1−(1−x)^k instead of x. Keep the comparison with each adjacent vertex shared between its comparison and the parent’s own closed-neighborhood test; split all other shared comparisons. Neighbor events are then independent; conditional on the own event (all neighbor labels below x), their remaining comparisons are independent. If l=0 this yields upper probability

```math
1-\prod_{i=1}^{m}(1-x^{e_i})+x^d\prod_{i=1}^{m}(1-x^{e_i-1}).
```

The two products account for success either in a neighbor's test or in the own test but no neighbor test. If l>0 the own test is redundant, and a leaf test confers success whenever at least one leaf label is less than x. These leaf tests are disjoint from all split neighbor-test variables. Thus including the leaves' 1/2 contributions, the group upper bound is

```math
F(d,l;e)=
\begin{cases}
l/2+l/(l+1)+\int_0^1(1-x)^l[1-\prod_i(1-x^{e_i})]\,dx,&l>0,\\
\int_0^1[1-\prod_i(1-x^{e_i})+x^d\prod_i(1-x^{e_i-1})]\,dx,&l=0.
\end{cases}
```

It is nonincreasing in every e_i: at Bernoulli level the larger e_i adds singleton comparisons in the split test, giving a subset event. It equals the actual expectation contribution on girth at least five, where no extra reuse occurs.

## 2. Antisymmetric edge accounting, and all unbounded degrees

Set rational thresholds t_l to the seven entries `T` in the verifier for l=0,...,6, and zero otherwise. For any total degree e≥2 define

```math
h(e)=\max_{0\le l\le6}\int_0^{t_l}(1-x)^l x^e\,dx.
```

Let η(d,e) be the antisymmetric degree-pair potential. For 2≤d<e≤39 its value is the corresponding rational entry of data.json, enumerated with increasing d then e. For d≥40 and e<40 set η(d,e)=h(e); for d,e≥40 set η(d,e)=h(e)−h(d).

We prove the actual expectation of every group is at most Q(l+1)+Σ_i η(d,e_i). For d≥40 first charge the baseline l/2+l/(l+1), which includes all leaf-test wins. For the residual with label x>t_l, bound it by the probability all leaf comparisons failed, giving (1−t_l)^(l+1)/(l+1). For x≤t_l, any remaining win must be witnessed by a non-leaf-neighbor test, or also the own test when l=0. Splitting comparisons and then taking the union bound gives at most Σ_i h(e_i)+1_{l=0}h(d). There is no assumption of independence in this last union bound. To see the desired inequality, subtract Σ_i η(d,e_i); the loss relative to the sum of h(e_i) is at most m h(d). It suffices that the baseline plus the tail plus (m+1)h(d) be at most Q(l+1). Since all thresholds are <2/3, the last term is at most (2/3)^41. The seven cases are checked as single exact rational inequalities by the verifier; for l≥7 use the worst baseline-plus-tail l/2+1 and Q>1/2. In all cases the bound is strict.

## 3. Low degrees: exact polynomial replay

For 2≤d≤8 enumerate l=0,...,d−1 and unordered neighbor multisets of cardinality m in the alphabet {2,...,10,40,41}. Symbol 40 stands for any degree≥40; use 40 as the envelope degree and η(d,e)=−h(d) exactly. Symbol 41 stands for degrees 11,...,39; use envelope degree 11 and an edge charge min_{11≤e≤39}η(d,e) no larger than any actual one. The polynomial formula for F and monotonicity justify these reductions irrespective of order or graph. The verifier evaluates both products as integer polynomials and integrates exactly with a common denominator divisible by every relevant exponent plus one. It verifies all 125,950 resulting inequalities F≤Q(l+1)+Σ η. The only equality is (d,l;e)=(5,3;5,5).

## 4. Medium degrees: certify every real star profile by a tangent

For 9≤d≤39 replace any neighbor degree≥40 by 40 in F by monotonicity. Its edge charge is still −h(d). Let c_e be the nonnegative multiplicity of neighbor degree e in 2≤e≤40, with sum m. For l=0 replace the last product term by x^d∏(1−x^e)^{c_e}, an upper bound. Let U(x)=(1−x)^l for l>0 and U(x)=1−x^d for l=0. In both cases an upper bound on the group expectation is the concave function

```math
\frac l2+1-\int_0^1 U(x)\prod_{e=2}^{40}(1-x^e)^{c_e}\,dx.
```

The verifier reads one integer reference star c* for each (d,l). Put w(x)=U(x)∏(1−x^e)^{c*_e}, M_0=∫w, and L_e=∫w[-log(1−x^e)]. By the tangent inequality e^z≥1+z, the group bound minus Σ c_e η(d,e) is at most

```math
\frac l2+1-M_0-\sum_e c^*_e L_e
+m\max_e\left(L_e-\eta(d,e)\right).
```

This covers the whole continuous simplex of neighbor counts, and thus all stars without enumerating their size or actual neighborhood graphs.

For auditable exact arithmetic write w=(1−x)^D P(x), where D=d for l>0 and d+1 for l=0. The polynomial P has nonnegative integer coefficients, obtained by multiplication of geometric polynomials. Set C=P(1). For M_n=∫w x^n and scale S=2^384, the convolution in the verifier returns integer values U_n with U_n≤S M_n≤U_n+C, by replacing the individual beta values with floors. The packing base 2^640 exceeds the maximum possible convolution coefficient, so integer multiplication yields exactly these sums. For L_e use Σ_{k≥1}M_{ek}/k, keeping N=256 terms. Replacing each retained term by floor(U_{ek}/k) incurs at most N(C+1) error in scaled units. The remaining scaled tail is at most

```math
\frac{S C D!}{(D+1)(eN)^{D+1}}.
```

since M_{ek}≤C D!/(ek)^{D+1} and Σ_{k>N} k^{−D−2}≤N^{−D−1}/(D+1). Using integer ceilings on this bound and conservative directions on the tangent proves strict inequality for all 744 (d,l) medium cases. The logged smallest certified margin exceeds 0.0011040. No floating point operation is used to establish any inequality.

## 5. Global sum and extremizers

Group sizes sum to n, and all potentials sum to zero over the non-leaf core because the two orientations of each edge cancel. Thus E X≤Qn, with equality only if every core vertex has total degree five, has three leaves, and sees two other degree-five core vertices. The core of a connected graph is connected, since no path between non-leaves can use a leaf internally; here it is a cycle. For a cycle of length at least five, probability splitting is exact and the group formula is 4Q: the extra chance beyond leaf wins is ∫(1−x)^3(2x^5−x^10) dx. For 3- and 4-cycles, the two non-leaf neighbor events have a genuinely shared comparison. At any x in (0,1), their intersection has probability strictly greater than x^10 while their individual probabilities remain x^5; this holds also conditional on all three own leaves having higher labels. So the group expectation is strictly lower. This proves both optimality and the equality classification.

## Prior work and what is new

*What this writeup adds (campaign summary):* the sharp constant $`81215/144144\approx0.5634`$ in place of Bogdanov's $`3/4`$, valid for every connected graph of order at least two, together with the complete equality classification. The ingredients (union bounds after splitting shared comparisons, discharging by antisymmetric edge potentials, the tangent inequality $`e^z\ge1+z`$, beta-integral moments) are standard tools; their combination and the certificate are new here.

The original MO question has a prior 3/4 answer (Bogdanov, 2013); the inspected [public Lean statement](https://github.com/lefttosolve2/open-math-agents/blob/f0dceabea111075c8453da6411cdb67501a33172/statements/mo-150906.lean) encodes the correct distinct-value statistic but has a proof placeholder and only states c>0, not c<1 or a sharp value. It is not a prior proof of this theorem. The present result is the exact unrestricted sharpening pursued in Wave 48.2 and requested in the final queue. Literature and native GitHub scans were limited, not a proof of absolute priority.

*Verification campaign (2026-12).* Web searches for a sharp constant for closed-neighborhood maxima (queries recorded in the review report) found nothing beyond the MO thread; the closest literature counts local maxima (peaks) $`\sum_v 1/(\deg v+1)`$, a different statistic. The pinned lefttosolve statement was re-fetched and matches the description above (permutation labels, distinct maximum values, existence of $`c>0`$ with a `sorry` proof).
