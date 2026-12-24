> **ID:** `Wave 22.7` · **Category:** Result on Externally Posed Problem
> **Field:** Graphs, algorithms and games · **Source Year:** 2023
> **Target / Source:** [arXiv:2304.06453 Problem 3](https://arxiv.org/abs/2304.06453)
> **Verification Status:** ✅ `KiwiLean.Wave22_7.wave22_7_ranked_closure` proves that every nonempty convex induced subgraph inherits a unique closest-point gate and medico vertex, with every rooted median preserved. The strict two-module cold replay passed with 3 allowed-axiom reports. [Lean scope and replay](../../../formalization/WAVE22-7-SCOPE.md).
> **Parallel Work Notice:** Parallel independent work with FlareZ123/sniper (Dec 8, 2026; our private draft dated Dec 7). No claim of first public disclosure.
> **Scope & Prior-Work Credit:** [Parallel with FlareZ123/sniper, Dec 8 2026] Private draft dated Dec 7; dated private draft is not proof of first public disclosure. Original 2023 Propositions 5.3/5.19 do not cover full convex inheritance; the gate step (closest vertex lies on a geodesic from the medico vertex) is already in the source's proof of Proposition 5.19 and does not use modularity there.
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed.
> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/wave-22-7.md)

---

# Convex subgraphs inherit a medico vertex

**Theorem.** Let $`r`$ be a medico vertex of a graph $`G`$; that is, every pair $`x,y`$ has exactly one median with $`r`$. For any nonempty geodesically convex vertex set $`C`$, there is a unique $`g\in C`$ closest to $`r`$. It satisfies

```math
d(r,x)=d(r,g)+d(g,x)\qquad (x\in C)
```

and is itself medico in $`G[C]`$. In fact for all $`x,y\in C`$ the median of $`g,x,y`$ inside $`C`$ equals the median of $`r,x,y`$ in $`G`$. This gives an affirmative answer to [Hellmuth–Thekkumpadan Puthiyaveedu, *On a generalization of median graphs: k-median graphs*, Problem 3](https://arxiv.org/html/2304.06453#S5.SS1) (Ars Math. Contemp. 25 (2025) #P3.06, §5.1: "Is every convex subgraph of a $`k`$-median graph $`G`$ a 1-median graph?"; there graphs are finite and connected, a convex subgraph contains all shortest paths between its vertices, hence is induced, and a $`k`$-median graph has $`k\ge1`$ medico vertices). Since every $`k`$-median graph has a medico vertex, the theorem answers Problem 3 for every $`k`$ and every nonempty convex subgraph.

**Proof.** Write $`I(u,v)=\{z:d(u,v)=d(u,z)+d(z,v)\}`$ and $`M(r;u,v)=I(r,u)\cap I(r,v)\cap I(u,v)`$. Pick $`g`$ minimizing distance from $`r`$ in $`C`$; such a minimum exists since graph distances are nonnegative integers. If $`x\in C`$, then the unique $`m\in M(r;g,x)`$ lies in $`C`$ by convexity of $`I(g,x)`$ inside $`C`$ (that is, $`I(g,x)\subseteq C`$). Since $`m\in I(r,g)`$, either $`m=g`$ or it is strictly closer to $`r`$ than $`g`$. Therefore $`m=g`$, and $`g\in I(r,x)`$. This holds for every $`x\in C`$, which also shows uniqueness of a closest point.

Write $`a=d(r,g)`$. The relation already proved gives $`d(r,w)=a+d(g,w)`$ for every $`w\in C`$. Thus for $`x,w\in C`$,

```math
w\in I(r,x)\quad\Longleftrightarrow\quad
a+d(g,x)=a+d(g,w)+d(w,x)
\quad\Longleftrightarrow\quad w\in I(g,x).
```

When $`x,y\in C`$, $`I(x,y)\subseteq C`$ and consequently $`M(r;x,y)=M(g;x,y)`$. Distances inside $`G[C]`$ agree with distances in $`G`$ by convexity, so this singleton is also the median set in $`G[C]`$. $`\blacksquare`$

**Prior work and what is new.** The source proved the assertion for $`C`$ containing an ambient medico vertex (Proposition 5.3) and under an ambient modularity hypothesis (Proposition 5.19). It explicitly left the general case open, and it is still listed as open in the published version and not addressed in the December 2026 follow-up of Yan, Xie, Huang and Xu ([arXiv:2612.06800](https://arxiv.org/abs/2612.06800)), which proves that $`Q_3^-`$-free $`k`$-median graphs are modular (so Proposition 5.19 already covers them). The first half of the argument above — the closest vertex $`g`$ lies on a geodesic from the medico vertex to every vertex of $`C`$ — is already in the source's proof of Proposition 5.19 (via its Theorem 5.10, condition (C0)), where modularity is used only to guarantee that $`I(g,x,y)\ne\emptyset`$; that proof also derives $`I(g,x,y)\subseteq I(r,x,y)`$. What is new here is the converse inclusion, which makes modularity unnecessary. The proof here uses the ambient median of $`(r,g,x)`$, not modularity of the triple $`(g,x,y)`$; the closest-point identity then transfers existence as well as uniqueness. The mechanism also works verbatim in a metric space with a single vertex giving unique medians for every pair, for convex sets on which distance to that vertex attains its minimum. Author/title, exact-question wording and public proof/agent registry searches did not locate the general answer. It is a short result using the published setup; independent review and priority are not claimed. Yan et al.'s question about convex forbidden subgraphs is separate and is not settled by this theorem.

**Zenodo record** (added in the verification campaign, 11 December 2026). The same theorem is stated in Z. He, *Metric geometry from one global medico vertex*, Zenodo [10.5281/zenodo.25067709](https://doi.org/10.5281/zenodo.25067709) (record created 10 December 2026, after this collection's public release), Theorem 2: in a finite connected graph with a medico vertex $`\mu`$, every nonempty geodesically convex subgraph $`H`$ has a unique vertex $`p`$ nearest to $`\mu`$, $`d(\mu,x)=d(\mu,p)+d(p,x)`$ for $`x\in H`$, and $`I_H(p,x,y)=I_G(\mu,x,y)`$, so $`p`$ is medico in $`H`$. The proof is the same (the gate relation from the ambient median of $`(\mu,p,x)`$, then the interval equivalence), and the record also points to the source's Lemma 5.9 and Proposition 5.19. The statement here does not assume finiteness; this does not matter for Problem 3, whose graphs are finite.

**Reproducibility.** The proof uses no computation; Lean (`formalization/KiwiLean/Wave22_7.lean`, `convex_medico_projection`) checks the theorem for every connected simple graph. The bundled sanity check `python3 checks/check_convex_kmedian_projection.py` (standard library, under 1 s) prints `PASS 89342 medico/convex-set projection checks, 50453 with the medico outside the set, 1900 graphs screened`.
