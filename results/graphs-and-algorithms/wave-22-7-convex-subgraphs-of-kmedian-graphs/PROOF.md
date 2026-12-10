> **ID:** `Wave 22.7` · **Category:** Result on Externally Posed Problem
> **Field:** Graphs, algorithms and games · **Source Year:** 2023
> **Target / Source:** [arXiv:2304.06453 Problem 3](https://arxiv.org/abs/2304.06453)
> **Verification Status:** ✅ Lean 4 checked. Every nonempty convex induced subgraph of a graph with a medico vertex inherits one via closest-point projection. [Lean scope and replay](../../../formalization/SCOPES.md).
> **Parallel Work Notice:** Parallel independent work with FlareZ123/sniper (Dec 8, 2026; our private draft dated Dec 7). No claim of first public disclosure.
> **Scope & Prior-Work Credit:** [Parallel with FlareZ123/sniper, Dec 8 2026] Private draft dated Dec 7; dated private draft is not proof of first public disclosure. Original 2023 Propositions 5.3/5.19 do not cover full convex inheritance.
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed.

---

# Convex subgraphs inherit a medico vertex

**Theorem.** Let $`r`$ be a medico vertex of a graph $`G`$; that is, every pair $`x,y`$ has exactly one median with $`r`$. For any nonempty geodesically convex vertex set $`C`$, there is a unique $`g\in C`$ closest to $`r`$. It satisfies

```math
d(r,x)=d(r,g)+d(g,x)\qquad (x\in C)
```

and is itself medico in $`G[C]`$. In fact for all $`x,y\in C`$ the median of $`g,x,y`$ inside $`C`$ equals the median of $`r,x,y`$ in $`G`$. This gives an affirmative answer to [Hellmuth–Thekkumpadan Puthiyaveedu, *On a generalization of median graphs: k-median graphs*, Problem 3 (2025)](https://arxiv.org/html/2304.06453#S5.SS1).

**Proof.** Write $`I(u,v)=\{z:d(u,v)=d(u,z)+d(z,v)\}`$ and $`M(r;u,v)=I(r,u)\cap I(r,v)\cap I(u,v)`$. Pick $`g`$ minimizing distance from $`r`$ in $`C`$; such a minimum exists since graph distances are nonnegative integers. If $`x\in C`$, then the unique $`m\in M(r;g,x)`$ lies in $`C`$ by convexity of $`I(g,x)`$ inside $`C`$ (that is, $`I(g,x)\subseteq C`$). Since $`m\in I(r,g)`$, either $`m=g`$ or it is strictly closer to $`r`$ than $`g`$. Therefore $`m=g`$, and $`g\in I(r,x)`$. This holds for every $`x\in C`$, which also shows uniqueness of a closest point.

Write $`a=d(r,g)`$. The relation already proved gives $`d(r,w)=a+d(g,w)`$ for every $`w\in C`$. Thus for $`x,w\in C`$,

```math
w\in I(r,x)\quad\Longleftrightarrow\quad
a+d(g,x)=a+d(g,w)+d(w,x)
\quad\Longleftrightarrow\quad w\in I(g,x).
```

When $`x,y\in C`$, $`I(x,y)\subseteq C`$ and consequently $`M(r;x,y)=M(g;x,y)`$. Distances inside $`G[C]`$ agree with distances in $`G`$ by convexity, so this singleton is also the median set in $`G[C]`$. $`\blacksquare`$

**Scope and prior art.** The source proved the assertion for $`C`$ containing an ambient medico vertex (Proposition 5.3) and under an ambient modularity hypothesis (Proposition 5.19). It explicitly left the general case open. The proof here uses the ambient median of $`(r,g,x)`$, not modularity of the triple $`(g,x,y)`$; the closest-point identity then transfers existence as well as uniqueness. The mechanism also works verbatim in a metric space with a single vertex giving unique medians for every pair, for convex sets on which distance to that vertex attains its minimum. Author/title, exact-question wording and public proof/agent registry searches did not locate the general answer. It is a short result using the published setup; independent review and priority are not claimed. Yan et al.'s question about convex forbidden subgraphs is separate and is not settled by this theorem.
