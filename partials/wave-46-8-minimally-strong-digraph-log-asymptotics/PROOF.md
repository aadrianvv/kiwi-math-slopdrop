> **ID:** `Wave 46.8` · **Category:** Partial Theorem
> **Field:** Graphs, algorithms and games · **Source Year:** 2020
> **Target / Source:** [MathOverflow 368346](https://mathoverflow.net/q/368346)
> **Verification Status:** ⚙️ Computational checks bundled ([`checks/check-minimally-strong-ear-family.py`](checks/check-minimally-strong-ear-family.py)) · Lean 4 not started
> **Scope & Prior-Work Credit:** Minimally strong digraphs (MO 368346; distinct from Pérez-Giménez–Wormald ordinary strongly connected digraphs).
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.

---

# The leading logarithm of the number of minimally strong digraphs

**Substantial asymptotic answer to [David Galvin, MathOverflow 368346](https://mathoverflow.net/questions/368346/asymptotics-of-the-number-of-minimal-strongly-connected-digraphs?r=31) (2020).** If $`A_n`$ is the number of arc-minimal strongly connected simple digraphs on $`n`$ labelled vertices, then

```math
2n\ln n-2n\ln\ln n-O(n)\ \le\ \ln A_n\ \le\ 2n\ln n+O(n).
```

In particular $`\ln A_n/(n\ln n)\to 2`$. The same technique gives a leading logarithmic estimate for each arc count $`m`$ in the broad range $`n\le m\le 2n-2\lfloor n/\ln n\rfloor`$: writing $`A_{n,m}`$ for that count,

```math
m\ln n-2(m-n)\ln\ln n-O(n)\ \le\ \ln A_{n,m}\ \le\ m\ln n+O(n)
```

uniformly in this range. These are logarithmic asymptotics; an asymptotic equivalent for $`A_n`$ itself or the next term of $`\ln A_n`$ is not claimed.

## Upper bounds

Any strongly connected digraph has a spanning out-arborescence and a spanning in-arborescence rooted at the same vertex. Their union is strongly connected with at most $`2n-2`$ arcs, hence equals the given arc-minimal digraph. The union bound on all possible sets of arcs gives $`A_n\le \sum_{j\le 2n-2}\binom{n(n-1)}j`$, and $`A_{n,m}\le\binom{n(n-1)}m`$. Applying $`\binom Nj\le(eN/j)^j`$ for $`j>0`$, with monotonicity of the binomial coefficients below $`N/2`$ for large $`n`$, proves both inequalities. The arc cap itself is standard.

## Lower bound at prescribed arc count

Use $`v=m-n`$ designated ear vertices and $`d=n-v=2n-m`$ backbone vertices, with fixed label sets. Put $`q=\lfloor n/\ln n\rfloor`$ and assume $`n`$ sufficiently large and $`d\ge2q`$. Choose $`q`$ designated junction vertices among the $`d`$ backbone vertices. Form a directed backbone cycle with the junctions in fixed cyclic slots and in fixed order, separated by at least one other backbone vertex. For example, reserve positions $`1,3,\dots,2q-1`$ for the junction labels, and anchor the starting point at position 1. Permute the other $`d-q`$ distinct labels arbitrarily in the remaining slots. This gives $`(d-q)!`$ distinct cycles.

For each labelled ear vertex $`w`$, independently choose an ordered pair $`(u_w,z_w)`$ of junctions, with equality allowed, and add $`u_w\to w\to z_w`$. The result is a simple graph and strongly connected. Every ear arc is essential by the indegree or outdegree 1 of its ear vertex. Every arc of the backbone has at least one endpoint that is not a junction, because junctions are never consecutive, including at the wrap. If the tail is not a junction, its outdegree is 1; if the head is not a junction, its indegree is 1. Therefore all backbone arcs are essential too. The graph has $`d+2v=m`$ arcs. The directed cycle on the predetermined backbone labels and the two neighbors per ear recover all choices uniquely, yielding

```math
A_{n,m}\ge (d-q)!\,q^{2v}.
```

Now $`\ln q=\ln n-\ln\ln n+O((\ln n)/n)`$ and $`\ln((d-q)!)\ge d\ln n-O(n)`$ uniformly: $`q\ln n=O(n)`$ and $`x\ln(x/n)\ge -n/e`$ for $`x=d-q>0`$. Combine these estimates and $`d+2v=m`$. Finally take $`d=2q`$ to get the stated lower bound for $`A_n`$.

## Prior and scope

[OEIS A130768](https://oeis.org/A130768) tabulates small counts, and the original question points to the catalog of minimally strong digraphs. Structural work and the $`2n-2`$ arc bound are prior; see [Arcos-Argudo, García-López and Pozo-Coronado on minimal strong digraph cycles](https://doi.org/10.1016/j.dam.2018.06.022). [Pérez-Giménez–Wormald](https://arxiv.org/abs/1005.1285) count all strongly connected digraphs at a fixed arc count, not the arc-minimal subset. Internal exact-source and mathematical-scope searches, and indexed literature and public Lean/agent checks, found no matching leading-log estimate. The junction-separated backbone gives the lower bound here. Its role is asymptotic counting, not a new structural characterization.
