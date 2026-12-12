> **ID:** `Wave 55.5` · **Category:** Requested Proof, Bijection or Algorithm
> **Field:** Graphs, algorithms and games · **Source Year:** 2025
> **Target / Source:** [MathOverflow 494933](https://mathoverflow.net/q/494933)
> **Verification Status:** ⚙️ Computational checks bundled ([`checks/generate_totally_balanced.py`](checks/generate_totally_balanced.py), [`checks/totally-balanced-generator-replay.py`](checks/totally-balanced-generator-replay.py)) · Lean 4 not started
> **Scope & Prior-Work Credit:** Totally balanced = beta-acyclic (Fagin), the nest-point elimination theorem (Brouwer–Kolen 1980; Duris 2012; Brault-Baron 2014) and the $`n(n+1)/2`$ edge bound (Anstee 1983) are prior; retained contribution is the requested amortized enumeration algorithm and code (MO 494933).
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.
> **Verification campaign (2026-12):** VERIFIED — [report](../../review/reports/wave-55-5.md)

---

# 55.05 · Generating totally balanced hypergraphs by reverse nest elimination

**Exact source:** [Chess, MathOverflow 494933 (May 2025)](https://mathoverflow.net/questions/494933/generating-totally-balanced-hypergraphs-on-n-vertices) asks for code generating all totally balanced hypergraphs on a prescribed vertex set, outputting the hyperedges and ideally a diagram. The standalone Python program in [Code](checks/generate_totally_balanced.py) answers that request. It generates labeled simple hypergraphs without repetitions in polynomial space and amortized polynomial time per output as a function of $`n`$. An optional small-instance switch produces one representative per isomorphism class, without claiming polynomial time for that switch. It outputs JSON Lines with vertex labels $`1,\ldots,n`$ and can write incidence diagrams as SVG.

## Inverse operation and proof

A vertex is a **nest point** if its incident hyperedges form an inclusion chain. Totally balanced hypergraphs (those with no special cycle in the question's sense) are the beta-acyclic hypergraphs: a special cycle is exactly a beta-cycle in the sense of Fagin (J. ACM 30 (1983) 514–550). Use their classical nest-point elimination characterization: every totally balanced hypergraph has a nest point (Brouwer and Kolen, *A super-balanced hypergraph has a nest point*, Math. Centrum report ZW146, Amsterdam 1980), and beta-acyclicity is equivalent to reducibility to the empty hypergraph by removing nest points (Duris, Inform. Process. Lett. 112 (2012) 617–620; [Brault-Baron, Hypergraph Acyclicity Revisited](https://arxiv.org/abs/1403.7076), Characterization 16). Removal takes the traces of all edges on the remaining vertex set, removes empty traces, and merges duplicates. Isolated vertices are treated as nest points. In particular every nonempty vertex set in this class has a nest point, and the class is closed under vertex removal.

Let $`F`$ be an already generated hypergraph on the $`n-1`$ remaining labels and let $`v`$ be the missing label. Choose a strict inclusion chain $`C`$ in the set of edges of $`F`$ together with the empty set. For every $`E\in C`$ include the edge $`E\cup\{v\}`$. For every nonempty $`E\in C`$, independently choose whether also to include $`E`$. For every $`E`$ outside $`C`$ retain $`E`$. The result $`H`$ deletes to $`F`$ and $`v`$ is a nest point. Conversely every $`H`$ that deletes to $`F`$ with $`v`$ a nest point has a unique such chain and choices, by inspecting its edges with and without $`v`$. It is totally balanced since this operation does not introduce a special cycle: a cycle not using $`v`$ would survive in the traces, and a cycle using $`v`$ would require two incomparable incident edges. Conversely no valid hypergraph is missed, because it has a nest point. To remove redundancy keep only outputs for which $`v`$ is the least labeled nest point. With that rule each answer appears once at every level.

Any such simple $`n`$-vertex hypergraph has at most $`n(n+1)/2`$ edges (Anstee, Combinatorica 3 (1983) 141–146; also Brault-Baron, Remark 13): one lift adds at most $`n`$ edges and induction starts at the empty graph. The bound is attained by taking all the nonempty intervals of the ordered vertex set, whose successive leftmost remaining vertices are nest points. Thus chains and lifting choices can be enumerated with polynomial space and polynomial work per candidate, branching only into valid chains and growing the chain by strict inclusions. The final nest test takes polynomial time. At each level $`k`$, every valid labeled hypergraph can arise as a raw candidate at most $`k`$ times, once for each possible pivot; every smaller-level output count is at most the final-level count by adding isolated highest labels. The implementation streams the $`k-1`$ generator only once for the whole $`k`$ generator; thus summing the polynomial overhead over all levels gives polynomial amortized time per labeled output. This argument does not assert worst-case polynomial delay between outputs after the least-label filter.

## How to run (from this result directory)

From this result directory (Python 3, standard library only; the vertex count `n` is a required argument):

```bash
python checks/generate_totally_balanced.py 4
python checks/generate_totally_balanced.py 4 --unlabeled --limit 5 --svg-directory diagrams
python checks/totally-balanced-generator-replay.py
```

Edges are distinct and nonempty. If one's convention allows the empty edge, it can independently be appended or not to every output; it cannot belong to a special cycle. Repeated edges are not part of this finite enumeration.

The replay uses a separate special-cycle tester: for each choice of at least three vertices, whose set is $`S`$, it finds ordinary graph cycles among the two-element traces on $`S`$. A cycle gives distinct witness hyperedges because their pair traces differ; reducing to the cycle's own vertices preserves those pair traces. Conversely the vertex set of any special cycle gives a cycle in this test. All 32,907 simple hypergraphs over the prescribed sets for $`n=0,\dots,4`$ are checked, and the first 10,000 labeled outputs for $`n=6`$ are checked separately. For $`n=4`$ the two output counts are 8,256 labeled and 488 unlabeled. The exhaustive test is a regression check; the nest-point argument is the proof for all $`n`$.

Expected output (verification campaign, December 2026): `generate_totally_balanced.py n` prints one JSON edge list per line; the line counts for $`n=0,\dots,4`$ are 1, 2, 8, 112, 8256 labeled and 1, 2, 6, 32, 488 with `--unlabeled` (each under a second); `n=5` (labeled) gives 3,086,464 lines in about 1.5 minutes. The replay script runs in about 2 s and ends with `First 10,000 labeled n=6 outputs also have no special cycle.` Running the generator without `n` exits with an argparse usage error (code 2). The computation is not used by the proof (sanity only).

## Prior work and what is new

This is a complete **method/code answer**, not a new structural characterization of beta-acyclicity. The nest-point theorem (Brouwer–Kolen; Duris; Brault-Baron), the edge bound (Anstee), the identification of totally balanced with beta-acyclic hypergraphs (Fagin's beta-cycles are the question's special cycles), generic Sage/nauty hypergraph generation, and chordal-bipartite induced-subgraph enumeration inside a given graph are prior. The generator is the standard reverse-elimination (canonical least-pivot) scheme applied to nest points. As of December 2026 MathOverflow 494933 has no answers or comments, and no published generator or count sequence for labeled totally balanced hypergraphs was found (OEIS has no entry for 1, 2, 8, 112, 8256, 3086464 or 1, 2, 6, 32, 488). The targeted construction uses strictly nested hyperedges directly and includes a standalone implementation; no matching dedicated streaming implementation was found in the initial scope screen.
