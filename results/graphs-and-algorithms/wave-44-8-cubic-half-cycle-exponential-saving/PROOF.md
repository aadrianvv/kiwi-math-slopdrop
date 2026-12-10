> **ID:** `Wave 44.8` · **Category:** Result on Externally Posed Problem
> **Field:** Graphs, algorithms and games · **Source Year:** 2013
> **Target / Source:** [MathOverflow 143882](https://mathoverflow.net/q/143882)
> **Verification Status:** ⚙️ Computational checks bundled ([`checks/replay-cubic-half-cycle-saving.py`](checks/replay-cubic-half-cycle-saving.py)) · Lean 4 not started
> **Scope & Prior-Work Credit:** Prior open-math-agents Lean proof gives 3*2^(k-2) for k=n/2 and random asymptotic; retained scope is the strictly smaller worst-case exponent 2^(59n/120).
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.

---

# An exponential saving for half-length cycles in cubic graphs

**Theorem.** A simple cubic graph on n vertices has O(2^(59n/120)) simple cycles of length n/2. This is a universal exponential improvement over the cycle-space-scale 2^(n/2). It does not determine the sharp growth rate.

This answers the upper-bound request in [Brendan McKay's 2013 MathOverflow question](https://mathoverflow.net/questions/143882/how-many-n-2-cycles-can-a-cubic-graph-have), not its broader “where is the truth?” The [public Lean result PR 217301](https://lefttosolve.com/p/mo-143882) gives a constant-factor bound 3·2^(n/2−2) and the random average Θ((4/3)^n/n); the former is not an exponential saving and the latter is not a worst-case upper bound. [Dvořák et al.](https://arxiv.org/abs/1907.12091) address degree-sequence bounds on the total number of cycles, a different quantity (indeed prisms can have total cycle count on the cycle-space exponential scale). No matching half-length exponential bound was located in the targeted literature and public Lean search. Priority is not certified.

## Many chords: pad the cycle by disjoint even subgraphs

Put k=n/2. Work in a connected component G' of order N containing a k-cycle C; components with fewer than k vertices have none. If C has h chords, its vertex set induces exactly k+h edges. The number of edges from it to its complement is 3k−2(k+h)=k−2h. Thus the complement induces m'=3N/2−2k+h edges on N−k vertices, and its cycle-space dimension is at least m'−(N−k)=N/2−k+h (valid also if this is negative or the complement is empty).

For each C the union of C with any even subgraph of its complement is an even subgraph of G'. Each union can arise from at most two choices of C, since in a cubic graph an even subgraph is a disjoint union of cycles and it has at most N/k≤2 components of length k. The total space for G' has dimension N/2+1. Consequently the number of cycles with h≥q+1 is at most 2^(k+1−q) in this component. Summing over at most two eligible components, and taking q=floor(n/120), gives O(2^(59n/120)).

## Few chords: delete the unused choice except at scheduled chord steps

Start from an oriented initial edge v₀v₁, delete v₀, and seek an extension of the path starting at v₁ to k total vertices, requiring the final vertex to be adjacent to v₀ in the original graph. Dropping this final adjacency test only increases the count. A search state consists of the graph of still available vertices, including its current head x, and the number of steps remaining. At every state the head has degree at most two, because the predecessor was deleted and the graph is subcubic. Choosing the next vertex u deletes x. At a good step also delete the other neighbor v of x, if present. At a bad step keep v. Every genuine cycle with at most q chords has a schedule of at most q bad steps: mark a step bad precisely when the unchosen active neighbor v belongs to the later path. Each such event uses a distinct chord from x to v. Chords incident with v₀ need not be marked.

Fix the set of bad steps and let b be their number remaining. On candidate vertices other than the head use weights w(0)=0, w(1)=1/2, w(2)=3/4, w(3)=1, where degrees are in the available graph **including** the head. Let W be the sum. A candidate becoming the new head leaves the weighted set, and deleting graph edges elsewhere never increases W. Every edge loss at a vertex that remains weighted decreases its weight by at least 1/4.

For this fixed schedule the number of completions is at most 4·(4/3)^W·2^b. Induct on the remaining path length. For at most two remaining steps there are at most four completions, regardless of the graph. A bad step branches at most twice, W never rises, and it consumes one factor of 2. A good step with at most one viable move needs no branching bound. At a good step with two viable moves, both candidates have available degree at least 2: a degree-one candidate could not continue after the head was deleted, and there are at least three remaining steps in the induction. The following cases give the decrease in W (prune branches that cannot finish):

- If both candidates have degree 2 and are adjacent, either choice leaves the new head isolated. If they are nonadjacent, choosing u and deleting v costs 3/2 from the two candidates and at least 1/4 from v's other neighbor. The next step is forced, since u now has at most one neighbor, and moves to a vertex formerly of degree at least 2 (that move is not the final step). This costs an additional 3/4. Both branches therefore cost at least 5/2.
- If both have degree 3 and are nonadjacent, choosing u and deleting v costs 2, and v's two other neighbors lose at least 1/4 each. If adjacent, v's one other neighbor distinct from u and x loses at least 1/4, and the next step from u is forced and costs at least 3/4. Both branches cost at least 5/2.
- If one has degree 2 and one degree 3 and they are nonadjacent: choosing the degree-3 candidate costs at least 1+3/4+1/4=2; choosing the degree-2 candidate costs at least 1+3/4+2(1/4)+3/4=3, using its forced next step. If they are adjacent, the degree-2 branch is dead, so no branching charge is necessary.

A forced step may consume another scheduled bad step; this can only help the bound, since the 2^b allowance is nonincreasing. Thus, writing r=4/3, the branching inequalities needed are 2r^(-5/2)<1 (since (4/3)^5>4) and r^(-2)+r^(-3)=63/64<1. This proves the claimed induction. The initial measure is at most n, and there are 3n possible oriented initial edges.

For q=floor(n/120)>0 there are at most (q+1)·(3k/q)^q schedules of up to q bad steps: use the elementary binomial bound (ek/q)^q and monotonicity up to q≤k/2 (the q=0 bound is one). Since x↦(3k/x)^x increases for 0<x≤q, (3k/q)^q≤180^(n/120)≤2^(8n/120). Including the 2^q allowance, all little-chord cycles number at most poly(n)·(4/3)^n·2^(9n/120). The strict numerical inequality (4/3)^12<2^5 gives log₂(4/3)+9/120<59/120, so the polynomial factor fits inside the remaining exponential gap. This proves the theorem.
