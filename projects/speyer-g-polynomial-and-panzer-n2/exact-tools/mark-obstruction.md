# The cubic universal-ray method can fail at every element, in both orientations

4 December 2026. Exact result in arbitrary rank. This is a counterexample to a proof shortcut, not to the scalar cubic deletion–contraction inequality or Speyer's conjecture.

**Proposition.** There is an infinite family of simple 3-connected graphic matroids in which, at every mark, neither the primal nor the dual raywise certificate for the cubic correction is feasible. Both marked minors are connected. In particular, changing the mark or allowing signed weights does not make this sufficient criterion exhaustive.

## Construction

Fix t≥4 and use three hubs h₀,h₁,h₂. The branches i=1,…,t have disjoint private vertices and only meet at the hubs. In branch i use private vertices aᵢⱼ,bᵢⱼ,sᵢⱼ for j modulo 3. Chunk (i,j) is the clique on aᵢⱼ,bᵢⱼ,sᵢ,ⱼ₋₁,sᵢⱼ, with hⱼ joined to aᵢⱼ,bᵢⱼ,sᵢⱼ. There are no other edges. Thus each private vertex is adjacent to exactly one hub, there are no hub–hub edges, and the chunks partition the edge set. Every chunk is connected and bridgeless after any one of its edges is deleted: its private clique retains all its cycles except those using the removed edge, and its hub retains at least two spokes connected by the remaining clique.

The graph is 3-vertex-connected. After at most two vertex deletions, some branch still connects all surviving hubs (choose a branch with no private deletion). Inside any branch, each private clique stays connected. If its hub survives, it retains a spoke; if one hub is removed, at least one of that clique's two shared private vertices survives and joins it to a surviving hub's clique. If two hubs are removed, all shared vertices survive and the three cliques remain joined in a ring. Thus the whole graph stays connected. Its graphic matroid M is 3-connected, and M∖e and M/e are connected at every mark e.

There are 3+9t vertices and 27t edges, hence r=r(M)=9t+2 and corank 18t−2.

## The primal certificate fails at every mark

Fix any e, set N=M∖e, K=M/e, and ask for a real vector z on the old edges with total r+1 and z(F)≤r_N(F) on every proper K-flat. These are exactly the conditions for the universal primal ray test from the companion fractional flat-cover note. (That note is not in this repository. The test is the real relaxation of the certificate in [low-rank.md](../proofs/low-rank.md): there $`z`$ is the indicator of $`I\cup\{a\}`$, of mass $`r+1`$, and the shifted correction function takes the value $`r_N(F)-z(F)`$ on the ray $`1_F`$; nonnegativity on every ray of $`\mathrm{Berg}(K)`$ gives a nonnegative cubic correction against every effective curve.)

For branch i let Fᵢ be all old edges outside that branch. It is a proper K-flat. Indeed, Fᵢ∪{e} is a proper M-flat. If e belongs to another branch, this is the full induced edge set on all hubs and all other branches, with the omitted vertices isolated. If e belongs to branch i and has two private endpoints, it additionally joins just those two isolated vertices, with no other parallel edge. If e belongs to branch i and has a hub endpoint, it additionally joins just one private vertex to the main component. There is only one possible edge between that vertex and the main component, namely e, because each private vertex has exactly one hub neighbor and no private neighbors in other branches. These are all cases. Also r_N(Fᵢ)≤r−9.

Each old edge belongs to exactly t−1 sets Fᵢ. Summing their caps gives
    z(E₀) ≤ t(r−9)/(t−1) = r+2/(t−1) < r+1,
contradicting the prescribed mass. This is an exact fractional flat cover; it rules out even signed z.

## The dual certificate fails at every mark

The dual ray certificate can be written as a real vector x on the old edges with mass r−2 and
    x(Y) ≤ r_K(Y)−1
for every nonempty proper cyclic set Y of N. To see the reformulation directly, set x=1−z*, where z* is the prospective dual ray certificate. For the N*-flat F=E₀∖Y use r_(K*)(F)=|F|+r_K(Y)−(r−1); substituting the total mass gives the displayed inequality.

Take the 3t chunks, each with e removed if necessary. They partition the old ground set. They are proper cyclic sets of N because they have no bridges, including the chunk from which e was deleted. Each ordinary chunk has rank in K at most 4. The marked chunk has rank exactly 3 in K, since restoring e gives a connected graph on five vertices and contracting e lowers its rank by one. Summing these caps forces
    x(E₀) ≤ 3(3t−1)+2 = 9t−1 < 9t = r−2,
another contradiction.

At t=4 this gives rank 38, corank 70 and 108 marks. The independent replay script shore-checks/verify_speyer_cubic_all_marks_both_ray_fail.py (not bundled in this repository) checks the flat covers and the cyclic-set partition at all marks, without a linear program or numerics. The bundled [checks/verify-mark-obstruction.py](checks/verify-mark-obstruction.py) checks the same covers, the partition and 3-vertex-connectivity at all marks for t = 4 and 5. The proof covers all t≥4.

## Consequence for induction

The raywise route attempts to show nonnegativity against every effective curve on the relevant fan. The conjecture only requires the actual mixed Chern curve, whose weights involve beta invariants. This family proves that no choice-of-mark theorem for the stronger raywise criterion can give the unrestricted cubic induction, even when both orientations are allowed. A proof must exploit more than the arbitrary-effective-curve inequalities, or use a different induction move. The matroids here are graphic, so their original g-polynomial positivity is already known by representability. Nothing above asserts that their actual cubic corrections are negative.
