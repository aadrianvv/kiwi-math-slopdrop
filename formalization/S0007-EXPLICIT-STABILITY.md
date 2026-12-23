# Finite constants from canonical heavy clusters (paper-level, not a Lean theorem)
This is a numerical bridge from the sharp upper-bound and lower-bound
constructions to the known strict switching comparison. It gives the very
coarse sufficient cutoff n≥10^40, not the least cutoff. It is not a new
claim that the source theorem is formalized. All cut counts below refer
to a shortest set-to-set path in the *original* graph.

Throughout let N=√n, J=n^(1/4), so N≥10^20 and J≥10^10. Let h=ceil(N).
Fix a graph maximizing the simple-random-walk random-target constant K.
Use n for the original graph order and M for its degree volume.

1. **Lower comparison with a realizable barbell.** Set p=floor(n/3),
   r=n−2p. Join two p-cliques by a path with r internal vertices. Put
   w=p(p−1)+1. Every cross resistance is at least r+1, the volume is
   2(w+r), and the ordered-to-unordered convention gives
      K ≥ (r+1)w²/[2(w+r)] ≥ (r+1)(w−r)/2.
   As w≥n²/9−n+3 and r≤n/3+2, w−r is positive and r+1≥n/3.
   In particular K≥n³/54−n².

2. **Choose a near-saturated edge.** Let s be the total active size of
   the heavy-incident-edge components, k their count, t=n−s+k−1 the
   actual number of quotient spanning-tree edges, and B=s²/8. The sum
   of the fiber diameters is ≤6s/h. The projected cut sum is
      K≤Σ_e u_e+E,  E=n²h+3n³/h≤5n^(5/2),  0≤u_e≤B.
   Since k≤s/h, tB≤(n−s)s²/8+n³/(8h). Then
      n³/54−(n−s)s²/8 ≤ Δ,     tB−Σ_e u_e ≤ Δ,
      Δ=n²+E+n³/(8h)≤7n^(5/2).
   The identity for the first left side is
      (3s−2n)²(3s+n)/216.
   Consequently |s−2n/3|≤sqrt(168) n^(3/4)<13 n^(3/4), and
   .32n≤t≤.34n. A maximal u_e has g=B−u_e≤Δ/t≤22n^(3/2).

3. **Two actual dense cells.** For that edge let a,b be the two sums of
   cluster sizes, x,y the two sums of heavy masses, so a+b=s. Put
   U=√x,V=√y. Then 2UV≤x+y≤M, U≤a,V≤b, and
      8g≥(a−b)²+4(ab−UV).
   Hence |a−b|<14 n^(3/4); a,b differ from n/3 by <14 n^(3/4).
   In particular .333n≤a,b≤.334n. Also b(a−U)≤2g and a(b−V)≤2g,
   so b(a²−x)≤4ag and a(b²−y)≤4bg. Thus each side's missing
   degree-square mass is ≤90n^(3/2). Let C1,C2 be largest cells on the
   respective sides. As x≤a|C1|, b(a−|C1|)≤4g; similarly on the
   right. Each side outside its largest cell has size ≤265N, combined
   size X≤530N. Each |Ci| differs from n/3 by <15 n^(3/4).
   Write A=|C1|, w1 its heavy degree mass. The other masses on its side
   sum to ≤(a−A)², whence A²−w1≤a²−x; analogously on the right.
   All neighbors of heavy points in a cell lie in that cell, so
   2·e(C1)≥w1. Each Ci consequently misses at most 45n^(3/2)
   internal edges. No summation over pairs of moderate-sized cells can
   satisfy these estimates.

4. **A long actual geodesic.** Put D=dist(C1,C2) in G. The sum of both
   intrinsic-diameter allowances is ≤6s/h. For heavy vertices retained
   in C1,C2, their distance is at most that allowance plus D times the
   indicator that their cells differ. Their cross-mass product/M is
   ≤xy/M≤B. Discarded light vertices and heavy vertices in small cells
   have combined degree mass ≤nh+X². Thus
      K≤DB+n²h+nX²+3n³/h ≤DB+6n^(5/2).
   As tB−K≤n²+n³/(8h)≤.126n^(5/2) and B>.05n², t−D≤123N.
   For a shortest C1-to-C2 path, its D−1 internal vertices are all
   distinct and outside the two sets. The number r0 of omitted vertices is
      n−s+X−D+1 = t−D+X+2−k ≤655N.
   In particular D≥.332n. On each end, the ordinary degree mass is
   at least |Ci|(|Ci|−1)−90n^(3/2)≥.11n². Also M≤a²+b²+nh≤.224n².
   Deleting the unspoiled consecutive-level cuts yields resistance
   ≥D−2−2r0 across both sets. Triangle and R≤dist then imply R≥.331n
   from every vertex within distance 2 of one Ci to every point of the
   other Ci.

5. **Threshold for profitable local additions.** Such a nearby vertex
   z has S(z)=Σ d_i R(z,i) ≥ .331·.11 n³=.03641n³. The all-graph
   upper bound from step 2 gives K≤n³/54+(5+1/8)n^(5/2)<.01853n³.
   Thus for any two vertices near the same end,
      S(x)+S(y)+R(x,y)−2K>.035n³,
      2(M+2)²≤2·(.225)²n⁴=.10125n⁴.
   If a missing edge of this type had ≥2N common neighbors, its scalar
   switching gain exceeds the threshold, since 4·.035>.10125.
   Remove from each Ci vertices with ≥n/20 missing internal neighbors;
   there are ≤1800N discarded vertices per side. Two retained vertices
   have ≥|Ci|−2(n/20+1)−1800N common retained neighbors, exceeding 2N.
   Thus the retained set is a clique. Extend to maximal cliques A1,A2.
   They remain disjoint, live within one edge of their corresponding Ci,
   and have distance ≥D−2. Each has between |Ci|−1800N and |Ci|+r0+1
   vertices: outside Ci it can use only an exceptional vertex or the
   one neighboring interior path layer. Hence .332n≤|Ai|≤.334n.
   Every z outside Ai has <2N neighbors inside Ai, otherwise there is a
   nonneighbor y in the maximal Ai and all those neighbors are common
   to z,y; they are both within two steps of the same Ci.

6. **No omitted vertices and no extra edges.** On a shortest path
   between A1,A2 the new count r' of omitted vertices is at most
   r0+3600N+2≤4260N. Relative to the spanning support of the two
   clique/path core (not necessarily all n vertices), extra graph edges
   number at most
      e+ ≤ r'(r'−1)/2 + r'(4N+3) + 4N.
   Indeed at most three path indices are adjacent to a given omitted vertex;
   outside each clique there are <2N neighbors into that clique; only the
   two terminal steps can attach to cliques, and no path chord is possible.
   If r'≥1 then e+/r'≤2141N and 2ne+ ≤4282 n^(3/2)r'<.001n²r'.
   Each core clique has weight W_i^0=|Ai|(|Ai|−1)+1≥.109n².
   The core volume M0≤n² and K0≤M0 n/2≤n³/2. With M0+2r'≤1.001n²,
   inserting all omitted vertices into a path bridge gains at least
      r'(W_1^0W_2^0−2K0)/(M0+2r') > .011 n²r'.
   This strictly exceeds the normalized lost-edge cost, contradicting
   maximality. Thus r'=0. Now e+≤4N. If there is a duplicate terminal
   attachment then every cross resistance loses ≥1/3 relative to the
   spanning core. Its normalized penalty is ≥(.109)^2 n²/3, whereas
   the maximum added-mass benefit is 2ne+≤8n^(3/2), strictly smaller.
   Hence there are no extra attachments either. The graph is the naked
   two-clique barbell.

This works with very generous rational slack. It is an effective proof
route, not an optimal numerical threshold, not a claim that the currently
compiled sources prove it, and not an independent review of the manuscript.
The remaining substantial mechanization includes the graph construction of
the lower comparator, transfer of finite cut estimates into actual large
cells, and recognition/provision of the subgraph embeddings for the final
switches. The previously compiled within-family optimization then fixes the
two clique orders at floor((n+1)/3).
