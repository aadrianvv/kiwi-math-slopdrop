# STATUS: Lassak (2003), planar projection of reduced bodies (AI-generated draft, not peer reviewed)
Verdict so far: NOT SOLVED (in progress).
- Source: M. Lassak, *On the smallest disk containing a planar reduced convex body*, Arch. Math. 80 (2003) 553-560, https://doi.org/10.1007/s00013-003-4618-z ; printed text not reachable so far (Springer paywall, ResearchGate 403; survey Expo. Math. 29 (2011) 204-219: ScienceDirect and CORE 403).
- arXiv:2606.28612 (planar area) and arXiv:2612.11865 (Heil: strictly convex reduced => constant width) do not treat projections.
- Observations: (1) for any self-dual cone C in R^d, K=B∩C is reduced, width 1, and every planar projection has diameter exactly sqrt2 (Moreau decomposition).
- (2) If the triple a_i of minimum normals is nearly orthogonal with all pairwise products negative, first order analysis says sqrt2 can only fail if K-K contains points near (1,1,0),(1,0,1),(0,1,1) in the slab coordinates. Searching numerically for a reduced polytope of that kind.
- KEY LEAD: a penalty search over polytopes in R^3 (12 vertices) finds approximate reduced polytopes (each vertex the unique contact point of a width-1 slab, all other widths >= 1 up to grid error) whose every planar projection has diameter about 1.44 > sqrt2. So sqrt2 is probably FALSE; next step is to refine one to an exact counterexample. Scratch: swarm/lassakproj/s2.cpp, c_*.txt.
