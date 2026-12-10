# The all-degree marked inequality survives variable branch sizes and arbitrary direction matches

4 December 2026. Working extension of speyer-projective-all-degree-deletion-contraction-2026-12-04.md. There are t≥3 branches. In branch i use any 2k_i distinct projective directions on the common rank-two space H, split into two chunks of k_i≥4 elements, on the two graph planes (0,v) and (v,v) into its private rank-two space. Sizes k_i and direction sets may differ between branches; the intersections of the direction sets need not be nested. For every mark, all coefficients of the entire deletion–contraction correction are nonnegative, and all in degrees 2 through the rank are strictly positive. This is a generalization of the structural family, not to all matroids.

## Exact expression

Let j be the marked branch, k=k_j, and I the set of other branches, n=t−1. Use u=1+z, and for i∈I put x_i=k_i u, c_i=x_i+1, a_i=k_i−1+(k_i−2)z. Write D=k+(k−1)z, J=zD+u², Q=∏_{i∈I} c_i and R_i=Q/c_i. For a direction d let S_d⊆I consist of the other branches containing it and set
    H_d = Q − ∏_{i∈S_d} x_i ∏_{i∉S_d} c_i .
Let O be the k directions of the chunk opposite the mark in branch j. Then
    Δ(z) / [z² ∏_{i∈I} a_i]
      = −JQ + 2zuD ∑_{i∈I}(k_i−1)R_i
        + u [D ∑_d H_d − ∑_{d∈O} H_d].                             (1)

Here is a derivation using the same two-ticket and color-cap subdivision as in the equal-size proof. Nothing in that subdivision requires common sizes or complete direction matching: an eligible branch is one that can supply color d. Its local active module, tie, and inactive module are computed with its own k_i, and an absent color has no active or tied option. In an ordinary undistinguished branch present in color d the active and inactive-plus-tie factors are a_i and a_i x_i; in an absent branch only a_i c_i is available. The branch j contributions are still the earlier three marked local models with k=k_j. On subtracting deletion and contraction, the changes in h_j and d_j (inactive-plus-tie and active) are (zD,0) for d absent or in the marked chunk, and (z(D−1),z) for d in O. In particular the h_j change for the direction of e is the same as for the other directions of its chunk.

To see the product simplification, for a given shade d put S=S_d. After pulling out ∏_{i∈I}a_i, the factor for active choices in the other branches is
    G_d = ∑_{T⊆S, |T|≥2} (|T|−1) ∏_{i∈S∖T} x_i ∏_{i∉S} c_i
        = ∑_{i∈S} R_i − H_d.
Indeed the sum weighted by |T| gives ∑R_i, the sum with weight one gives Q, and the empty subset adds back ∏_{i∈S}x_i∏_{i∉S}c_i. If j is active, the factor is instead ∑_{i∈S} R_i: the weight is |T|. Thus each d contributes exactly z²u(∏a_i)[D G_d+1_{d∈O} H_d] to the difference of the generic color losses. Using that branch i occurs in 2k_i colors gives the sum of those losses. In the generic part, after dividing by z²∏a_i, the marked difference is
    [((t−2)+(t−3)z)D+u a_j]Q + u D ∑_{i∈I} a_i R_i,
because the variations in the generic distinguished local factors are zD and z a_j. Subtract the losses and use c_i+a_i−2k_i=2(k_i−1)z and a_j=D−u to obtain (1).

## Positive comparison with just one other branch

All H_d have nonnegative coefficients. For any i∈I and any direction d occurring in i,
    H_d ≥ R_i
coefficientwise: select the constant 1 in c_i=x_i+1 and expand the remaining c factors. Hence ∑_d H_d ≥2k_i R_i. Also ∑_{d∈O}H_d≤∑_d H_d. From (1), discard the other positive middle terms and use Q=c_i R_i. The resulting lower bound is
    R_i [2k_i u(D−1) − J c_i + 2zuD(k_i−1)].
Put a=k_i and b=k_j. The bracket's coefficients in degrees zero through three are
    2ab−3a−1,
    5ab−7a−3b−2,
    4ab−6a−5b+2,
    ab−2a−2b+2.
All are positive for a,b≥4; for instance each becomes a polynomial with positive coefficients in a−4 and b−4. Multiply back by z²∏a_i to obtain strict positivity in degrees 2 through 2t+2. The proof does not need branch symmetry, equal size, or even a lower bound on the number of matches.

The enlargement still relies on the special geometry of two local chunks and two shared rank tickets. The obstruction to applying the method universally is finding an analogous decomposition with independent cap losses when many rank units must be coupled.

Independent replay: shore-checks/verify_speyer_projective_variable_branches.py uses the local subspace ranks to enumerate cyclic flats and recompute the full marked difference from signed Delannoy paths. Examples with chunk-size lists (4,5,6), (6,4,5), (6,6,6), and (4,4,4) under randomized partially shared direction subsets agree exactly with (1); these checks do not assume an entirely common direction set or a symmetry between the branches.
