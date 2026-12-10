# Directed P4 inducibility for all iterated substitutions of order ≤6

**Partial result (exact computer-assisted classification + weighted proof).**
Every oriented graph built by recursively substituting graphs into
oriented templates on at most six vertices obeys the asymptotic induced
directed P4 density bound 6/31. Templates, weights and nesting can vary at
every node. The already-known balanced iterated directed 5-cycle attains
this value. This does not cover arbitrary oriented graphs; in particular
unrestricted prime quotients of order ≥7 remain. No priority claim.
Baseline: [Choi–Lidický–Pfender, Conjecture 1](https://arxiv.org/abs/1811.03747).

Let H be the 4-graph of induced directed P4 vertex sets of an oriented
template on up to six vertices. For nonnegative weights summing to one put
E=∑_{S∈H} ∏_{i∈S} x_i. We prove
                     124 E + ∑ x_i⁴ ≤ 1.                 (1)

## Reductions

If a pair of positive-weight vertices never shares an edge of H in the
current support, E is linear in each of their weights with no joint term.
Concentrate their combined weight on whichever has larger coefficient.
This does not decrease E or ∑x_i⁴. Iterate or discard unused vertices.
Thus only supports of size ≤5 or six-vertex supports whose every pair lies
in a hyperedge need checking.

On at most five vertices E≤e₄(x) for the full 4-graph. The expression
1−∑x_i⁴−124e₄(x), when two weights of fixed sum s vary, is a strictly
concave function of their product t on [0,s²/4]. Indeed their fourth
power sum is s⁴−4s²t+2t², and e₄ is affine in t at fixed s because it is
multiaffine and symmetric. A global minimum on the simplex cannot have
two distinct positive weights: then t is interior and an endpoint
strictly decreases the expression. At uniform support sizes 1,2,3,4,5
the expressions are respectively 0,7/8,26/27,1/2,0. This proves (1).

## Exact six-vertex check and weighted inequalities

The companion C++ replay enumerates all 3^15 oriented templates by independent
choices of nonedge, forward or backward on each pair. It recognizes an
induced directed P4 on a quadruple iff the six pairs give exactly three
arcs and it can traverse all four vertices from some indegree-zero vertex.
It records the masks with full two-shadow, discards nonmaximal masks under
edge inclusion, and canonicalizes by all 6! relabelings. With vertices
0,...,5, there are 705 full-shadow labeled masks and 150 maximal labeled
masks, comprising the following two maximal types (up to labels):
- A: 0123,0124,0134,0145,0234,0235,1234.
- B: 0135,0145,0234,0245,1234,1235.

For A, put z=x_5. The objective is e₄(x_0,...,x_4)
plus zx_0(x_1x_4+x_2x_3). We can merge all z into one of the first five
weights without decreasing E: choose a vertex whose coefficient
e₃ of the other four is at least x_0(x_1x_4+x_2x_3). If x_1≤x_2,
choose vertex 1, using terms x_0x_2x_4 and x_0x_2x_3. Otherwise choose
vertex 2, using x_0x_1x_4 and x_0x_1x_3. The other terms are nonnegative.
The fourth-power sum increases, so the five-vertex bound applies.

For B the complementary pairs of its hyperedges form a six-cycle.
The two color classes of that cycle partition every hyperedge 2+2.
If the two classes have total masses u,v, then within each class
e₂≤u²/3 or v²/3, by Cauchy–Schwarz on its three weights. Fourth-power
sum is at most u⁴+v⁴. If uv=0, E=0 and (1) holds. Otherwise
   E/(1−∑x_i⁴) ≤ u²v²/[9(1−u⁴−v⁴)]
                = uv/[18(2−uv)] ≤ 1/126 < 1/124.
This settles B and proves (1).

## Applying the weighted bound at every substitution node

The underlying undirected P4 has no nontrivial module: no pair has the
same external neighborhoods (inspect the four path positions), and
relative to a three-set the outside vertex sees at least one and at most
two vertices. Therefore an induced directed P4 at a substitution node
lies in one child cluster or has one vertex in each of four distinct
clusters constituting an induced directed P4 in the template. Otherwise
its intersection with a cluster would be a nontrivial module.
If the node has size n and child sizes n_i, its crossing count is
n⁴E with weights n_i/n. Inductively each child count is at most n_i⁴/124.
By (1) the sum is at most n⁴/124. Dividing by binomial(n,4) and taking
the asymptotic limit gives 6/31. In the equal five-way directed-cycle
construction the recursion attains the claimed limit.

The weighted calculation is symbolic; the only enumeration used
in the proof is the finite six-vertex mask classification.
