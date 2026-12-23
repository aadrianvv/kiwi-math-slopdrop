# Kuperberg's maximum of the filled join, n >= 3: working status

AI-generated research draft, not peer reviewed. **Verdict so far: NOT SOLVED (work in progress).**

Source: G. Kuperberg, *From the Mahler conjecture to Gauss linking integrals*, [arXiv:math/0610904](https://arxiv.org/abs/math/0610904), §1 (definition), §5.1 p. 9 (conjecture).

## Definition (from the paper)
K^± = {(x,y) in K x K° : x.y = ±1}; K^♦ is the filled join of K^+ and K^-, i.e. all λu+μv, u in K^+, v in K^-, λ,μ >= 0, λ+μ <= 1. Conjecture: |K^♦| is largest for the cube C_n, where |C_n^♦| = |C_n x C_n°| = 4^n/n!.

## Formula used
With φ = ||.||_K^2/2, H = D^2φ:  |K^♦| = C(2n,n)^{-1} ∫_K∫_K det(H(x)+H(z)) dx dz.
For n = 2: (P + det M)/3 (the planar draft's identity). For n = 3: **|K^♦| = (P + tr(A(K)A(K°)))/10**, P = |K||K°|, A(K) = ∫_{∂K} n n^T / h_K(n) dS.
Invariant under linear maps and under K <-> K°.

## Values
Ball / cube ratio: n=2: 0.8225, 3: 0.6580, 4: 0.5218, 5: 0.4123, 10: 0.1247, 20: 0.0112 (`table.py`). l_p balls: ratio < 1 for 1<p<∞, minimum at p=2, for n = 2,3,4,5,8,12,20.
n=3 (cube 10.667): hexagonal prism and bipyramid 9.6, octagonal prism 9.391, cuboctahedron / rhombic dodecahedron 8.533, icosahedron / dodecahedron 8.095, ball 7.018. Random search and hill climbing on symmetric polytopes with up to 20 vertices never exceed 10.667 (`n3.py`).
