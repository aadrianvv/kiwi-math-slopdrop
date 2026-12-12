# An all-flat free-extension convolution for every Speyer coefficient

> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/p2e.md) (sister note of entry P2e; see [clone-recursion.md](clone-recursion.md))

This is a signed formula, not a proof of unrestricted positivity. It removes the signed sum over cyclic spanning restrictions from the [cyclic-subset convolution](../inputs/cyclic-free-coextension.md).

Write `K^+` for the **rank-preserving** free extension of a positive-rank matroid `K`. In particular `r(K^+)=r(K)`. Let M be connected, loopless and coloopless of rank r, and fix any p∈E. Then

```math
g_M(t) = \sum_{\substack{A\text{ flat of }M\\ p\in A}} (-1)^{r-\mathrm{rk}(A)+b(M/A)}\, g_{M/A}(-1-t)\, g_{(M|A)^+}(t).
```

Here $`g`$ is Speyer's $`g`$-polynomial (FSS normalisation), $`b(\cdot)`$ is the number of connected components, and the sum is over all flats $`A`$ of $`M`$ containing $`p`$, including $`A=E`$. Use g_empty=1 and b(empty)=0. Every contraction appearing here is loopless because A is a flat, and coloopless because contraction cannot introduce coloops. All free-extension factors are known to be coefficientwise nonnegative: for a loopless $`K`$ of positive rank, $`K^+`$ is connected and every contraction of it by a proper nonempty flat is connected (it is $`(K/F)^+`$ for a flat $`F`$ of $`K`$, or the truncation of $`K`$ for the flat $`\{e\}`$ of the new point), so Fink–Shaw–Speyer v2 Theorem 1.5 with $`\omega\ge0`$ (Berget–Fink, Theorem E) applies. The A=E term is g_(M^+), independent of the mark; every other contraction has smaller rank. This is a signed formula: the shifted contraction factors are not generally nonnegative.

## Proof by parallel doubling and duality

Parallel-double every point of M to obtain N, and distinguish one of the two copies of p. Speyer g is invariant under parallel extensions. Every nonempty flat of N is the full parallel expansion of a unique nonempty flat A of M, and is cyclic because every element of the restriction has a parallel mate. This includes all flats, including the empty flat by convention. The cyclic flats of N* are their complements. For the one cyclic flat F=E(N)−A_double of N*, the mark avoids F exactly when p∈A.

Put Q=(N*|F)*=N/A_double. It is loopless, and if nonempty every element of Q has a parallel mate, since A_double is a flat. Consequently its only independent flat is the empty set. In the independent-flat formula for the cyclic-flat factor from the [cyclic-subset convolution](../inputs/cyclic-free-coextension.md#4-group-by-cyclic-flats), this gives

```math
A_F(t) = (-1)^{c(F)} L_Q(-t) = (-1)^{\mathrm{rk}(Q)+b(Q)} g_Q(-1-t).
```

Here rk(Q)=r−rk(A), b(Q)=b(M/A), and g_Q=g_(M/A) by parallel invariance, since M/A is coloopless. The empty case A=E has factor 1.

The dual of the quotient N*/(F+marked point) is N restricted to A_double with just the marked copy of p removed. This is a parallel extension of M|A, since at least one representative of p remains. Ordinary free extension commutes with parallel addition and has g invariant under those additions. Thus the positive coextension factor in the cyclic-flat formula has g equal to g_((M|A)^+). The original formula applies to N*, which is connected. This proves the claimed all-flat identity.

## A point-independent weighted form

Averaging over p gives

```math
|E|\, g_M(t) = \sum_{\substack{A\text{ flat}\\ A\ne \emptyset}} |A|\, (-1)^{r-\mathrm{rk}(A)+b(M/A)}\, g_{M/A}(-1-t)\, g_{(M|A)^+}(t).
```

More generally `|A|` is replaced by the sum of any assigned point weights on A, and the factor on the left by their total. This means the marked sum is exactly constant for every point, not just asymptotically or after choosing a suitable mark. The signed contraction term, rather than a still more complicated internal cyclic-flat sum, is now the sole obstruction within each product.

Exact checks: an earlier script `verify_speyer_all_flat_free_extension.py` (not bundled in this repository) compared both sides in 1,227 marked instances of binary and uniform matroids against direct Delannoy g computations. The bundled replay is described under Reproducibility below. The formula is neither an approximation nor a generic-position statement.

For a hyperplane A through p the contraction factor is always −(1+t), since M/A has rank one and is loopless/coloopless. For a codimension-two flat whose contraction is connected with s parallel classes, the factor is (1+t)((s−2)−(s−3)(1+t)); for a disconnected rank-two contraction it is (1+t)^2. These give explicit first layers for a potential signed budget organized by inclusions of flats, but not a proof of its feasibility.

## Reciprocal form on the lattice of flats

Set `z=t/(1+t)` and `P_K(z)=(1-z)^{rank(K)}g_K(z/(1-z))`. The shift −1−t now becomes `z^{-1}`. The same statement, for connected M, is

```math
P_M(z) = \sum_{\substack{A\text{ flat}\\ p\in A}} (-1)^{b(M/A)}\, z^{r-\mathrm{rk}(A)}\, P_{M/A}(z^{-1})\, P_{(M|A)^+}(z).
```

This is a reciprocal convolution on the flats lattice. To derive this version, abbreviate `q=r(M/A)`, `a=r(A)`, and let `Q=M/A`. The rank of `(M|A)^+` is `a`, not `a+1`. The change of variable sends the shifted argument `-1-t` to `z^{-1}`, so

```math
g_Q(-1-t)= (1-z^{-1})^{-q}P_Q(z^{-1})
=(-1)^q z^q(1-z)^{-q}P_Q(z^{-1}).
```

The restriction factor contributes `(1-z)^{-a}`; since `q+a=r`, the rank renormalization on the left cancels both powers of `1-z`. The two signs `(-1)^q` also cancel. As in the original equation, the contraction factor can have either sign.

## Prior work and what is new

* **Not new (inputs).** Invariance of $`g`$ under parallel extension, duality and the 2-sum rule (Speyer 2009; Fink–Speyer 2012, §9); the Fink–Speyer equivariant K-theory class and its fixed-point formula (arXiv:1004.2403, Theorem 8.5, §9), used through the [cyclic-subset convolution](../inputs/cyclic-free-coextension.md) and the [ballot kernels](../inputs/ballot-kernels.md) of this packet. Other exact all-matroid formulas for $`g`$: Ferroni's Schubert-matroid algorithm (arXiv:2311.01397, Corollary 5.3, Theorem 4.3), Panzer's cyclic-flat-chain refinement (arXiv:2506.18788, Theorem 3.5), and the flat sums for the top coefficient in Fink–Shaw–Speyer v2 §8.
* **What this note adds.** A convolution over the flats through a fixed point, with a free-extension factor and a shifted contraction factor; the point-weighted and reciprocal forms. The kernels differ from those of the formulas above. It is a signed identity: the factors $`g_{M/A}(-1-t)`$ have either sign. No earlier statement of it was found (December 2026; see the review report).

## Reproducibility

The proof uses no computation. The bundled **SANITY-ONLY** replay [`checks/verify-clone-terminal-flat-small.py`](../checks/verify-clone-terminal-flat-small.py) checks the identity for every connected matroid on two to seven elements and every mark $`p`$, and the point-weighted form (see [`checks/REPLAY.md`](../checks/REPLAY.md)). The reciprocal form is the change of variables written out above. The 1,227- and 1,425-case runs in the verification record are not bundled.
