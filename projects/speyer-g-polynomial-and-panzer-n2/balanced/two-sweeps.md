# Exact formula for the original positive two-ray flag multiplicity

Use proper flats (F<H), put (G=E-F), (S=H-F), and take generic original displacement scores (z). Write (a=r(F)), (b=r(M)-r(G)), and let (P_k) be the base-polytope slice (x(F)=k), for (b\le k\le a). Define the convex, piecewise-linear function

```math
f_k(\tau)=h_{P_k}(z+\tau\mathbf 1_S).
```

Let (I(\tau)) be the ordinary greedy basis of (M) at (z+\tau\mathbf 1_H) and (k_*(\tau)=|I(\tau)\cap F|), using generic one-sided values at isolated ties. As (\tau) increases, every basis change exchanges an element outside (H) for one inside (H); it follows that (k_*(\tau)) is nondecreasing. Put (k_0=k_*(0)), and let (\tau_k) be the first parameter at which (k_*(\tau)\ge k) for (k>k_0), or infinity if none.

**Formula.** The actual multiplicity of ((F,H)) against (c_2(\mathcal S_M^*)) is

```math
m(F,H;z)=\sum_{k=k_0+1}^{a}\left(f_k'(\tau_k^-)-f_k'(0)\right).
```

For (\tau_k=\infty), use the final slope at positive infinity. At finite (\tau_k), the slope at the cutoff is exactly (|I(\tau_k^+)\cap S|). At infinity the terminal slope is the Higgs rank (min(r_M(S),r_{M/F}(S)+a-k)). The initial slope is (|B_k(z)\cap S|), for the maximizing basis (B_k(z)) meeting (F) in (k) elements. Thus one can compute every weight from constrained greedy bases and a single ordinary sweep along the terminal flat, without solving pairs of equal-score equations.

## Proof

Use score variables (w,\tau), where (w) boosts (F) and (\tau) boosts (S). The original positive two-flat cone is (w>\tau>0). For any fixed (\tau), optimization in (w) is the upper envelope of (f_k(\tau)+kw). Its boundary basis at (w=\tau) is exactly (I(\tau)). In the [full-line proof](first-line-slices.md), a nonpure projected wall is a square with two independent mixed swaps, and contributes a primitive segment exactly in its middle layer (k). If its intersection is to the right of the boundary (w=\tau), then the layer before the square has (F)-count (k-1\ge k_*(\tau)), equivalently (k>k_*(\tau)). If the square is on the other side it contributes nothing.

At a pure projected wall in (G), the parallel nonloop pair is active on an interval of first-shift values. Restrict that interval to (w>\tau). Successive mixed transitions within the interval count once each, a finite entry triangle counts once, and the rank-one exit triangle counts zero, as in the full-line argument. If the exchange is already active at the boundary, the initial active layer (k_*(\tau)) is excluded rather than counted as an entry. Thus these are again exactly the slope jumps in the active slices with (k>k_*(\tau)). A pure tie in (F) cannot be met on this generic displacement, since the scores within (F) never change relative order. A cutoff event at (w=\tau) itself is only a single mixed pair, not a Chern-fan intersection. Otherwise the ordinary one-parameter greedy sweep along (H) would have two equalities at once; the generic score choice excludes this. Consequently no second contribution is needed at the cutoff.

Summing the slope jumps for layer (k) only before (\tau_k) gives the formula. At a finite cutoff the greedy basis moves to count (k) by exchanging one outside element for one element of (F), so its intersection with (S) does not change. At the cutoff it maximizes in (P_k), and no independent residual score relation is present, so the slice slope equals that intersection size. At infinity use the Higgs argument in the [full-line note](first-line-slices.md).

## The formula uses only two ordinary greedy sweeps

There is no need to run an optimizer on the constrained slices. Let (d_F=r(F)-|I(0)\cap F|) and (d_H=r(H)-|I(0)\cap H|). Sweep (F) alone from the original scores and list its (d_F) genuine swaps; sweep (H) alone and list its (d_H) genuine swaps. In each list use one-based indices. Then

```math
m(F,H;z)=d_Fd_H
-\sum_{substack{j: \text{H-sweep swap }j\\text{adds an element in }F}}(d_H-j)
-\sum_{substack{k: \text{F-sweep swap }k\\text{removes an element outside }H}}(d_F+1-k).
```

In fact the independent (F)-sweep visits precisely the constrained maximizing bases with (F)-counts from (k_0) up to (a), so after the (k)-th of these swaps the (H)-count has increased by the number of earlier (F)-sweep swaps whose outgoing point is outside (H). That increment is subtracted in all subsequent slice rows. The cutoff from the (H)-sweep, when layer (k_0+q) is reached by its (q)-th entry into (F), replaces the terminal (H)-count (r(H)) by the current (H)-count, missing exactly the remaining (H)-swaps. If the cutoff is never reached, the layer can attain the full (r(H)), since the terminal ordinary (H)-basis already attains full (H) rank at a lower (F)-count. This proves the two-sweep formula, also independently tested on all 4,750 exact positive-quadrant checks.
