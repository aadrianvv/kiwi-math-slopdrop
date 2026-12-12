# The actual positive two-ray weight from two greedy sweeps

For proper flats $`F<H`$, set $`S=H-F`$, $`G=E-F`$, $`a=r(F)`$, $`b=r(M)-r(G)`$, and let $`P_k`$ be the base-polytope slice $`x(F)=k`$. Fix generic original scores $`z`$. Write $`f_k(\tau)=h_{P_k}(z+\tau\mathbf1_S)`$, with $`h`$ the maximizing support function. Let $`I(\tau)`$ be the ordinary greedy basis at $`z+\tau\mathbf1_H`$ and $`k_*(\tau)=|I(\tau)\cap F|`$. Set $`k_0=k_*(0)`$; for $`k>k_0`$ let $`\tau_k`$ be the first parameter at which $`k_*(\tau)\ge k`$, or infinity if none. The genuine positive two-ray weight against $`c_2(\mathcal S_M^*)`$ is

```math
m(F,H;z)=\sum_{k=k_0+1}^{a}\bigl(f'_k(\tau_k^-)-f'_k(0)\bigr).
```

At infinity use the final slope, $`\min(r_M(S),r_{M/F}(S)+a-k)`$. At a finite cutoff the slope there is $`|I(\tau_k^+)\cap S|`$. These are geometric identities, not assertions about the sign of a weighted sum of the resulting terms.

**Proof.** Use score variables $`w,\tau`$ that boost $`F,S`$, respectively. The positive two-flag cone is $`w>\tau>0`$. For fixed $`\tau`$ the maximum as a function of $`w`$ is the upper envelope of $`f_k(\tau)+kw`$; at $`w=\tau`$ the maximizing basis is $`I(\tau)`$. In the [full-line wall calculation](full-two-ray.md), two independent mixed swaps give a square and contribute exactly in its middle layer $`k`$. Its intersection lies right of the boundary precisely when its earlier layer $`k-1`$ is at least $`k_*(\tau)`$, equivalently $`k>k_*(\tau)`$. A pure tie in $`G`$ has an interval of active $`w`$ values. Restrict it to $`w>\tau`$: each internal mixed transition counts once, its finite entry triangle counts once, and its rank-one exit triangle counts zero. When the tie is already active at $`w=\tau`$, the starting layer is $`k_*(\tau)`$, which is excluded rather than counted as an entry. Thus these are precisely the slope jumps in the active slices $`k>k_*(\tau)`$. A pure tie in $`F`$ is not met, since relative scores there are unchanged and generic. A cutoff event itself has one mixed pair, not two independent ties; the one-parameter greedy sweep along $`H`$ is generic. There is consequently no extra fan contribution at the boundary. All these statements use the primitive lattice weights in the full-line calculation.

As $`\tau`$ increases, a greedy change in $`I(\tau)`$ exchanges an element outside $`H`$ for one inside $`H`$, so $`k_*(\tau)`$ does not decrease. Summing the slice slope jumps strictly before its cutoff proves the formula. When the cutoff is finite the element entering $`F`$ replaces an element outside $`H`$, so the count on $`S`$ does not change. At the cutoff the new basis maximizes in $`P_k`$, and no other equality affects that slope. When the cutoff is infinite, the maximum feasible count on $`S`$ is the Higgs rank computed in the full-line proof.

## Implementation-free form

Let $`d_F=r(F)-|I(0)\cap F|`$ and $`d_H=r(H)-|I(0)\cap H|`$. Sweep $`F`$ alone from the original scores and list its $`d_F`$ genuine swaps; sweep $`H`$ alone and list its $`d_H`$ genuine swaps, each with one-based indices. Then

```math
m=d_Fd_H-
\sum_{j:\,H\text{-swap }j\text{ enters }F}(d_H-j)-
\sum_{k:\,F\text{-swap }k\text{ leaves from outside }H}(d_F+1-k).
```

Indeed the $`F`$-sweep visits precisely the initial constrained maximizers in the successive layers. A swap removing an element outside $`H`$ raises the initial $`H`$-count by one across all subsequent slice rows, producing the second subtraction. In the $`H`$-sweep the $`q`$-th entry into $`F`$ gives the finite cutoff for layer $`k_0+q`$. The cutoff replaces terminal $`H`$-count $`r(H)`$ by the current count, missing exactly the remaining $`H`$-swaps. If a level is not reached in the $`H`$-sweep, that level still attains $`r(H)`$: the terminal greedy basis achieves full $`H`$ rank at a lower $`F`$-count, and rank additivity within the product face of bases saturating $`H`$ permits every larger feasible $`F`$-count up to $`r(F)`$. This yields the first subtraction and completes the formula.

An exact rational score-equality enumeration checked 4,750 positive-quadrant flags separately (the enumeration is not bundled in this repository). An explicit signed **subtotal** can be negative: for columns $`(16,14,22,30,1,11,4,28)`$, scores $`(161051,1331,14641,1771561,19487171,11,1,121)`$ and singleton mask 64, the nonzero terms at masks $`246,198,114`$ give $`+1,-1,-1`$. Taking the full first line restores the $`+1`$ at mask 66. This is a distinction between the two geometric ranges, not a negative Speyer coefficient.
