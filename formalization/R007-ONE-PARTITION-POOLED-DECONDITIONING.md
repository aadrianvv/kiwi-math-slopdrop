# R007: removing the rare area mark for the single-partition problem

**Status:** mathematical argument for a one-partition reduction. Its component `ExactTemperatureRounding.res_mean_square` (namespace `KiwiLean.R007.BlockFourier.Temperature`) and the earlier append-one unpooling have kernel receipts; the aggregate theorem below is not yet a full Lean result. The two-partition comparison is **not** included.

At fixed Durfee side `d` and temperature `M`, independently sample each pair of geometric counts with tail ratio `q_i=exp(-i/M)`, `1≤i≤d`. Put
`
H_k=Σ_i min(k,i)(Y_i-X_i),    E={H_k≥0 for every 1≤k≤d},
A=d²+Σ_i i(X_i+Y_i),         e(M,d)=P(E).
`
The same argument permits an integer linear required margin `H_k≥c k` with fixed `c≥0`. Constants below can be chosen uniformly with `0<c₀≤d/M≤C₀<∞`; uniformity on bounded standardized side windows is never deduced just from a fixed-`d` asymptotic.

### 1. Polynomial survival suffices and is available without a persistence prefactor

If every reverse partial sum of `Y_i-X_i` is nonnegative, so is every `H_k` (write it as a sum of the first `k` column-tail sums). Conditional on the magnitudes, augment zero increments by fair signs, and the signs of the independent symmetric increments are iid. For integer increments of fixed absolute magnitudes `a_i`, a walk started at zero and killed at its first strictly negative value preserves or increases the mean of the potential `(1+S)1_alive`: if a step would go below zero its uncensored potential is nonpositive. On survival its final potential is at most `1+Σa_i`. Thus conditional survival is at least `1/(1+Σa_i)`. Averaging and Jensen give `e(M,d)≥1/(1+2 M Σ_{i≤d}1/i)`, since a geometric of this parameter has mean at most `M/i`. Even `Ω((1+Md)⁻¹)` suffices. The integer ballot statement is also `SignBallot.signed_ballot_bound`.

### 2. A growing margin costs a vanishing relative fraction

Take `J={⌈d/2⌉,…,d}`, `Z=Σ_{i∈J}q_i≍M`, and `N(y)=#{i∈J:y_i>0}`. Move by adding one to `Y_i` at a random `i∈J` with probability `q_i/Z`. Its incoming density relative to the original law is **exactly `N(y)/Z`**: every possible predecessor at rank `i` has mass `q_i⁻¹` times that of its image. Each move improves every `H_k` by at least `k/2` and increases `N` by at most one. For a starting occupancy cutoff `N≤Z+u`, iteration for `s` moves therefore costs at most `(1+(u+s)/Z)^s≤exp(s(u+s)/Z)`. This argument is also valid with arbitrary deterministic lower cuts already imposed. The initial exceptional probability is bounded in ordinary measure by `exp(-2u²/|J|)` by Hoeffding, since the occupation indicators are independent Bernoulli with means `q_i`. Choosing `u=√M log M` and integer `s≍M^(1/3)` makes the cost `1+o(1)` and the exceptional cost smaller than every inverse polynomial. Combining with Step 1, any fixed multiple of this margin costs `1+o(1)` relatively. No claim is made here that a parcel addition preserves exact area: these are estimates in the unconditioned geometric row.

### 3. Thermal robustness on the scale of the area CLT

For `a=M'/M=1+O(M^(-1/2))`, couple each cell by a common mean-one exponential `U`, so its counts are `floor(U/h)`, `floor(aU/h)` with `h=i/M`. Their residual after scaling is
`
r_i=floor(aU/h)-a floor(U/h),      |r_i|≤2   for 1/2≤a≤2.
`
Write `m(h)=1/(exp(h)-1)`. The monotone coupling gives `E|floor(aU/h)-floor(U/h)|=|m(h/a)-m(h)|`. If both exponents are ≤B, the bounds `exp(x)-1≥x` and `|exp(x)-exp(y)|≤exp(B)|x-y|` imply
`|m(h/a)-m(h)|≤exp(B)|a-1|/h`. Consequently `E r_i²≤min(4,2(exp(B)+1)|a-1|/h)`. The residual differences of the two wings are centered independent across i, uniformly bounded, with variance sum `O(√M log M)`. For every `k`, the discrepancy `(H'_k-a H_k)/k` is a sum with deterministic coefficients `min(k,i)/k≤1`. Bernstein and a union over fewer than `CM` cuts show that, except with probability smaller than any power of `M⁻¹`, all discrepancies are bounded by `M^(1/3)/8`. Step 2 at each temperature and Step 1 now give `e(M',d)/e(M,d)→1`. Uniformly bounded constants in the shift cause no loss. The identical argument works with any fixed-slope margin, since multiplying that fixed slope by `a` changes the required per-k threshold by only `O(M^-1/2)`.

### 4. Removing side sensitivity

The same ratio is one for horizons `d,d'` differing by `O(√M log M)`, with common temperature. Couple the common counts exactly. The new terminal increments have exponential moments uniformly in a fixed neighbourhood of zero, since their indices are bounded away from zero as a fraction of `M`. A Chernoff bound and a union over `O(M)` tested cuts show that the contribution of the extra ranks divided by `k` is at most `M^(1/3)/8` except with superpolynomially small probability; the variance scale is just the number of new ranks. For `k>d` the old cuts are extended by `H_d`, not by zero. A buffer `s d` covers the new ranks because `d'/d=1+o(1)`. In the opposite direction only the smaller set of tests needs checking. The previous margin comparison finishes the side ratio uniformly on this growing window.

### 5. The accepted area has the ordinary Gaussian limit

With inverse temperature `β=1/M`, let `b=M^(3/2)`. For every fixed `t` and all large M, set `β'=β-t/b`; the change `M'=1/β'` is within Step 3. The exact geometric mass gives
`
 E_β[exp(t(A-a₀)/b) | E] = E_β[exp(t(A-a₀)/b)] · e(M',d)/e(M,d).
`
Here `a₀=E_β A` is deterministic on the specified side; the deterministic square cancels in the ratio. The ordinary centered MGF converges to the Gaussian with variance
`2∫₀^{lim d/M} x² exp(-x)/(1-exp(-x))² dx`. Indeed `i G_i/M≤U_i` under the exponential coupling, so the MGF Taylor error summed over `d=O(M)` independent normalized summands is `O(M^-1/2)` for fixed `t`; the variances give the displayed Riemann sum. Step 3 makes the ratio one, hence the true rare-conditioned charge has the very same CLT. This conclusion needs no unconditioned sharp persistence prefactor and no conjectured independence of Gaussian boundary profiles.

### 6. Lattice price, side mixture, and unpooling

The exact split into signed contrasts and independent geometric common minima gives a terminal reserve with lattice span two. As set out in [the paired-atom note](R007-EXACT-AREA-VIA-TILT-AND-PAIRED-ATOMS.md), after any contrast selection the mass of two neighbouring area atoms has uniform first-difference bound `O(b^-2)`, because `f(j+2)-f(j)` is a single lattice difference for the minimum sum; its individual atom bound is `O(b^-1)`. Apply interval averaging to Step 5: along bounded standardized target windows, the scaled pair of accepted neighbouring-atom prices tends to twice the **ordinary** Gaussian density. These sequential statements imply uniformity on compact side windows. For `d₀=round(M log 2)`, Step 4 allows the factor `e(M,d₀)` to be extracted from every side with `|d-d₀|≤√M log M`. Inside this band but outside `A√M`, the reserve atom bound dominates by a constant times `e(M,d₀)/b` per unit side probability, so those tails disappear as `A→∞`. Beyond the log-wide band the true Boltzmann side Gaussian tail is superpolynomial, sufficient even before multiplying by `b/e(M,d₀)`. The already proved ordinary exact-size local limit supplies the denominator.

Finally, the adjacent pooled numerator is proportional to `C_n+q C_{n+1}` for the genuine counts; appending a size-one part is an injective monotone operation. The neighbouring values of `e(M(n),d₀(n))` have ratio one by Steps 3–4. The sandwich `unpool_bracket` applied to the scale `1/(p(n)e(M(n),d₀(n)))` therefore gives **the true fixed-size conjugate-dominance probability divided by `e(M(n),d₀(n))` tends to one**. No separate parity balance is assumed. The appendix of the main proof already treats graphical correction in the even-size model; the linear-margin comparison above also applies to the sufficient barrier and its monotone counts (provided the append-one operation preserves this physical barrier).

**What remains:** a sharp equivalent with positive amplitude for the *unconditioned discrete all-cut probability* in the central square, plus full native assembly. All four exponents, the physical Gaussian prefactor, or this area-removal step alone are not the full ranked claim. Independent *different* temperature perturbations in the two-partition problem alter the relative wing drift and are not licensed by this argument.