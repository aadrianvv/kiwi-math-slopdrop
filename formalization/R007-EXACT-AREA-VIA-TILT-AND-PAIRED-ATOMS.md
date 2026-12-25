# R007: removing the parity obstruction in the exact-area price

**Scope.** This note describes a reduction for the one-partition, conjugate-dominance equivalent. It is not a claim that the sharp discrete persistence prefactor, or the two-partition comparison, has been proved in Lean. In particular a logarithmic persistence exponent does not suffice in Step 1.

Fix Durfee side `d` and inverse temperature `s=1/M`. Write the true area as `A=d²+∑ᵢ i(Xᵢ+Yᵢ)`, where the two wings are independent geometric with ratio `exp(-s i)`. The comparison event `E` is a condition on the contrasts `Dᵢ=Yᵢ-Xᵢ`: it does not depend on the temperature when the physical event is held fixed.

1. **A precise sufficient input for the charged CLT.** Exponentially tilting by the total area simply changes the common temperature on both wings. For real `u` in a fixed neighbourhood of zero, put `b=M^(3/2)` and `s'=s-u/b`. Exactly, for any deterministic centering `a`,
   `
   E_s[exp(u(A-a)/b) | E] = E_s[exp(u(A-a)/b)] · P_{s'}(E)/P_s(E).
   `
   This follows by cancellation of the finite product of geometric normalizers, including the deterministic square. If the last ratio tends to one locally at every fixed `u`, the ordinary limiting Gaussian MGF is also the conditional Gaussian MGF. This requires a stable *sharp* asymptotic (or a direct ratio estimate), not just an exponent assertion. With side fluctuations of order √M, the tilt can move the *standardized side parameter* by order one. If the leading survival coefficient in fact depends on that parameter, retain and compute the limiting ratio rather than cancelling it. More generally the same subsequent argument applies to a non-Gaussian conditional limit with a continuous density. The physical graphical threshold, when used in place of dominance, must similarly be held fixed.

2. **Why charge smoothing survives an arbitrarily rare cut event.** At every index, `min(Xᵢ,Yᵢ)` is geometric of ratio `exp(-2s i)`, independently of the signed contrast. Hence the whole minimum row remains untouched by imposing `E`. Its contribution to `A` is twice a sum of consecutive weighted geometricals, leaving a possible parity obstruction. Write `f(j)=P_s(A=j | E)` and `h(j)=f(j)+f(j+1)`. The two-step difference of `f` is a ONE-step difference of the independently smoothed price for this sum after its contrast offset is fixed. With a macroscopic terminal block one therefore has `|h(j+1)-h(j)|=|f(j+2)-f(j)|≤C/b²` *uniformly*; the unnormalized version carries the multiplier `P_s(E)` rather than an absolute error. No parity balance has been assumed. The finite event/area reduction is in `IndependentSizeReserve.lean`; the reserve price derivative is in `PacketSmooth.lean`.

3. **From weak windows to paired atoms.** Average `b h(j)` over an integer window of width about `2εb` around `j₀`. By the derivative estimate its difference from `b h(j₀)` is at most `C(ε+O(1/b))`. The two shifted sums of `f` each converge to the same limiting window mass, since the assumed conditional limit has a continuous distribution. First send `M→∞`, then `ε↓0`. At any `(j₀-a)/b→z`, the limit is twice the limiting density at `z`. To integrate over `d` one still needs uniformity on typical side windows and domination of the complementary sides on the same rare scale.

4. **From paired atoms to the true one-partition answer.** Write `C_n` for the number of partitions of size `n` dominated by their conjugates. For `n>0`, appending one part of size one produces such a partition at size `n+1` and is injective; in particular `C_n≤C_{n+1}`. Under the Boltzmann law, the pooled size-`n,n+1` numerator is proportional to `C_n+q C_{n+1}`, not to an unweighted sum. Since `p(n+1)/p(n)→1`, for ANY sequence of nonnegative weights `q_n`,
   `
   (n^a/p(n))·(C_n+q_n C_{n+1})/(1+q_n)→K
                 implies n^a C_n/p(n)→K.
   `
   The complete last implication for the literal partition probability is kernel-checked in `KiwiLean.R007.PartitionSmooth.conjugate_unpool`; the append-part orientation and adjacent partition-count ratio are independently verified in its dependency closure. It uses no parity-specific persistence estimate and no separate Hardy–Ramanujan assumption.

The numerical Gaussian prefactor in the manuscript cannot be assigned to the final uniform partition law solely from this reduction. The unconditioned sharp *discrete* probability, tilt behavior, end tests, and side-mixture exchanges have to be proved for the original event.