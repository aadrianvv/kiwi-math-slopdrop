# A sharp-order lower bound before fixing area, with no interpolation step

**Status.** A proof on paper, not a fully kernel-checked original probability or a ranking badge. This is a lower bound before conditioning on size, not the conjectured equivalent. It separates the very short route to a positive lower coefficient from the harder upper and matching steps.

Let `d→∞`, let `M≥d`, and take two independent Durfee wings of side `d` with ordinary Boltzmann temperature `q=exp(-1/M)`. Write
$$
H(k)=\frac{1}{M}\sum_{i=1}^{d}\min(k,i)(Y_i-X_i).
$$
There are absolute constants `c,c'>0` such that, uniformly for large `d` and every such `M`,
$$
\Pr\!\left[H(k)\ge0\ (\forall\,1\le k\le d),\ H(d)\ge c'\sqrt d\right]\ge c(d+1)^{-\theta}.
$$
Here `θ` is the exponent of the *one-sheet* finite white reference, not the fixed-size graphical exponent `θ/2`. No independence of geometric wings after Gaussian survival or after exact sizing is required.

## Why the central cuts cost only a fixed fraction

Use the complete block partition of `[1,d+1]` itself. This is allowed because all physical cell heats satisfy `0<i/M≤1`. No final unused wing, side mismatch, fixed-area constraint or unknown tail enters this estimate. Couple the full pair by one pair of independent white sheets and two independent uniforms per dyadic packet, selected before applying a barrier. Reverse the physical names of the wings **before retention** so that `-H(k)/(2√k)` is approximated by the actual reference `U(log k)`. The ordinary marginal of the swapped pair is unchanged. For `T=log(d+1)` put `A={U(t)≤0, 0≤t≤T}` and `Z=Pr(A)`.

Let `J=floor(log₂ d)`, `L=2^s`, `0≤s≤J`, and `b=2^(-1/192)`. On each packet, controlling all integer cut weights costs, before the factor `min(1,k/L)`, a single local envelope for each of the following errors:

1. the true geometric-minus-Gaussian packet, of raw moment scale `O_p(√L L^(-1/192))`;
2. the exact thermal Gaussian correction, of scale `O_p(√L L/M)`; its one envelope for `L≤k≤2L` works everywhere since the curve scales *exactly* by `k/L` for `k≤L` and is constant for `k≥2L`;
3. physical-cell white quadrature, of scale `O_p(1)`, since a single loading `1/i-1/x` on each cell suffices for every integer query.

These are corresponding statements for the *actual* coupled variables, not three unrelated probability estimates. The local likelihood comparison (5) transfers raw high moments to the retained experiment at a constant multiple of `Z`; no post-selection independence is used. Dividing by `√L`, all three scales are at most `C_p b^min(s,J-s)`: on the terminal side `L/M≤2^{s-J}`. Fix `max(b,2^(-1/2))<r<1` and an allowed (even, sufficiently high) moment order. Except on a set of retained mass at most `C_p w^{-p}Z`, every packet and wing costs at most `w√L r^min(s,J-s)` after adjusting absolute constants: the individual probabilities sum geometrically over the two ends. This is a union over *packets*, not over the `d` cuts.

If `2^t≤k<2^{t+1}` then
$$
\min(1,k/L)\sqrt{L/k}\le\sqrt{2}\,2^{-|s-t|/2}.
$$
The two-sided geometric convolution is ≤const·`r^min(t,J-t)`. Also
$$
\left\lfloor\min(\log k,T-\log k)\right\rfloor\le\min(t,J-t).
$$
because `log 2<1`, `k<2^{t+1}`, and `d+1≤2^{J+1}`. Thus, off the one packet-exception event, the normalized error at **every** integer cut is ≤`Cw r^floor(depth)`.

The true finite Gaussian tube bound prices any approach to its wall at any time of depth at least `j` at ≤`C'w r^j Z/(1-r)` (once the initial tolerance is ≤1/2). First choose `w` so the packet-exception price is ≤`Z/4`, **then** choose an integer `j` so the tube price is ≤`Z/4`. Both choices are independent of `d,M`. If an integer central cut fails on the retained event outside those exceptions, then at `t=log k` the reference must enter this already-excluded tube, a contradiction. So the physical central-cut probability, now under the *ordinary* two-wing law, is ≥`Z/2`. No bound on a between-integer Gaussian interpolation error was used.

## Close the finite ends without touching the rare exponent

Take a fixed even `K=2P≥e^j` large enough for the unit-mark floor. Take `H=2Q` asymptotic to `a d` for some fixed `0<a<e^{-j}`. Then every cut in `[K,H]` has depth ≥`j` for all large `d`. The finite theorem `Switch.Low.Sharp.central_to_all_lower` gives a fraction at least `markFee²/(51200 A K)` of this central probability, with every cut through `d` nonnegative and with final normalized surplus ≥`√H/2`. Here `A` is any fixed constant with `√d≤A√H`; `2Q≤M` follows from `d≤M`. Choose `c'` strictly below `√a/2`. Finally `Z∼C exp(-θT)`, with `C>0`, for the genuine finite Gaussian reference. This gives the asserted lower bound.

**Not concluded.** The matching upper at the same scale, the limiting coefficient, the exact-size numerator, and the two-partition comparison coefficient do not follow from this note. In particular `c'` need not be numerically large. This is a route for the single-pair, pre-sizing lower bound, not a claim that different cap marks are independent at finite size.

## Pinned verification landmarks

- [Finite reference hard prefactor](https://github.com/aadrianvv/kiwi-math-slopdrop/tree/645de92b9ae435a10d27cca83f3366f43870d7c4/formalization/KiwiLean/R007), [relative deep Gaussian tube](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/1e8e85d00267a06db82eb3666e2254b55305e413/formalization/KiwiLean/R007/ActualCoupledMiddle.lean), and [whole retained packets](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/7bce7ad8e67c94d774f6122593fb44e73b9fa738/formalization/KiwiLean/R007/WholeRetainedPacket.lean).
- [True geometric marked all-cut packet](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/0a423c7de5ad8b2b8e4b208d5248608fb5605bd7/formalization/KiwiLean/R007/ActualWeightedPacket.lean), [all-threshold thermal curve](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/f7149eeeda0939bfad98b7b662c33df3dfb5ec9e/formalization/KiwiLean/R007/GaussianCurveEnvelope.lean), and [actual physical quadrature](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/f7149eeeda0939bfad98b7b662c33df3dfb5ec9e/formalization/KiwiLean/R007/ExactPhysicalReadout.lean).
- [Exact original-array center-to-all lower theorem](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/582b21cd1e8ab73a962f0521a6d6bd33514ac767/formalization/KiwiLean/R007/ExactCenterToAll.lean).

Source integration between the landmarks, particularly the final ordinary-Gibbs statement with no supplied approximation hypothesis, is not being counted as a native proof here.
