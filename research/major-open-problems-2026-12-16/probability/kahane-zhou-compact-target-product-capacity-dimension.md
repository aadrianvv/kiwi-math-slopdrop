# Product capacity and the dimension left by a Poisson covering

A corollary of the [compact-target theorem](kahane-zhou-compact-target-covering-capacity.md), in the stationary torus model with uniformly fat convex marks, open grain interiors, and finite intensity of grains above each fixed positive diameter. This is part of the same covering result.

For an overlap function \(H\), write \(R_H\) for the corresponding random compact remainder and \(\mathrm{Cap}_{H}(A)\) for the capacity of a compact set \(A\) with kernel \(\exp(H(x-y))\). Set the capacity of the empty set to zero. If two admissible mark intensities have overlap functions \(H\) and \(H'\), then for every deterministic compact \(F\)
\[
 \mathbb E\,\mathrm{Cap}_{H'}(F\cap R_H)\asymp \mathrm{Cap}_{H+H'}(F).
 \tag{1}
\]
The constants are uniform in the intensities and \(F\) for fixed dimension and a common fatness bound. Indeed, condition on the first compact remainder and apply the compact-target theorem to an independent second covering. The event is that \(F\) meets the intersection of both remainders. This joint event is also a compact-target hit for the superposed Poisson process, whose overlap is \(H+H'\); a second application gives (1). The capacities are measurable: the overlap kernel is lower semicontinuous by Fatou's lemma applied to translated-grain overlap; weak compactness of probability measures and lower semicontinuity of energy give upper semicontinuity of capacity on nonempty compact targets in Hausdorff distance. The random compact remainder intersected with \(F\) is measurable, as also seen by taking decreasing finite-grain remainders.

For \(0<s<d\), use a probe consisting of Euclidean balls of radius \(0<\rho<1/32\) with volume-weighted intensity \(s\,d\rho/\rho\) and independent Haar germs. Its overlap at torus distance \(t>0\) is \(s\log(1/t)+O_{d,s}(1)\). The overlap fraction is zero for \(\rho<t/2\); for \(\rho\ge t/2\) it differs from one by at most \(C_d t/\rho\), by the boundary layer estimate for a translated ball. The integral of the error against \(d\rho/\rho\) is bounded; distances bounded away from zero change only the bounded term. Thus (1) compares the expected Riesz \(s\)-capacity of \(F\cap R_H\) with the capacity \(\mathcal C_s(F)\) with kernel \(\exp(H(x-y))\,\operatorname{dist}(x,y)^{-s}\), infinite on the diagonal.

Let \(R_\infty\) denote the points covered by only finitely many grains. Then
\[
 \dim_H(F\cap R_\infty)=\sup\bigl(\{s\in(0,d):\mathcal C_s(F)>0\}\cup\{0\}\bigr)
 \quad\text{almost surely}. \tag{2}
\]
Use dimension zero for the empty set. To prove (2), express \(R_\infty\) as an increasing union of compact remainders for grains with diameters below successive dyadic cutoffs. The removed overlap is bounded at each fixed cutoff, so capacity positivity is unchanged. For rational \(s\) above the displayed supremum, every compact tail remainder has Riesz \(s\)-capacity zero almost surely by (1), and hence dimension at most \(s\) by Frostman's theorem. Below the supremum, capacity positivity gives positive probability that some compact tail remainder has positive Riesz \(s\)-capacity. That event is unchanged by discarding any finite initial list of size bands, because the remainders increase with the cutoff index. It is therefore a tail event for independent Poisson bands, and occurs almost surely. Positive capacity implies dimension at least \(s\). Countably many rational exponents give (2). The same comparison for the untrimmed remainder gives the **essential supremum** of its dimension, not a dimension conditional on nonemptiness. Equation (2) alone makes no nonemptiness claim when the dimension is zero.
