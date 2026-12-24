# R007: Exchanging coordinates inside a fixed orbit, then unrounding the bulk

This note proves a relative-probability coupling for conjugate dominance. It replaces most geometric coordinates in logarithmic scale by continuous exponentials **under the original exact-size conditioning**. It does not evaluate the resulting persistence prefactor, or change the ranked badge.

Write \(C_t=\{H_k\ge tk,\ 1\le k\le d\}\), where \(H_k=\sum_{i=1}^d\min(i,k)(Y_i-X_i)\); negative \(t\) are permitted. A partition of \(n\) has Durfee side \(d\). Exchanging \(X_i\) and \(Y_i\) independently at arbitrary indices preserves its side, area and each unordered pair of entries. Conditional on the resulting orbit \(\mathcal O\), the orientations are independent unbiased coins at every unequal coordinate, before applying the cuts. The [finite ballot bound](R007-BALLOT-NORMALIZATION.md) gives \(\Pr_{\mathcal O}(C_0)\ge1/(1+n)\), for every orbit.

### Uniform estimate on a single orbit

Let \(N\) count indices \(i\ge d/2\) at which \(X_i\ne Y_i\); unlike the individual wing occupation counts, \(N\) is invariant under every orientation change. For \(N\ge c\sqrt n\) put \(a=B\sqrt{N\log n}\). The number of unfavorable late orientations (\(X_i>Y_i\)) is \({\rm Bin}(N,1/2)\). Except on an event of orbit probability at most \(2n^{-2B^2}\), this count, and hence also the favorable count, lie in \([N/2-a,N/2+a]\). These statements condition on the **whole orbit**, not just the two wing sizes.

Given any good source, flip \(t\) distinct unfavorable late coordinates. Every flip raises each \(H_k\) by \(2(X_i-Y_i)\min(i,k)\ge k\). Mark the set of indices; the inverse on marked images is unique. The number of available source marks is at least \(\binom{\lfloor N/2-a\rfloor}{t}\). A target admitting a good predecessor has at most \(\binom{\lceil N/2+a\rceil+t}{t}\) inverse marks, as each flip changes one unfavorable coordinate to favorable. This applies both from \(C_{-t}\) to \(C_0\) and from \(C_0\) to \(C_t\). For \(0\le t\le N/8\) and \(n\) sufficiently large, the product formula for the ratio of these binomials and \(\log(1+x)\le x\) bound the inverse/forward ratio by
\[
  D_N(t)=\exp\!\left(C_B\left[t\sqrt{\frac{\log n}{N}}+
                              \frac{t+t^2}{N}\right]\right).
\]
Indeed each denominator factor is at least \(N/4\) and the difference between corresponding factors is at most \(2a+t+2\). Taking \(B\) large, for any prescribed fixed \(A\) we get uniformly
\[
 \frac{\Pr_{\mathcal O}(C_{-t})}{\Pr_{\mathcal O}(C_0)}
 \le D_N(t)+O(n^{-A}),\qquad
 \frac{\Pr_{\mathcal O}(C_t)}{\Pr_{\mathcal O}(C_0)}
 \ge D_N(t)^{-1}(1-O(n^{-A})).
\]

### Why exceptional orbits are negligible

Use the usual Durfee Boltzmann distribution with \(q=e^{-1/M}\), choosing \(M=d_0/\log 2\) with \(d_0\asymp\sqrt n\) as in the [normalization note](R007-BALLOT-NORMALIZATION.md). Its side outside \([d_0/2,2d_0]\) has probability \(e^{-\Omega(d_0)}\) by consecutive side-weight ratios. At a fixed ordinary side in this window the differences at distinct indices are independent. If the count law on either wing is geometric with failure parameter \(u=q^i\), then \(\Pr(X_i=Y_i)=(1-u)^2/(1-u^2)=(1-u)/(1+u)\). Thus \(\Pr(X_i\ne Y_i)\) is bounded below by an absolute positive constant throughout the late half. Hoeffding gives \(\Pr(N<c\sqrt n)\le e^{-\Omega(\sqrt n)}\) for a sufficiently small \(c>0\). Dividing by the normalization note's polynomial lower bound for exact-size mass preserves exponential decay, even relative to \(P_n(C_0)\ge1/(n+1)\).

In fact **no lattice local limit** is needed for this particular use. It suffices to have a subexponential exact-size mass at another \(q\) of the same kind. To see this, choose the largest even \(d_0\) with \(a_{d_0}\le n-n^{9/10}\), for \(a_d\) in the normalization note. Its consecutive increment bound gives \(a_{d_0}=n-n^{9/10}+O(\sqrt n)\). At that side, the two independent wing areas together have variance \(O(d_0^3)=O(n^{3/2})\); hence, with probability \(1-o(1)\), total area lies between \(n-2n^{9/10}\) and \(n\). Some fixed integer \(r\) there has side-conditional probability \(\gg n^{-9/10}\). Inject this entire \(r\)-fiber into area \(n\) by adding \(n-r\) to \(Y_1\) (the chosen side is positive). This changes the mass of each atom by the same \(q^{n-r}\ge e^{-O(n^{2/5})}\). Multiplying by the inverse-polynomial modal side probability yields \(Q(|\lambda|=n)\ge e^{-o(\sqrt n)}\), as required.

In particular \(P_n(C_1)/P_n(C_0)=1-O(n^{-1/4}\sqrt{\log n})\), for all sizes for these two cut events. At even sizes this is the graphical/conjugate ratio. More generally the same-side estimate covers every \(t=o(n^{1/4}/\sqrt{\log n})\).

### Unrounding up to \(o(\sqrt n/\log n)\) entries

Take independent unit exponentials \(E_i^\pm\) at the sampled side and write \(X_i=\lfloor E_i^- M/i\rfloor,\ Y_i=\lfloor E_i^+ M/i\rfloor\). For either channel and \(F=\{E M/i\}\), the joint density of its integer part \(G\) and fractional part \(F\) at \((j,f)\) factors as
\[
 (1-e^{-i/M})e^{-ij/M}\ \frac{(i/M)e^{-if/M}}{1-e^{-i/M}}\mathbf1_{[0,1)}(f)
\]
where \(i\) is the positive integer coordinate index, not the imaginary unit. Hence the entire family of fractional parts is independent of the integer array conditional on its side. That independence still holds on a specified orbit of the exact-size law. It does *not* hold for the unrounded exponentials themselves.

For deterministic \(m=o(\sqrt n/\log n)\), leave all counts beyond \(\min(m,d)\) unchanged and replace the earlier counts in the cut tests by \(E_i^\pm M/i\). Keep the original integer area condition unchanged; denote the new survival event by \(\widetilde C\). Then
\[
             P_n(\widetilde C)\sim P_n(C_0).
\]
Here the probability on the left includes the genuine fractional-part coupling. In fact the probability of the symmetric difference is \(o(P_n(C_0))\).

To prove the assertion, let \(R_i=F_i^+-F_i^-\). These are independent, centered and in \([-1,1]\). For each \(k\), the normalized cut perturbation is \(\sum_{i\le m\wedge d} w_i R_i\) with \(w_i=\min(k,i)/k\) nondecreasing from zero to at most one. Abel summation writes this as a convex combination (allowing zero) of the reverse partial sums; thus its absolute value is at most their maximal absolute value \(T_0\), simultaneously for **all** \(k\). The exponential submartingale bound and Hoeffding's lemma give \(\Pr(T_0>x)\le 2e^{-x^2/(2m)}\), uniformly in the chosen side/orbit (if \(m=0\) the assertion is exact). Set \(T=\lceil T_0\rceil\). Given the fractional parts and the orbit, the symmetric difference is contained in \(C_{-T}\setminus C_T\) under the original uniform orientation law. On a good orbit,
\(\mathbb E[(D_N(T)-D_N(T)^{-1})\,;\,T\le N/8]=o(1)\) uniformly: \(T=O_{\mathbb P}(\sqrt m+1)\) and both \(\sqrt{m\log n/N}\) and \(m/N\) vanish; the displayed Gaussian tail gives uniform integrability of the exponential (for example absorb its linear term by Young's inequality and integrate the resulting small quadratic exponential). On \(T>N/8\) use the trivial ratio bound \(n+1\) and the exponentially small tail. The preceding orbit estimate deals with the exceptional orbits. No conditioning loss of a polynomial factor is paid for typical fractional parts.

Thus even when the integer conditioning probability and the survival event are small, one may remove the geometric lattice from **all but an \(O(\log\log n)\) terminal interval of the natural log-index scales** by taking, for instance, \(m=\lfloor\sqrt n/\log^2 n\rfloor\). The \(m\) surviving exponentials are not asserted to remain independent after imposing the original area. The remaining Gaussian persistence and both endpoint limits are distinct issues.
