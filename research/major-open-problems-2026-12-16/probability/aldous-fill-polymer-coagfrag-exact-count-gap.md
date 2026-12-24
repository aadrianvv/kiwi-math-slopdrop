# The Aldous--Fill polymer chain has exactly the gap of its cluster count

**Theorem.** In the special aggregation--fragmentation chain of [Aldous--Fill's notes, §1](https://www.stat.berkeley.edu/~aldous/Research/OP/coag_frag_mix.pdf), each pair of distinct polymers merges at rate \(2/n\), and each internal bond breaks at rate \(\beta>0\). For every \(n\ge2\) and \(\beta>0\) its spectral gap is **exactly** the gap of the birth-and-death chain of the number of polymers, with rates
\[
 b_s=\beta(n-s),\qquad d_s=s(s-1)/n,\qquad 1\le s\le n.
\]
In particular no other shape mode slows relaxation. If \(\mu^2=\beta(1-\mu)\), \(0<\mu<1\), the common gap is
\[
 \lambda=\beta+2\mu+O(1/n)=\sqrt{\beta^2+4\beta}+O(1/n)
 \quad\text{uniformly when } n(\beta+\mu)\ge2.                         \tag{1}
\]
This yields a relative asymptotic for any \(\beta=\beta_n\) with \(n(\beta+\mu)\to\infty\), including \(\beta_n\sim b/n\) where the relaxation time is \(\sim\sqrt n/(2\sqrt b)\). The finite gap equality requires no rate condition. This is relaxation, not a total-variation mixing theorem or a claim for other coagulation kernels.

### 1. A stationary Dirichlet lift, not an assumed path projection

Use the nonempty cut subsets \(S\subseteq\{1,\ldots,n\}\) on a cyclic list of \(n\) gap labels; here \(s=|S|\). Each uncut gap is cut at rate \(\beta\), and each cut is removed at rate \((s-1)/n\). The stationary weight per subset is \(\pi_{\rm cut}(S)\propto(\beta n)^s/(s-1)!\) by detailed balance. Let \(m(S)=(m_j(S))\) be the multiplicities of cyclic block lengths between cuts. For a type \(m\) with \(s\) blocks there are \(n(s-1)!/\prod_j m_j!\) cut subsets of that type: count pairs of subset and distinguished cut by the anchor cut and subsequent ordered cyclic composition, then divide by \(s\). Hence the type pushforward is \(\pi_{\rm poly}(m)\propto(\beta n)^s/\prod m_j!\), the polymer equilibrium.

Uncut-gap splits have the polymer rates on every cut arrangement: one internal gap for an equal-halves split of a block and two for an unequal split. For removals, the uniformly ordered cyclic block lengths conditional on a type give expected \(2m_i m_j/(s-1)\) cut boundaries between blocks of sizes \(i\ne j\), and \(m_i(m_i-1)/(s-1)\) for equal sizes. This follows by looking at each of the \(s\) consecutive ordered pairs in a uniform cyclic arrangement with a uniformly marked starting cut. Multiplying by \((s-1)/n\) gives the correct polymer merge rates. For \(s=1\) removals are simply absent.

Thus every polymer function \(f\) has the same variance and Dirichlet form as the cut function \(f(m(S))\), by stationary conditional averaging of the rates and the equilibrium pushforward. No strong lumpability of the cut process is asserted or needed: on cyclic block multisets \(1,1,2,2\) arranged in that order there is a cut joining the two singletons, whereas on alternating \(1,2,1,2\) there is not. The lifted functions are invariant under cyclic rotation of the gap labels. It suffices to prove that this invariant cut subspace has gap equal to the count gap. The polymer upper bound is immediate since count functions have exactly the displayed birth and death transitions (each split increases \(s\), each merge decreases it).

### 2. Harmonic decomposition of the cut chain

Let \(V_s\) be the real functions on \(s\)-subsets with counting inner product. Let \(U_s:V_s\to V_{s+1}\) sum over deletions from an \((s+1)\)-subset, and let \(D_{s+1}=U_s^*\) sum over additions from an \(s\)-subset. The identity \(D_{s+1}U_s-U_{s-1}D_s=(n-2s)I\) follows by cancelling the terms that swap two distinct labels. Write \(H_\ell=\ker D_\ell\) for \(\ell\le n/2\), with \(H_0=V_0\). For \(h\in H_\ell\) define the propagated function at level \(s\) by
\[
 H_s^{h}(S)=\sum_{\substack{A\subseteq S\\ |A|=\ell}}h(A).
\]
The addition sum from an \(s\)-subset of \(H_{s+1}^{h}\) equals \((n-s-\ell)H_s^h\): for each \((\ell-1)\)-subset \(B\subset S\) the harmonic identity \(\sum_{i\notin B}h(B+i)=0\) replaces the extra terms outside \(S\) by minus those inside, counting each \(\ell\)-subset of \(S\) exactly \(\ell\) times. The deletion sum of \(H_{s-1}^{h}\) equals \((s-\ell)H_s^h\) by direct counting. These identities include \(\ell=0\).

For completeness the propagated spaces form an orthogonal decomposition at each level. Taking inner products in these identities gives
\[
 (s+1-\ell)\|H_{s+1}^{h}\|^2=(n-s-\ell)\|H_s^{h}\|^2,
\]
so propagation is injective up to \(n-\ell\) and zero beyond that. Different degrees are orthogonal by moving the upward operators to the lowering operators until the larger harmonic degree is reached: there it is orthogonal to the range of the preceding \(U\). The commutator implies \(U_{\ell-1}\) is injective for \(\ell\le n/2\), since \(\|U_{\ell-1}g\|^2=\|D_{\ell-1}g\|^2+(n-2(\ell-1))\|g\|^2\). Therefore \(\dim H_\ell=\binom n\ell-\binom n{\ell-1}\). Summing these dimensions over \(\ell\le\min(s,n-s)\) gives \(\binom ns\), proving spanning. The same orthogonality is valid in the cut \(L^2\), because its weights are constant on every slice.

For a fixed harmonic \(h\), the coefficient \(w(s)\) of \(H_s^h\) has the cut generator
\[
 \begin{split}
 A_\ell w(s)
 &=b_\ell(s)[w(s+1)-w(s)]+d_\ell(s)[w(s-1)-w(s)]-V_\ell(s)w(s),\\
 b_\ell(s)&=\beta(n-s-\ell),\qquad d_\ell(s)=(s-1)(s-\ell)/n,\qquad
 V_\ell(s)=\ell(\beta+(s-1)/n).
 \end{split}                                                        \tag{2}
\]
For \(\ell\ge1\) its state range is \(\ell\le s\le n-\ell\); for \(\ell=0\) use \(1\le s\le n\). Missing neighbor terms have coefficient zero. This follows by substituting the addition and deletion identities into the cut rates; the downward rate per occupied cut is \((s-1)/n\). Orthogonal harmonic bases at \(\ell\) give disjoint identical generators (norms on levels are scaled from their level-\(\ell\) norms by the above recurrence). Degree zero is exactly the count chain. Degree one is absent from the cyclically invariant subspace: \(H_1\) consists of coefficients on singleton labels summing to zero, and the only rotationally invariant singleton coefficients are constant. At every level propagation is injective when the degree is present and intertwines rotations, so this exclusion holds separately at each level.

### 3. All degrees at least two are strictly faster

For the count generator \(Q\) in the theorem, applying the forward difference \(\nabla f(r)=f(r+1)-f(r)\) intertwines \(Q\) modulo constants with the killed birth-and-death generator \(B\) on \(1\le r\le n-1\), with
\[
 \bar b_r=\beta(n-r-1),\qquad
 \bar d_r=r(r-1)/n,\qquad
 \bar V_r=\beta+2r/n .                                                \tag{3}
\]
Indeed \(\nabla Q f(r)=b_{r+1}g(r+1)+d_r g(r-1)-(d_{r+1}+b_r)g(r)\) for \(g=\nabla f\); the excess diagonal \((b_r-b_{r+1})+(d_{r+1}-d_r)\) is as stated. This difference map is a bijection after quotienting by constants. Thus the principal eigenvalue of \(-B\) is exactly the count gap \(\lambda_Q\), and it has a strictly positive ground vector \(w_r\) by finite irreducible Perron--Frobenius (the one-state case \(n=2\) is immediate).

When \(n\ge3\), let \(q_r=w_{r+1}/w_r\) and choose \(r\) realizing its minimum \(q\). In the two eigenvalue equations
\[
 \lambda_Q=\bar b_r(1-q_r)+\bar d_r(1-1/q_{r-1})+\bar V_r
\]
and its successor, zero-coefficient endpoint terms are omitted. Subtract the equation at \(r\) from that at \(r+1\), using \(q_{r-1},q_{r+1}\ge q\) for the terms that exist. Since the respective birth and death rate changes are \(-\beta\) and \(2r/n\), we obtain
\[
 0\le 2/n-\beta(1-q)+(2r/n)(1-1/q).
\]
If \(q\le1/2\) the right side is at most \(2/n-\beta/2-2r/n<0\). Thus every ground-vector ratio \(q_r>1/2\).

Compare degree two to (3) by setting \(r=s-1\). Its death rate is \(\bar d_r\), its birth rate is \(\bar b_r-2\beta\), and its killing rate is \(\bar V_r+\beta\). Hence on the shifted positive vector \(W(s)=w_{s-1}\),
\[
 \frac{-A_2W(s)}{W(s)}=\lambda_Q+\beta(2q_{s-1}-1)>\lambda_Q .
\]
For higher degrees use this same vector on their shorter range. With \(W_\pm=W(s\pm1)\), direct subtraction in (2) gives
\[
 \frac{-A_\ell W}{W}-\frac{-A_2 W}{W}
 =(\ell-2)\left(\beta\frac{W_+}{W}+\frac{s-1}{n}\frac{W_-}{W}\right)\ge0 .
\]
Missing endpoint values cancel wherever their actual coefficient is zero; for degree comparison all nonzero comparison terms use indices in the relevant shifted count-vector range (the unused lower value may be arbitrary positive). A positive vector's pointwise ratios bound the bottom eigenvalue from below: take their weighted average against the positive ground state in the reversible birth-and-death inner product. All degree-at-least-two modes therefore decay strictly faster than \(\lambda_Q\). If there are no such degrees the same conclusion for the cyclic-invariant subspace holds directly. The Dirichlet comparison of §1 and the count upper bound prove exact equality.

### 4. A uniform explicit approximation to the exact gap

Let \(\mu^2=\beta(1-\mu)\), \(a=\beta+\mu\), and \(x=r/n\). Use the trial positive vector \(Z(r)=(a+r/n)^{-2}\) in (3). For \(n a\ge2\),
\[
 1-\frac{Z(r\pm1)}{Z(r)}
 =\frac{\pm2}{n(a+x)}+O\!\left(\frac1{n^2(a+x)^2}\right),
\]
with an absolute constant; one may assign the same formula to unused endpoint indices. The product of the remainder and the sum of the rates is \(O(1/n)\) uniformly, using \(\beta/a^2=1-\mu\) and \(x^2/(a+x)^2\le1\). Also
\[
 \bar b_r-\bar d_r=n[\beta(1-x)-x^2]+x-\beta,\qquad
 \beta(1-x)-x^2=(\mu-x)(a+x).
\]
Since \(|x-\beta|/(a+x)\le1\), the pointwise ratio on \(Z\) is
\[
 \frac{-BZ(r)}{Z(r)}
 =\beta+2x+\frac{2[\beta(1-x)-x^2]}{a+x}+O(1/n)
 =\beta+2\mu+O(1/n).
\]
Its minimum and maximum enclose the principal eigenvalue by averaging against the positive ground state, proving (1).

### 5. Exact prior and scope

[Aldous's open-problem page on coagulation--fragmentation](https://www.stat.berkeley.edu/~aldous/Research/OP/coag_frag.html) links the unpublished Aldous--Fill calculation. Its exact linear-polymer model, Proposition 1 and final dilute-regime remark give only the bounds \(\Omega(\sqrt n)\) to \(O(n)\) on relaxation time when \(\beta\sim b/n\). The cluster-count lower bound on relaxation, and the cut-subset construction, were already there. The higher-mode spectral separation and finite equality with the count chain are the new steps; the stationary form identity avoids invoking a strong Markov projection on cyclic block types. Searches by the exact rate model and source note found no primary result identifying this finite gap or closing its dilute relaxation estimate. Classical split--merge cycle chains and general coagulation--fragmentation gap questions use different rate kernels. No total-variation mixing or all-kernel assertion is made.
