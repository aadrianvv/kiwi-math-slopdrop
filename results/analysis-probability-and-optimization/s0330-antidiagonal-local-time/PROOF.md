# Brownian-sheet antidiagonal local time is continuous and never zero

**Original question.** [D. Khoshnevisan and P. Révész, *Zeros of a two-parameter random walk*, §4, Question 3 following (4.4), author-final PDF p. 17](https://www.math.utah.edu/~davar/PPT/ZERO2PARWALK/Version8.pdf#page=17) asks for existence and continuity of the antidiagonal time-occupation density
\[
D_t=\lim_{\eta\downarrow0}\frac1{2\eta}\int_0^t
      {\bf1}_{\{|W(s,t-s)|\le\eta\}}\,ds,\qquad t>0,
\]
and whether its zero set is almost surely nonempty (and of what Hausdorff dimension). Here \(W\) is the standard real Brownian sheet. The measure in the question is \(ds\), not Euclidean arclength: arclength on this segment would multiply every density by \(\sqrt2\).

**Answer.** Almost surely the displayed sharp-band limit exists simultaneously for all \(t>0\), locally uniformly in \(t\). The resulting function is continuous and satisfies
\[
\inf_{t\in[c,C]}D_t>0\qquad (0<c\le C<\infty).
\]
In particular the proposed continuum analogue with a nonempty zero set is false: the zero set is empty. The proof uses the simultaneous horizontal positivity already in [Khoshnevisan–Révész–Shi, *On the explosion of the local times along lines of Brownian sheet*, Theorem 3.3, journal p. 7](https://www.numdam.org/article/AIHPB_2004__40_1_1_0.pdf#page=7), but not a uniform positivity theorem for rotating lines. The distinction matters: at each fixed \(t\) the antidiagonal is just a rescaled Brownian bridge, which alone cannot rule out exceptional \(t\).

## 1. Two compact parameter families

On the original sheet put \(U_t(v)=W(tv,t(1-v))/t\), \(1\le t\le2,\ 0\le v\le1\).
On a comparison sheet (or just another copy of the same law), put \(V_{a,t}(v)=W(v,t-av)\), \(0\le a\le1/4,\ 1\le t\le2,\ 0\le v\le1\). These families are continuous in all variables.

For each fixed \(t\), \(U_t\) is a standard Brownian bridge by the sheet covariance at \(v\le v'\), equal after normalization to \(v(1-v')\). Restricting the bridge to \([0,1/2]\) gives the semimartingale with drift \(-U(v)/(1-v)\) and unit diffusivity in its own filtration. Time reversal gives the same claim in law for the other half. For each fixed \((a,t)\), \(V_{a,t}\) has the law of
\[
 (t-av) B\big(v/(t-av)\big),\qquad 0\le v\le1,
\]
by the covariance \(v(t-av')\) for \(v\le v'\). Its diffusivity is the constant \(t\) (quadratic-variation rate), and its drift is \(-a V(v)/(t-av)\). In both representations the linear-drift multiplier is uniformly bounded on the intervals used. Each Gaussian transition density from time \(v\) to \(v'>v\) is bounded by \(C(v'-v)^{-1/2}\), uniformly in the initial value and all external parameters. This follows for the time change by computing the conditional variance \((t-av')^2[v'/(t-av')-v/(t-av)]\), and for the bridge half by computing \((v'-v)(1-v')/(1-v)\).

Write \(\ell_\theta(x)\) for the time-occupation density of one fixed path \(U_t\) or \(V_{a,t}\), on the indicated full integration interval. For \(V\) this is Tanaka local time divided by \(t\), not the quadratic-variation density; for \(U\) add the densities of the two halves. These versions have the usual occupation identity and are continuous in \(x\) (at fixed parameters). For every even \(p\ge2\) one has, uniformly in parameters and \(|x|,|y|\le1\),
\[
 \|\ell_\theta(x)-\ell_\theta(y)\|_p\le C_p |x-y|^{1/2}.
 \tag{1}
\]
Indeed for \(I\) between \(x,y\), ordered-time integration and the transition density bound give \(\|\int{\bf1}_I(Y_v)\,dv\|_q\le C_q|I|\) for integer \(q\ge1\): the product of successive time-gap powers \(-1/2\) is integrable over the simplex, including the first time gap from \(0\). Subtracting Tanaka at the two levels, the endpoint terms are bounded by \(2|I|\). The drift difference is supported on this band, where the path value has modulus at most one. The martingale difference has quadratic variation at most \(C\int {\bf1}_I(Y_v)\,dv\), and the BDG inequality proves (1). Single fixed levels in the sign formula have zero occupation by the Gaussian densities. The same calculation on each bridge half and the triangle inequality prove (1) for the bridge. The moment bound for an individual local time follows directly from Tanaka and the uniform Gaussian moments of endpoints/drift, if needed.

## 2. Simultaneous convergence of the actual sharp-band expressions

The following argument is identical for the two parameter rectangles. For a fixed smooth compactly supported profile \(g\) with mass \(m_g\), set \(F_h^g(\theta)=\int_0^1 h^{-1}g(Y_\theta(v)/h)\,dv\). At each deterministic parameter the occupation formula and (1) imply
\[
 \|F_h^g(\theta)-m_g\ell_\theta(0)\|_p\le C_{p,g} h^{1/2}.
 \tag{2}
\]
Choose one normalized profile with \(m_g=1\). For the bridge family, at fixed \(v\) the cross covariance at \(t,t'\) is \(v(1-v)\min(t,t')/\max(t,t')\); for \(V\) the same-\(v\) variance of a difference is \(v|(t-av)-(t'-a'v)|\). Thus in either case \(\|Y_\theta(v)-Y_{\theta'}(v)\|_p\le C_p|\theta-\theta'|^{1/2}\) uniformly in \(v\). The Lipschitz bound of the smooth profile gives
\[
 \|F_h^g(\theta)-F_h^g(\theta')\|_p
      \le C_{p,g} h^{-2}|\theta-\theta'|^{1/2}.
\]
Taking \(h=|\theta-\theta'|^{1/5}\) and using (2) gives an \(L^p\) modulus \(C_p|\theta-\theta'|^{1/10}\) for the fixed-parameter densities at zero. Kolmogorov, with arbitrarily large even \(p\), gives a continuous version \(J(\theta)\) on each whole rectangle. The fixed-parameter random variables can throughout be defined as limits of the chosen smooth occupation integrals on their individual probability-one events.

Here continuity of a version is not used as a substitute for simultaneous existence. Fix a smooth profile \(g\) and take \(h_n=1/n\), with a deterministic parameter mesh of spacing \(h_n^{12}\) and cardinality \(O(h_n^{-12d})\), where \(d\le2\) is the parameter dimension. Agreement of the modification on the countably many mesh points, (2), and Markov's inequality at error \(h_n^{1/4}\) give a failure probability at most \(C_{p,g}h_n^{p/4-12d}\), summable for a sufficiently large even \(p\). Off the mesh, the sheet has an almost-sure \(1/4\)-Hölder modulus on the relevant compact—in sheet coordinates by its Gaussian increment moments and Kolmogorov. The parametrizations and the normalization \(1/t\) are uniformly Lipschitz in the parameters, with the sheet bounded on that compact. Therefore the profile-integral difference between a parameter and its closest mesh point is \(O_{\omega,g}(h_n^{-2}h_n^3)=o(1)\). Uniform continuity of \(J\) and Borel–Cantelli now give \(F_{h_n}^g\to m_gJ\) uniformly.

Use this on the countably many members of two smooth profile sequences bracketing \(\frac12{\bf1}_{[-1,1]}\), with masses tending to one from below and above. As \(J\) is bounded on its compact and is nonnegative (by continuity and nonnegativity at a dense countable set), the bounds imply uniform convergence of the sharp-band density at \(h_n\). For \(h_{n+1}\le h\le h_n\), monotone band occupancy and the factors \(h_n/h_{n+1}\to1\) give uniform convergence at every positive \(h\downarrow0\). This proves the claimed local density for both families on common probability-one events. Denote the limit for \(V\) by \(J(a,t)\).

For the original antidiagonal, the substitution \(s=tv\) gives the sharp-band density of \(U_t(v)\,dv\) at bandwidth \(\eta/t\):
\[
 \frac{1}{2\eta}\int_0^t{\bf1}_{\{|W(s,t-s)|\le\eta\}}ds
   = \frac{1}{2(\eta/t)}\int_0^1{\bf1}_{\{|U_t(v)|\le \eta/t\}}dv .
\]
This Jacobian exactly cancels the bridge amplitude. Uniform bandwidth convergence just proved gives \(D_t\) continuously on \([1,2]\). As a normalization check, its fixed-time mean is \(\int_0^1(2\pi v(1-v))^{-1/2}dv=\sqrt{\pi/2}\): either use (1) and the smooth occupation formula or dominated convergence of the Gaussian small-band expectations. This is not a claim about a fixed-time discrete count.

## 3. A shrinking endpoint window rules out exceptional antidiagonals

For a fixed \(a\in(0,1/4]\), define the initial-window density \(D_{t,a}^{\rm ini}\) by integrating only over \(0\le s\le a\). Scaling the first sheet coordinate gives
\[
 \{a^{-1/2}W(av,t-av):(v,t)\in[0,1]\times[1,2]\}
 \ \overset d=\ \{W(v,t-av):(v,t)\in[0,1]\times[1,2]\},
\]
as continuous random fields, not merely pointwise. Spatial amplitude \(\sqrt a\) and the factor \(ds=a\,dv\) show, by the sharp-band result for \(V\), that the initial-window limits exist uniformly in \(t\) and
\[
 \{a^{-1/2}D_{t,a}^{\rm ini}:1\le t\le2\}
       \overset d=\{J(a,t):1\le t\le2\}
 \quad\text{in }C([1,2]).
 \tag{3}
\]
For example, the left normalized band expression is exactly the right type of expression with bandwidth \(\eta/\sqrt a\). For any countable sequence \(a\downarrow0\), all the initial limits and \(D_t\) exist together almost surely; the band comparisons give \(D_t\ge D_{t,a}^{\rm ini}\) for every \(t\).

At \(a=0\) the comparison fields are horizontal sections. The cited Theorem 3.3, transposing sheet coordinates if necessary, says that for \(\gamma\in(0,1/2)\) and small \(b>0\),
\[
 \mathbb P\!\left(\inf_{1\le t\le2}J(0,t)\le b\right)
 \le \exp\!\left[-\gamma\frac{\log(1/b)}{\log\log(1/b)}\right].
\]
The continuous versions agree on a dense countable parameter set; the underlying local time convention is exactly \(dv\)-occupation in their §1. Consequently the infimum is strictly positive almost surely. By joint continuity of \(J(a,t)\) on its entire compact parameter rectangle, \(J(a,\cdot)\to J(0,\cdot)\) uniformly almost surely there. Thus \(\mathbb P(\inf_{1\le t\le2}J(a,t)>0)\to1\). By (3) and pointwise domination, the fixed event \(\{\inf_{1\le t\le2}D_t>0\}\) has probability at least this for every such \(a\), hence probability one. No joint coupling of the original initial-window rescalings as \(a\) varies is asserted or needed.

Finally, \(c^{-1}W(cx,cy)\) is a standard sheet for each \(c>0\). The simultaneous scaling after integration makes the sharp-band expression for \(D_{ct}\) that for the rescaled sheet at \(t\) with bandwidth \(\eta/c\). Taking the countable scales \(c=2^j\), \(j\in\mathbb Z\), proves the claimed existence, local uniform convergence, continuity and strict positivity on all positive compact times. No extension through \(t=0\), and no conclusion about exceptional discrete antidiagonals, is needed.

## Earlier related results

Chen–Woessner (2025), [Proposition 4.2](https://doi.org/10.1007/s10959-024-01399-1), already prove affine-slice local-time continuity on interior rectangles. The distinct claims here are the full finite antidiagonal positive sharp-band simultaneous theorem and the companion parity-split Cox laws, not general affine-slice continuity.
