# Exact rare global increase points of one-dimensional random walks

Research manuscript, 19 December 2026. The proof was independently checked within this campaign.

[Peres, *Points of Increase for Random Walks*, Theorems 1.1 and 2.3](https://www.math.stonybrook.edu/~bishop/classes/math331.F18/Projects/PointsOfIncrease.pdf) and [Bishop–Peres, §6.12](https://www.math.stonybrook.edu/~bishop/fractalbook.pdf#page=199) bound the probability of a global point of increase above and below by constants times \(1/\log n\). In particular their upper bound already answers the yes/no part of [Péter Major, *On the set visited once by a random walk*, Remark 2, printed p.126](https://www.renyi.hu/~major/articles/random-walk.pdf#page=10) about singly visited non-extreme sites of simple walk. Major’s Lemma 3, factorial bridge factorization, and Csáki’s constant for simple walk in Remark 6 are also prior. We determine the universal exact probability constant, the logarithmic cluster law, and the conditional macroscopic location of these exceptional points. This does not address Major’s different almost-sure limsup constant.

## 1. Statements

Let \(S_0=0,S_1,\dots\) have i.i.d. real increments of mean zero and finite positive variance. A **strict** up-cut at \(j\in\{1,\dots,n\}\) means \(S_i<S_j\) for all \(0\le i<j\) and \(S_i>S_j\) for all \(j<i\le n\). Use nonstrict inequalities for the **weak** version. Fix either convention throughout; let \(N_n\) count the cuts and \(J_n\) be the first on \(N_n>0\). Set
\[
 q_k=\mathbb P(S_1,\dots,S_k\text{ positive in the chosen convention}),\quad q_0=1,\quad
 c=\lim_{k\to\infty}\sqrt{k}\,q_k,\qquad L=\frac{\pi c^2}{2}.
\]
Thus positive means strictly positive or nonnegative according to convention. We prove \(0<c<\infty\) below. For both conventions,
\[
   \mathbb P(N_n>0)\sim\frac{2}{\log n},\qquad
   \left(\frac{J_n}{n},\frac{N_n}{L\log n}\ \middle|\ N_n>0\right)
       \Longrightarrow (\mathcal A,\mathsf E),
 \tag{1}
\]
with independent arcsine \(\mathcal A\sim\operatorname{Beta}(1/2,1/2)\) and mean-one exponential \(\mathsf E\). Conditioned on occurrence, the difference between the last and first cut divided by \(n\) tends to zero in probability. Allowing the left endpoint as well, or excluding the right endpoint, does not change any assertion.

More precisely, for \(0<u<1\) let \(N_n(u)\) count the cuts no more than \(\lfloor n^u\rfloor\) time units after the first cut, including that cut. Set \(N_n(1)=N_n\). Then conditional on occurrence, jointly with the independent arcsine location, the finite-dimensional law of \(N_n(u)/(L\log n)\), \(0<u\le1\), converges to
\[
 {\cal I}(u)=\inf\{s>0:\Pi((0,s]\times(u,\infty))\ge1\},
 \tag{2}
\]
where \(\Pi\) is Poisson on \((0,\infty)^2\) of intensity \(ds\,dv/v^2\). In particular \({\cal I}(u)\) is exponential of mean \(u\). No path topology at \(u=0\) is asserted.

For one-dimensional simple symmetric walk, a singly visited site other than the overall minimum or maximum corresponds precisely to an interior strict cut in one of the two directions. Thus the probability that there is such a site is asymptotic to \(4/\log n\). Given that event, their count divided by \((\log n)/4\) tends to mean-one exponential, the direction is a fair coin, and the normalized first time and limiting log-window profile have the independent law above. The original maximum/minimum single-visit events are not included.

## 2. Survival and bridge coefficients

For completeness the usual strict and weak Sparre Andersen identities are
\[
 \sum_{j\ge0}q_jz^j=\exp\left(\sum_{j\ge1}\frac{z^j}{j}\mathbb P(S_j\gtrsim0)\right),
 \quad 0<z<1,
\]
with \(\gtrsim\) indicating the chosen strictness. In both cases
\(\sum_j j^{-1}|\mathbb P(S_j\gtrsim0)-1/2|<\infty\). One way to see the absolute summability under just a second moment is to truncate increments \(X\) at \(|X|\le\sqrt j\) and apply Berry–Esseen to the centered truncated law (whose variance is bounded away from zero eventually). The respective errors from changing the sample, its mean shift, and the central approximation are bounded by a constant times
\[
 j\mathbb P(|X|>\sqrt j)
 +\sqrt j\,\mathbb E[|X|;\,|X|>\sqrt j]
 +j^{-1/2}\big(1+\mathbb E[|X|^3;\,|X|\le\sqrt j]\big).
\]
The same bound works at a left or right c.d.f. value, since the Gaussian law has no atom. Each term times \(1/j\) is summable by changing the order of summation using \(\mathbb E X^2<\infty\). The generating function is thus a positive constant times \((1-z)^{-1/2}(1+o(1))\), and the monotone Tauberian theorem gives \(q_j\sim c/\sqrt j\).

Let \(p_j\) be the probability that the path of length \(j\) has its initial point as minimum and terminal point as maximum in this same convention, and \(p_0=1\). Split at \(k=\lfloor j/2\rfloor\). The forward left-half walk and the right-half increments read backward from \(S_j\) are independent walks of the same law. Both must stay positive in their own convention. If their final positions are \(a,b\), the additional condition is that both entire half-path maxima are below \(a+b\) (at most for weak). The respective positive-meander invariance principles are [Iglehart, *Functional central limit theorems for random walks conditioned to stay positive*](https://doi.org/10.1214/aop/1176996607) for killing on the nonpositive half-line, and [Caravenna–Chaumont, §2, equation (2.3), with its cited meander antecedents](https://chaumont.pages.math.cnrs.fr/rpdfiles/carcha.pdf#page=7) for nonnegative conditioning. After normalization by \(\sigma\sqrt k\), the two conditional paths converge to independent Brownian meanders; the ratio of the two half lengths tends to one. The limiting event has no boundary mass, since equality of either meander maximum with the sum of the endpoints would prescribe the continuously distributed independent other endpoint. If \(\beta\) is its probability, then \(p_j\sim 2\beta c^2/j\).

To evaluate \(\beta\), the simple symmetric strict case has \(c=1/\sqrt{2\pi}\), by the reflection principle, and \(p_j\sim1/(4j)\), which is precisely [Csáki’s evaluation in Major, Remark 6 and (3.7)–(3.9)](https://www.renyi.hu/~major/articles/random-walk.pdf#page=11). Equivalently, writing \(z=1/\cosh\theta\), first passage to \(m\ge1\) before a return to zero has transform \((z/2)\sinh\theta/\sinh(m\theta)\). The sum over \(m\) is asymptotic to \(\frac14\log(1/(1-z))\), and comparison with the \(p_j\sim 2\beta c^2/j\) limit already obtained gives the value. Thus \(\beta=\pi/4\) and in both conventions
\[
                         p_j\sim L/j.
 \tag{3}
\]

## 3. First cut, exact chance, and location

For a fixed \(j\), the cut probability is \(q_jq_{n-j}\) by reversing the prefix increments. Hence \(\mathbb EN_n\to\pi c^2=2L\), and more generally its mean cut-time measure tends weakly to \(2L\) times the arcsine law: apply the Riemann sum on each compact subinterval of \((0,1)\), and \(q_j\le C/\sqrt{j+1}\) bounds both end contributions.

On the event that \(j\) is a cut, absence of any earlier cut is decided by the prefix ending at \(j\). Indeed, when \(i<j\) is a cut within that prefix, all values from \(j\) onward are on the correct side because \(S_i\lesssim S_j\); conversely a global cut is a cut in the prefix. This argument works with either strictness. Thus **conditionally on \(J_n=j\)** the future increments have exactly the positive meander law of length \(m=n-j\), independent of the conditioned prefix. In a positive meander of length \(m\) starting at zero, let \(C_m\) count its cuts at the positive times \(1,\dots,m\). For any fixed \(h\ge1\),
\[
 \mathbb E\binom{C_m}{h}
 =\frac{1}{q_m}\sum_{\substack{\ell_1,\ldots,\ell_h\ge1\\
                            \ell_1+\cdots+\ell_h\le m}}
      \Big(\prod_{i=1}^h p_{\ell_i}\Big)q_{m-\sum_i\ell_i}
 \sim (L\log m)^h .
 \tag{4}
\]
The displayed product is exact by splitting at the specified cuts. For the lower bound in the equivalent restrict each gap to \(m/(h\log m)\) or less and use \(q_{m-\sum}/q_m\ge1\). For the upper, when the sum of gaps is at most \(\delta m\), the ratio is at most \((1-\delta)^{-1/2}(1+o(1))\) uniformly. Otherwise one gap is at least \(\delta m/h\), so its mass is \(O_{\delta,h}(1/m)\); summing that gap against the ratio \(q_{m-\sum}/q_m\le C\sqrt{(m+1)/(m-\sum+1)}\) costs \(O_{\delta,h}(1)\), with the other \(h-1\) gaps contributing \(O((\log m)^{h-1})\). Let \(\delta\downarrow0\). In particular the ordinary moments give \(C_m/(L\log m)\Rightarrow\operatorname{Exp}(1)\).

Conditioning on the first cut, \(\mathbb E N_n=\sum_j\mathbb P(J_n=j)[1+\mathbb EC_{n-j}]\). The total probability of any cut with \(j>n-n^{1-\epsilon}\) is \(O(n^{-\epsilon/2})\) by the single-cut first moment. Its contribution to the just-displayed sum is \(O(n^{-\epsilon/2}\log n)\) by the uniform mean bound from (4). On the remaining set the conditional mean lies between \((1-o(1))(1-\epsilon)L\log n\) and \((1+o(1))L\log n\). Using \(\mathbb E N_n\to2L\) and letting \(\epsilon\downarrow0\) proves the probability in (1). In particular \(\log(n-J_n)/\log n\to1\) conditionally on occurrence.

To see the location law, take a continuous test \(\varphi\) of the scaled cut time. In the conditional mean measure given \(J_n=j\), replacing its test \(\varphi((j+\ell)/n)\) by \(\varphi(j/n)\) costs at most
\[
 \omega_\varphi(\delta)(1+\mathbb EC_m)
       +2\|\varphi\|_\infty\sum_{\ell>\delta n}^{m}p_\ell q_{m-\ell}/q_m,
       \qquad m=n-j.
\]
The last sum is \(O_\delta(1)\) uniformly, by \(p_\ell\le C/(\delta n)\) and the uniform square-root bound on the \(q\) ratio. Integrate over the first cut; \(O_\delta(1)\mathbb P(N_n>0)\to0\), then let \(\delta\downarrow0\). With the near-terminal estimate above, division by \(L\log n\) converts the mean intensity into the unweighted occurrence law of the first cut, giving the arcsine law. Equation (4) and \(\log(n-J_n)/\log n\to1\) give the independent exponential mark via the same first-cut conditioning.

The entire cluster occurs on the same macroscopic time scale, not just most of its expected mass. In the conditioned future meander of length \(m\le n\), the expected number of cuts at displacement at least \(\delta n\) is \(O_\delta(1)\) by the preceding estimate. The chance of a cut in this region and with remaining time \(<n^{1/2}\) is \(O_\delta(n^{-1/4})\): use \(p_\ell\le C/(\delta n)\) and sum the ratio over the last \(n^{1/2}\) steps. Otherwise split at the **first** cut in this region. Absence of earlier cuts within the region is a prefix condition as before, and the future is again a meander. The conditional expected number of cuts remaining within the region, including that selected cut, is at least \(c'\log n\) by (4). The bounded mean therefore gives probability \(O_\delta(1/\log n)\) of the latter occurrence. These bounds are uniform in \(m\), proving the claimed conditional macroscopic collapse.

## 4. The logarithmic window law

Let \(f_\ell\) be the probability that a path of length \(\ell\) is a bridge counted by \(p_\ell\), with no interior cut. Factoring at its first cut gives
\[
    p_\ell=\sum_{i=1}^{\ell}f_i p_{\ell-i}.
\]
Thus the \(p_\ell\) are renewal masses, with the interarrival law \(f_\ell\). The law is proper since \(\sum p_\ell=\infty\): if \(P(z)=\sum p_\ell z^\ell\) and \(F(z)=\sum_{\ell\ge1}f_\ell z^\ell\), then \(1-F(z)=1/P(z)\to0\). Its tail is
\[
 \overline F(k)=\mathbb P(G>k)\sim\frac1{L\log k}, \tag{5}
\]
by (3), \(\sum_{k\ge0}\overline F(k)z^k=(1-F(z))/(1-z)\), and monotone Tauberian inversion.

A positive meander of length \(m\), read only for its cut roster through \(b=o(m)\), can be compared in total variation to this renewal. Here a roster may contain no cuts. If its ordered gaps are \(i_1,\dots,i_h\), their sum is \(l\le b\), and all edges of the roster are at positive times, its probability in the meander is
\[
  \Big(\prod_{j=1}^h f_{i_j}\Big)\frac{q_{m-l}}{q_m}
        \left(1-\sum_{i\le b-l} f_i\frac{q_{m-l-i}}{q_{m-l}}\right).
 \tag{6}
\]
This follows from the same first-cut partition, including the last requirement that there be no additional cut through \(b\). The renewal probability uses the identical product times \(\overline F(b-l)\). Since \(q\) is decreasing, the bracket in (6) is at most \(\overline F(b-l)\). Hence the meander law on this roster is dominated by the renewal law with factor \(q_{m-b}/q_m=1+o(1)\) as \(b=o(m)\). Both are probabilities, yielding \(o(1)\) total variation with **no** rate requirement on the asymptotic of \(q_m\). The formula also covers \(h=0\).

For i.i.d. gaps \(G_i\) with law (5) let \(R(t)=\max\{k:\sum_{i=1}^{k}G_i\le t\}\). The rescaled rare marks \((i/(L\log m),\log G_i/\log m)\), away from mark-height zero, have the finite-dimensional Poisson limits of intensity \(ds\,dv/v^2\), by independence and (5). In elementary terms, the probability of no mark above \(u>0\) among \(\lfloor s L\log m\rfloor\) gaps tends to \(e^{-s/u}\), and for joint constraints on index intervals and height thresholds the same calculation multiplies over disjoint index intervals. For \(O(\log m)\) gaps their sum is between their maximum and that maximum times the number of gaps. Thus fixed positive log-height thresholds for the sum and maximum can be squeezed by any arbitrarily small shift in height, and the diffuse limiting marks give the same inequalities. This proves joint finite-dimensional convergence of \(R(m^u)/(L\log m)\) to (2) over \(0<u<1\). Use (6) with \(b=m^{u_{\max}}\), for any fixed \(u_{\max}<1\), to transfer the limit to meander cuts.

The endpoint \(u=1\) follows jointly by monotone approximation from below. In the meander, the mean cut count at displacement \(\le m^u\) is \(\sum_{\ell\le m^u}p_\ell q_{m-\ell}/q_m\sim u L\log m\), uniformly for each fixed \(u<1\); the mean of the full count is \(\sim L\log m\). The normalized difference consequently has limsup expectation \(1-u\). In (2), \({\cal I}(u)\uparrow{\cal I}(1)\) almost surely as \(u\uparrow1\), since the Poisson heights are diffuse; thus the joint convergence extends to the endpoint by Markov's inequality.

Under the original occurrence event the future horizon \(m=n-J_n\) satisfies \(\log m/\log n\to1\) in probability. For each fixed \(u\in(0,1)\) the threshold \(n^u\) is between \(m^{u-\delta}\) and \(m^{u+\delta}\) with conditional probability tending to one, and the normalizing logs agree to relative \(o(1)\). Squeeze and let \(\delta\downarrow0\), using stochastic continuity of (2) at each positive deterministic \(u\). The first-cut factorization gives independence from its arcsine location: all deterministic horizons \(m\to\infty\) give the same conditional joint mark law, so conditioning on the first cut and taking bounded test functions gives the product limit. The inclusion of the first cut adds only \(1/(L\log n)\).

Finally, for nearest-neighbor simple walk every interior singly visited positive site is a strict up-cut, and every interior singly visited negative site is a strict down-cut: it cannot be revisited on either side, and if the suffix is on the other side it is instead the overall extreme. The site zero can be singly visited only as an extreme. A terminal cut adds only a possible extreme, with probability \(O(n^{-1/2})\). The two strict directions cannot occur together, as their strict ordering requirements for their two times contradict each other. Their respective rare event probabilities are equal by reflection. Apply (1)–(2) with \(c=1/\sqrt{2\pi}\), \(L=1/4\) to get the claimed once-visited corollary.
