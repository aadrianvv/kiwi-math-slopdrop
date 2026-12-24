# A one-start renewal criterion for a random walk conditioned to die at zero

Research manuscript, 18 December 2026; independently checked within the project, not externally refereed. This is a functional companion to *The sharp automatic ladder-renewal threshold of Wachtel*. We only use its positive-time window, late-time bound and normalization, not its small-time estimate or its exponent condition.

## 1. Exact statement and relation to the old question

Let S be an integer-valued iid-increment random walk whose increment law has maximal affine span one. Suppose S_N/a_N, started at 0, converges with no centering to a nondegenerate strictly α-stable law Y_1, with norming a_N∈RV(1/α) and ρ=P(Y_1>0)∈(0,1). Use the stable convention of [Caravenna–Chaumont 2013, Hypothesis 2.1](https://arxiv.org/pdf/1204.6148#page=2). Put β=α(1−ρ)∈(0,1]. For a positive integer y, let T=inf{m≥1:S_m≤0} under the law started at y and write
\[
 W(y)=P_y(T<\infty,S_T=0),\qquad W(0)=1,\qquad V(y)=\sum_{0\le j\le y}W(j).
\]
We use P_y^↓ for the law obtained by conditioning on this event and absorbing the path at 0; its lifetime ζ is T under the conditional law. The event has positive probability for every y: the support has gcd one and contains positive and negative integers. A finite integer-coefficient representation of −y can be made nonnegative in all coefficients, using nonnegative combinations summing to 0 pairing every required value with a value of opposite sign. Arrange the positive increments first and the negative ones last; the path is positive until its last increment lands at 0.

Let y_N/a_N→x>0, where each y_N is a positive integer. Define the rescaled absorbed step path X_N(t)=S_{floor(Nt)}/a_N under P_{y_N}^↓, and set
\[
 r_N=\frac{W(y_N)}{\beta V(y_N)/y_N}.
\]
Then liminf r_N≥1. The following are equivalent: (i) r_N→1, (ii) {X_N} is tight in the usual Skorokhod J1 space D([0,∞)), and (iii) (X_N,ζ/N) converges jointly to the corresponding α-stable Lévy process started at x and conditioned to die at zero and to its lifetime. 

More precisely, let g be the density of the time-one meander endpoint of the *dual* Lévy process −Y, and let
\[
 f_s(x):=s^{-\rho-1/\alpha}g(xs^{-1/\alpha}),\qquad
 I(x):=\int_0^\infty f_s(x)\,ds .
\]
Along any subsequence on which r_N→r∈[1,∞] one has the exact lifetime limit
\[
 \operatorname{Law}(\zeta/N)\ \Longrightarrow\
 (1-r^{-1})\,\delta_0+r^{-1}\,\frac{f_s(x)}{I(x)}\,ds \quad (1/\infty=0). \tag{1}
\]
When r=1 the density is that of the continuum dying-at-zero process. When r>1 the atom of size 1−1/r is the precise loss through vanishing lifetimes; positive-start paths cannot be tight.

**Primary scope.** [Caravenna–Chaumont (2008), Remark 1.1 and Theorem 1.3, printed pp.173–174](https://www.numdam.org/article/AIHPB_2008__44_1_170_0.pdf#page=4) hypothesize global local renewal asymptotics (1.12) for their original conditioned-to-die functional theorem, valid also for starting scales tending to 0. They conjectured the renewal assumption would always hold; Wachtel (2010 online), Example 4, already refuted that strictly below the threshold, on reflection. The separate sharp threshold proves the global assumption whenever α(2−ρ)>1 in the original stable class, so their existing sufficiency applies even at starting scale zero there. This companion instead proves exact positive-start necessity and sufficiency along individual sequences, and quantifies every subsequential lifetime defect even when global renewal asymptotics fail. No necessity claim is made at x=0. The continuum h-transform is previously known, as is the fixed-lifetime bridge invariance theorem of Caravenna–Chaumont (2013); those results are used, not claimed. Caravenna–Chaumont (2008) call the negativity parameter ρ in several formulas; our β is the exponent of their strict descending ladder renewal.

## 2. Lifetime and non-tightness

Let \widehat S=−S be the dual walk, q_m(y)=P_0(\widehat S_j>0,\ 1≤j≤m,\widehat S_m=y), and R_m=P_0(\widehat S_j>0,\ 1≤j≤m). Reverse and negate the original increments of a path from y to 0 staying strictly positive at the intermediate times. Its reversed location sequence starts at 0, ends at y and is strictly positive after its start. The product of probabilities is the dual path probability. Thus exactly
\[
 W(y)=\sum_{m\ge1}q_m(y),\qquad P_y^\downarrow(\zeta=m)=q_m(y)/W(y). \tag{2}
\]
By strict record reversal for the dual, W is its ascending strict ladder renewal mass; V is the cumulative renewal. In particular β=α(1−ρ) and R_m∈RV(−ρ). All formulas can be applied with y_N along any subsequence.

For clarity the only renewal estimates needed are the following, with q and R evaluated for the dual. They were proved in §3 of the [threshold paper](wachtel-ascending-ladder-renewal-sharp-threshold.md) from [Vatutin–Wachtel (2009), equation (31) and Theorems 4–5](https://arxiv.org/abs/0711.1302); alternatively [Caravenna–Chaumont (2013), (3.20) and Proposition 4.1](https://arxiv.org/pdf/1204.6148#page=8) directly give the same inputs.

* Uniformly on fixed positive time bands δ≤m/N≤L, q_m(y_N)/(R_N/a_N)=f_{m/N}(x)+o(1).
* The normalized late sum satisfies limsup_N (a_N/(NR_N))Σ_{m>LN} q_m(y_N)≤C_x L^{-1/α} for L≥2. Indeed, q_m(y_N)≤C V(y_N)/(m a_m) there: the bound for endpoint scale tending to zero is (4.5), while for scales bounded away from zero use (4.3) and V(a_m)≍mR_m.
* The cumulative normalization is V(a_N)/(NR_N)→K>0 and I(x)=βK x^{β−1}. To see the constant without assuming local renewal asymptotics, sum the bivariate measure over 0<y≤a_N. The early time band contributes at most Σ_{m≤δN} R_m=O(δ^{1−ρ}NR_N); the late band is O(L^{-1/α}NR_N) by the preceding late bound uniformly for y≤a_N and summation in y. On compact bands the conditional meander endpoint limit gives K=∫_0^\infty∫_0^1 f_s(z)dz ds. Substitution s=x^αu in I gives its power law, and Tonelli gives I(1)=βK. In particular (NR_N/a_N)I(x)∼β V(y_N)/y_N.

The first estimate gives a universal lower bound by keeping m/N in [δ,L], then sending δ↓0 and L↑∞; hence liminf r_N≥1. Along r_N→r, a bounded continuous test supported in a positive compact time band has limiting lifetime integral r^{-1}∫\!test(s)f_s(x)/I(x)ds by (2) and Riemann summation. The late estimate and liminf r_N≥1 exclude mass at infinity, so the remaining mass is exactly the atom at zero in (1). Equivalently one can use weak compactness on the one-point compactification and identify every subsequential probability.

Suppose r>1 on a subsequence. For each η>0, with asymptotic probability at least 1−1/r the absorbed path has already reached 0 by η, although its start tends to x>0. Consequently the liminf probability of a deviation from its initial value by >x/2 before η is at least 1−1/r. Under J1 convergence the initial value and right continuity at time 0 imply the uniform vanishing of this initial oscillation on any compact set of paths: otherwise use a convergent subsubsequence in the compact set and its realizing time changes. This violates tightness. If r_N fails to tend to 1, its liminf and compactness of the extended interval provide a further subsequence with r>1. Thus tightness implies r_N→1.

## 3. Full path convergence and identification without a discrete reversal limit

Conditional on ζ=m, the original positive segment from y_N to 0 is exactly the strict positive bridge, with strictness only at the intermediate times; see (2.3) and Theorem 2.4 of [Caravenna–Chaumont (2013)](https://arxiv.org/pdf/1204.6148#page=3). If m/N→s>0, this theorem yields its unit-duration limit, started at x s^{-1/α} and ending at 0 when divided by a_m. Scaling the path in space by a_m/a_N→s^{1/α} and its duration to m/N→s then gives the stable conditioned bridge from x to 0 of duration s, continued as 0. This change is continuous in J1 at every converging pair with positive limiting duration: transplant the unit-segment time changes to [0,s] and [0,m/N], then extend them affinely to a common T>s+1. The endpoint value is zero, and the continuations are both zero.

The continuum absorbed bridge law varies continuously with s>0 by stable self-similarity and weak continuity of its unit-duration bridges in both endpoints (2013, immediately after (6.11)). Thus on every compact positive duration band, the conditional expectations of a bounded continuous test of the joint path and lifetime converge uniformly to their values under the continuum bridge at duration m/N: any contrary subsequence has a further subsequence with m/N→s in the band. With r=1, the limiting lifetime density is f_s(x)/I(x), with no mass at the lower or upper end. Removing the bands proves the claimed joint weak convergence with this random-duration bridge as limit.

We identify that mixture directly as the established dying-at-zero law. Write G_s^↑ for the density of the stable process conditioned to stay positive, relative to z^α dz. As in Caravenna–Chaumont (2013), (6.8)–(6.10), its density from a>0 to b>0 is the killed density divided by a^β b^{αρ}. The original and dual killed transition densities are transposes (Lebesgue duality for stationary independent increments, preserved by killing on (0,∞)); these weighted densities therefore satisfy G_s^↑(a,b)=\widehat G_s^↑(b,a), extending to either endpoint zero by their stated continuity at the boundary. By Caravenna–Chaumont (2008), (3.1) applied to the dual, its positive entrance law from zero is the time-one dual meander tilted by z^{αρ}, up to a constant. Stable scaling to time s gives its Lebesgue density c z^{αρ} f_s(z). Therefore
\[
 G_s^\uparrow(z,0)=\widehat G_s^\uparrow(0,z)=c z^{-\beta}f_s(z), \qquad z>0. \tag{3}
\]
For each 0<t<s and bounded F measurable on the initial segment through t, the stable bridge formula (2013, (6.11)) and the ordinary positive h-transform (6.6) now give
\[
 E^{\uparrow,s}_{x,0}[F]
  = \frac{E_x[F 1_{\{\tau>t\}} f_{s-t}(Y_t)]}{f_s(x)}, \tag{4}
\]
where τ is the first entrance of the original stable path into (−∞,0]. For example the ratio of the G's in (6.11) brings factors (Y_t)^{−β} and x^{β}, precisely cancelling the positive-transform factor (Y_t/x)^β. The bridge is positive on each proper initial interval by this absolute continuity, so the appended process first reaches 0 at its stated duration.

Integrating (4) against f_s(x)ds/I(x) over s>t yields
\[
 E[F;\zeta>t]=\frac{E_x[F1_{\{\tau>t\}}I(Y_t)]}{I(x)}
            =\frac{E_x[F1_{\{\tau>t\}}Y_t^{\beta-1}]}{x^{\beta-1}} .
\]
This is precisely (5.1) of Caravenna–Chaumont (2008), which determines the law of the absorbed process. Its first-zero time is the jointly convergent lifetime. This proof uses no time-reversal operation on discrete càdlàg interpolations, and needs local renewal convergence only at the chosen starting sequence.
