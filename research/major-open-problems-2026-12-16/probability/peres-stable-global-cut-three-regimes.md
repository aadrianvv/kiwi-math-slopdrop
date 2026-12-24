# Global increase points for walks in stable domains of attraction: three exact regimes

Research manuscript, 19 December 2026. Independent review requested.

[Peres, *Points of Increase for Random Walks* (1996), Theorems 1.1 and 2.3](https://www.math.stonybrook.edu/~bishop/classes/math331.F18/Projects/PointsOfIncrease.pdf#page=3) gave order bounds for symmetric and finite-variance walks and the general first-cut comparison. The exact finite-variance rare-count/logarithmic-window law is a separate companion; [Mori (2022), §2.1.3](https://www.lptms.universite-paris-saclay.fr/francesco-mori/files/2022/10/115500_MORI_2022_archivage.pdf#page=66) gives the finite symmetric atomless bridge probability. In continuous time, [Bertoin (1994)](https://doi.org/10.1007/BF02213568) and [Doney (1996), §3.3](https://projecteuclid.org/journals/annals-of-probability/volume-24/issue-2/Increase-of-L%C3%A9vy-processes/10.1214/aop/1039639372.pdf#page=8) already identify the threshold for existence of **local** increase times of a stable Lévy process, and [Marsalle (1998)](https://doi.org/10.1023/A:1008667224090) gives continuous Hausdorff gauges and capacity criteria. The result here concerns exact finite-horizon **discrete** asymptotics throughout the domain of attraction. No identification of the limiting random closed set with the actual increase-time set of a coupled continuum path is claimed.

## 1. Statement

Let \((S_j)_{j\ge0}\) be a real i.i.d.-increment walk with \(S_0=0\). Suppose \(S_n/a_n\) converges without centering to a nondegenerate strictly stable law \(X_1\) with positivity parameter \(\rho=\Pr(X_1>0)\in(0,1)\); the Gaussian case is included. Work throughout in either the strict or the weak convention. Let \(\mathcal C_n\subset\{0,\ldots,n\}\) be the times \(j\) for which \(S_i<S_j\) for \(i<j\) and \(S_j<S_i\) for \(i>j\), with both inequalities weak in the weak convention. Write \(N_n=|\mathcal C_n|\) and, when nonempty, \(J_n=\min\mathcal C_n\) and \(K_n=\max\mathcal C_n\).

Put \(q_j=\Pr(S_1,\ldots,S_j\text{ all positive})\) and let \(p_j\) be the probability that a path of length \(j\) has its two endpoints in the appropriate convention as its initial minimum and terminal maximum. Take \(q_0=p_0=1\) and \(P_m=\sum_{i=0}^m p_i\). Then
\[
 q_n\sim n^{\rho-1}\ell(n),\qquad p_n\sim b n^{2\rho-2}\ell(n)^2,              \tag{1}
\]
where \(\ell\) is slowly varying and \(b=2^{2-2\rho}\beta\ge1\). Here \(\beta\) is the probability that the maxima of two independent copies of the stable meander of length one are both smaller than the sum of their endpoints.

- **Summable regime** (\(\rho<1/2\), or \(\rho=1/2\) and \(P_\infty=\sum_i p_i<\infty\)). The occurrence probability satisfies
  \[
       \Pr(N_n>0)\sim \frac{\mathrm B(\rho,\rho)}{P_\infty}\,n q_n^2 .
  \]
  Given occurrence, \(J_n/n\) tends to \(\operatorname{Beta}(\rho,\rho)\), independently of the entire roster of cut gaps after the first cut. The latter converges in total variation, on the countable space of finite gap sequences, to the defective renewal with finite step masses \(f_i\) and killing probability \(1/P_\infty\). Here \(f_i\) denotes the probability of a bridge of length \(i\) with no interior cut. In particular \(N_n\) tends to the geometric distribution on \(\{1,2,\ldots\}\) with success probability \(1/P_\infty\).
- **Nonsummable critical regime** (\(\rho=1/2,\ P_\infty=\infty\)). The occurrence probability is \(\sim\pi\ell(n)^2/P_n\). Given occurrence, \(J_n/n\) tends to the arcsine law and \((K_n-J_n)/n\to0\) in probability. For \(0<u<1\), put \(b_n(u)=\min\{j:P_j\ge u P_n\}\) and \(C_n(u)=|\mathcal C_n\cap[J_n,J_n+b_n(u)]|\), and take \(C_n(1)=N_n\). Jointly for any finitely many \(u\in(0,1]\), conditionally on occurrence,
  \[
      \left(\frac{J_n}{n},\ \frac{C_n(u)}{P_n}\right)
              \ \Rightarrow\ (\mathcal A,\mathcal I(u)),\qquad
      \mathcal I(u)=\inf\{s>0:\Pi((0,s]\times(u,\infty))\ge1\},               \tag{2}
  \]
  where \(\mathcal A\) is arcsine, independent of the Poisson process \(\Pi\) of intensity \(ds\,dv/v^2\). Thus the total normalized count has a mean-one exponential limit, including when the slow clock is not logarithmic.
- **Macroscopic regime** (\(\rho>1/2\)). Put \(\theta=2\rho-1\), \(\eta=1-\rho\), and \(d_n=\Gamma(\theta) n p_n\). Then
  \[
    \Pr(N_n>0)\longrightarrow A_\rho=\frac{\Gamma(\rho)^2}{b\Gamma(\theta)}\in(0,1).
  \]
  Given occurrence the joint limit of \((J_n/n,(K_n-J_n)/n,1-K_n/n)\) is a Dirichlet vector \((L,W,R)\) of parameters \((\eta,\theta,\eta)\). Independently of this vector, let \(Z\) be a \(\theta\)-stable subordinator of Laplace exponent \(\lambda^\theta\), pinned from 0 to 1 at a random time \(T\) having density \(h_t(1)/u_\theta(1)\) in \(t\), where \(h_t(x)\) is its transition density and \(u_\theta(x)=x^{\theta-1}/\Gamma(\theta)\). Put \(\mathcal R=\overline{\{Z_s:0\le s\le T\}}\), \(\mathcal L=\int_0^T\delta_{Z_s}\,ds\). Then jointly with the Dirichlet vector the scaled cut set and measure converge in the Hausdorff and weak topologies respectively:
  \[
    \left(\frac{\mathcal C_n}{n},\frac1{d_n}\sum_{j\in\mathcal C_n}\delta_{j/n}\right)
         \ \Rightarrow\ \left(L+W\mathcal R,\ W^\theta (x\mapsto L+Wx)_*\mathcal L\right).
                                                                            \tag{3}
  \]
  In particular \(N_n/d_n\) given occurrence tends to the Mittag–Leffler law with moments \(r!/\Gamma(1+r\theta)\) for integers \(r\ge0\).

Including or excluding either endpoint makes no difference to these limits.

## 2. Survival, bridge and roster identities

The Sparre Andersen generating function is \(Q(z)=\sum q_jz^j=\exp\{\sum_{j\ge1}z^j\Pr(S_j\gtrsim0)/j\}\), where \(\gtrsim\) denotes either comparison. Since the stable limit has no atom at zero, \(\Pr(S_j\gtrsim0)\to\rho\). After extracting \((1-z)^{-\rho}\) the remaining factor is slowly varying in \(1/(1-z)\): for \(z=1-1/t\) and \(z'=1-1/(ct)\), the absolute sum \(\sum |z^j-z'^j|/j\) is \(|\log c|\), the initial finite portion tends to zero, and the error factors \(|\Pr(S_j\gtrsim0)-\rho|\) on the tail are arbitrarily small. Monotone Tauberian inversion using decreasing \(q_j\) gives the first assertion of (1). In what follows take the normalization \(\ell(n)=n^{1-\rho}q_n\) for \(n\ge1\).

Split a bridge at \(\lfloor n/2\rfloor\). Its first half and the reverse-increment walk from the terminal end are independent positive meanders after imposing their own positivity. If their endpoints are \(a,c\), the remaining bridge conditions are that both maxima be below \(a+c\) (at most for weak). The unconditioned functional stable limit and [Chaumont–Doney, Theorem 6](https://chaumont.pages.math.cnrs.fr/rpdfiles/cd4.pdf#page=20) give the weak-meander convergence in \(J_1\). Their limiting-process hypotheses hold: the stable process is regular for both half-lines and does not drift to minus infinity. The original walk also cannot drift to minus infinity, since \(\Pr(S_n>0)\to\rho>0\).

For the strict-meander limit, for each \(n\) choose \(\epsilon_n>0\) so \(n\epsilon_n/a_n\le 1/n\) and the probability of \(S_j-\epsilon_n j\ge0\) for all \(1\le j\le n\) is at least \((1-1/n)\) times strict survival; this is possible by continuity from below at each fixed \(n\). To meet the no-drift-to-minus-infinity hypothesis on the approximating rows as well ([Chaumont–Doney, start of §4](https://chaumont.pages.math.cnrs.fr/rpdfiles/cd4.pdf#page=14)), make a further modification of each shifted increment with probability at most \(2\zeta_n\), where \(n\zeta_n=o(q_n)\) for strict \(q_n\): clip the original increment at bounds with tail probability at most \(\zeta_n\) and then independently replace the shifted clipped increment with probability \(\zeta_n\) by a positive constant sufficiently large to make its finite mean strictly positive. Each row now satisfies the drift condition. The first \(n\) steps agree with the shifted original walk except on an event of probability \(o(q_n)\); likewise on every fixed multiple of \(n\) the unconditioned disagreement probability tends to zero. Thus Theorem 6 applies with unchanged functional limit, while on the normalized first \(n\) steps the modification costs \(o(1)\) in conditional total variation and the deterministic shift vanishes uniformly. This proves strict-meander convergence.

The endpoint of the limiting meander has a density: conditional on the path through time \(1/2\), its remaining killed transition is a normalized restriction of a stable increment law with a density, as in the meander Markov description [Doney–Savov, §3](https://arxiv.org/pdf/1001.4872#page=6); equivalently use the killed-process \(h\)-transform in Chaumont–Doney's formulas (4.3)–(4.5). At either boundary of the two maximum comparisons one independent meander's endpoint is prescribed by the other path, an event of probability zero. The maximum and terminal value are continuous for \(J_1\), and the half normings have ratio tending to one. Thus \(p_n\sim \beta q_{\lfloor n/2\rfloor}q_{\lceil n/2\rceil}\). Positivity of \(\beta\) follows even without a meander support argument: the two positivity events for the complete forward and reversed increments are coordinatewise increasing, so Harris gives \(p_n\ge q_n^2\), as in Peres Lemma 2.2. The same convergence now yields (1) with \(b\ge1\).

A fixed cut has probability \(q_jq_{n-j}\). Let \(f_i\) be as in the statement, and let \(g_m\) be the (unconditioned) probability that the walk of length \(m\) is a positive meander and has no cut at times \(1,\ldots,m\), so \(g_0=1\). A cut inside either subpath between two specified cuts is equivalent to a global cut there: all values outside automatically obey its inequalities by comparison with the specified ends. The same is true before a specified first cut or after a specified last cut. This applies also to equalities under the weak convention. Split bridges at their first positive cut, and meanders at their first positive cut when one exists. Then
\[
       p_n=\sum_{i=1}^n f_i p_{n-i},\qquad
       g_n=q_n-\sum_{i=1}^n f_iq_{n-i}.
\]
In particular \(f_i\le p_i\). For power series \(P,Q,G,F\) of \(p,q,g,f\), respectively, \(P=1/(1-F)\) and \(G=Q/P\).

For any proposed complete nonempty roster \(j_1<\cdots<j_s\), splitting it into independent increment blocks gives
\[
   \Pr(\mathcal C_n=\{j_1,\ldots,j_s\})
       =g_{j_1}\prod_{i=2}^s f_{j_i-j_{i-1}}\,g_{n-j_s}.                   \tag{4}
\]
In the initial segment the condition is converted to the definition of \(g\) by reversing its increments and replacing heights by their distance below its terminal height. In particular
\[
 \Pr(J_n=j)=g_jq_{n-j},\qquad
 \Pr(J_n=l,K_n=r)=g_l p_{r-l}g_{n-r}.                                    \tag{5}
\]
Given only \(J_n=j\), future increments have exactly the positive meander law of horizon \(n-j\), independent of the conditioned prefix; given \(J_n=l,\ K_n=r\), the shifted roster in \([l,r]\) is the renewal of step law \(f\) pinned to \(r-l\) (the empty interior is permitted). Reversing all increments of the original walk exchanges the first and reflected last cuts, since \(S_n-S_{n-i}\) has the original walk's law.

## 3. Summable and critical regimes

If \(P_\infty<\infty\), \(F(1)=1-1/P_\infty\). We have \(g_n/q_n\to1/P_\infty\). In fact in \(\sum f_iq_{n-i}/q_n\), terms \(i\le n/2\) converge in sum to \(F(1)\) by dominated convergence and uniform regular variation; terms \(i>n/2\) are bounded by \(C p_n\sum_{j\le n}q_j/q_n=O(np_n)\) by (1). This tends to zero when \(\rho<1/2\), and also when \(\rho=1/2\) with finite \(P_\infty\), since then the sum of \(p_i\) over \(n/2\le i\le n\) tends to zero while \(p_i\asymp p_n\) uniformly there. Inserting in (5) gives the first location and occurrence by the regularly varying convolution \(q*q\). Precisely on compact subintervals \(j/n\in(0,1)\) use uniform convergence, and endpoint contributions are \(O(\delta^{\rho-\epsilon}n q_n^2)\) for \(j/n\) within \(\delta\) of either endpoint by \(g\le q\), Potter bounds with \(0<\epsilon<\rho\), and the elementary power sum. Conditional on first cut and \(m=n-J_n\), the probability of any fixed finite sequence of future gaps with sum \(a\) is \((\prod f_i)g_{m-a}/q_m\), which tends as \(m\to\infty\) to \((\prod f_i)/P_\infty\). These limits sum to one on the countable gap-sequence space, so convergence is in total variation. Since \(m\to\infty\) in conditional probability, the limit is independent of the first position.

Now take \(\rho=1/2\) and \(P_n\to\infty\). Formula (1) gives slow variation of \(P_n\) and \(n p_n=o(P_n)\): on each fixed multiplicative block the increment of \(P_n\) is comparable to \(n p_n\), and summing any fixed number of consecutive equally spaced logarithmic blocks backwards gives an arbitrarily large constant multiple of \(n p_n\). In particular \(\sum_{i\le n}g_i\sim 2\ell(n)\sqrt n/P_n\) by \(G=Q/P\) and Karamata. Thus on compact subsets of \(0<x=j/n<1\), the first-cut law \(g_jq_{n-j}\), divided by \(\ell(n)^2/P_n\), converges weakly to the density \([x(1-x)]^{-1/2}\). Indeed the rescaled cumulative \(g\) tends to \(2\sqrt{x}\), while \(q_{n-j}/q_n\) tends uniformly to \((1-x)^{-1/2}\) there. The left tail \(j\le\delta n\) is at most \(q_{\lfloor(1-\delta)n\rfloor}\sum_{j\le\delta n}g_j\), which is \(O(\sqrt\delta)\) in the limit on the same scale. The right first-cut tail has no larger probability than a left tail of the same length, by reversal and \(J_n\le K_n\). This removes both cutoffs, giving the stated probability and arcsine limit. Reversal gives the same limiting marginal for \(K_n/n\), so nonnegativity and boundedness of \((K_n-J_n)/n\) imply its conditional convergence to zero in mean.

In the future meander of horizon \(m\), let \(V_m\) count its positive-time cuts. For fixed integer \(r\ge1\),
\[
 \mathbb E\binom{V_m}{r}
      =\sum_{i_1+\cdots+i_r\le m\atop i_a\ge1}
                 p_{i_1}\cdots p_{i_r}\frac{q_{m-\sum i_a}}{q_m}
      \sim P_m^r.                                                        \tag{6}
\]
For a lower bound take all gaps at most \(\delta m/r\), use \(q_{m-\sum}/q_m\ge1\) and slow variation of \(P_m\). For an upper bound the sum with total gap at most \(\delta m\) has ratio at most \((1-\delta)^{-1/2}(1+o(1))\). Otherwise one gap is at least \(\delta m/r\), so its mass is \(O_{\delta,r}(p_m)\); summing that gap against the ratio costs \(O(mp_m)\) because \(\sum_{j\le m}q_j=O(m q_m)\). Other gaps cost at most \(P_m^{r-1}\) and \(mp_m=o(P_m)\). Let \(\delta\downarrow0\). The first-cut location stays away from the right endpoint with arbitrarily high limiting probability. Therefore \(P_{n-J_n}/P_n\to1\) conditionally, and (6) alone gives the independent total-count exponential limit.

For the full finite-dimensional clock, \(f\) is now proper, and for a renewal step \(G_1\)
\[
 \Pr(G_1>b)\sim\frac1{P_b},\qquad
 \mathbb E[G_1;\ G_1\le b]=o(b/P_b).                                      \tag{7}
\]
The first follows from the tail power series \((1-F(z))/(1-z)=1/[(1-z)P(z)]\) and monotone Tauberian inversion. The second follows by subtracting \(b\Pr(G_1>b)\) from \(\sum_{j=0}^{b-1}\Pr(G_1>j)\) and using Karamata at slow variation. At each fixed \(0<u<1\), \(P_{b_n(u)}\sim uP_n\), and \(b_n(u)\to\infty,\ b_n(u)=o(n)\). Indeed the relative \(P\)-jumps vanish and \(P_{\lfloor cn\rfloor}/P_n\to1\) for every \(c>0\).

Up to horizon \(b=o(m)\), the future meander cut roster is within \(o(1)\) in total variation of the ordinary renewal roster. If a sequence of gaps has sum \(a\le b\), its exact probability as the roster through \(b\) is
\[
 (\prod f_{i_a})\,\frac{q_{m-a}}{q_m}
       \left(1-\sum_{i\le b-a}f_i\frac{q_{m-a-i}}{q_{m-a}}\right).
\]
Here the product runs over the specified gaps; it is 1 for the empty roster. In the renewal formula the ratio before the bracket is 1 and the ratios inside are 1. Since \(q\) is decreasing, the first roster law is dominated by the second times \(q_{m-b}/q_m=1+o(1)\); both have total mass one. This comparison applies uniformly for \(m\ge\epsilon n\) and \(b=b_n(u)\).

For independent steps at index \(i/P_n\), the exceedances of the finitely many gap thresholds \(b_n(u)\) converge jointly to those of the Poisson marks above the corresponding heights \(u\). This is the multinomial rare-event limit on each interval of indices by (7), with independence on disjoint intervals. In testing a fixed bounded number \(sP_n\) of indices (in units of \(P_n\)), one can replace the cumulative step sum exceeding \(b_n(u)\) by the maximum step exceeding it. In fact if all these gaps are at most \(b=b_n(u)\), the expected sum of their truncated values is \(O(P_n)\,o(b/P_b)=o(b)\), so any difference in the two threshold tests has probability tending to zero. This proves the claimed finite-dimensional limit up to \(u<1\) by the roster comparison. To append \(u=1\), use (6) for the full future mean, and \(\sum_{i\le b_n(u)}p_i q_{m-i}/q_m\sim uP_n\) for the truncated future mean, uniformly with \(m\ge\epsilon n\). Thus the expected normalized difference is \(1-u+o(1)\) there. First send \(u\uparrow1\) (the diffuse Poisson marks give \(\mathcal I(u)\uparrow\mathcal I(1)\) almost surely), then \(\epsilon\downarrow0\). The deterministic-horizon estimates for \(m\ge\epsilon n\) prove independence of first location by conditioning in (5).

## 4. Macroscopic phase: first/last law

Let \(\rho>1/2,\ \theta=2\rho-1,\ \eta=1-\rho\). The power series satisfy \(P(1-1/n)\sim b\Gamma(\theta)n^\theta\ell(n)^2\) and \(Q(1-1/n)\sim\Gamma(\rho)n^\rho\ell(n)\). Nonnegative-coefficient Karamata for \(G=Q/P\) gives
\[
       \sum_{j\le n}g_j\sim
            \frac{\Gamma(\rho)}{b\Gamma(\theta)\Gamma(1+\eta)}
                \frac{n^\eta}{\ell(n)}.                                  \tag{8}
\]
The first-law density on the interior of \([0,1]\) now tends by (5) to
\(\frac{\Gamma(\rho)}{b\Gamma(\theta)\Gamma(\eta)}
 x^{\eta-1}(1-x)^{\rho-1}\). This uses the weak convergence on compact intervals of \(\ell(n)n^{-\eta}\sum_j g_j\delta_{j/n}\) to the indicated \(x^{\eta-1}\) density without the last factor. Left cutoff error is \(O(\delta^\eta)\) as before by (8), and right cutoff error is no bigger by reversal. Integrating gives \(\Pr(N_n>0)\to A_\rho\). This constant is positive. It is less than one because the event
\[
  S_{\lfloor n/3\rfloor}>0>S_{\lfloor2n/3\rfloor},
                  \qquad S_n<S_{\lfloor n/3\rfloor}
\]
rules out any cut: before the first marked time there is the incompatibility of initial zero and the later negative value; between the marked times there is a positive earlier value and a negative later value; after the second marked time the positive earlier value is greater than the terminal value. The endpoints and the marked times themselves are ruled out by the same strict comparisons. This event has positive limiting probability, for example by taking the three normalized block increments respectively in \((1,2),(-4,-3),(-1,0)\), using stable scaling, independent increments and full support of the non-one-sided stable law.

For first and last cuts use \(x=l/n,\ y=1-r/n\). On compact subtriangles with \(x,y,1-x-y>0\), the product formula \(g_lg_{n-r}p_{r-l}\) and uniform regular variation give the limiting density
\[
    \frac{\Gamma(\rho)^2}{b\Gamma(\theta)^2\Gamma(\eta)^2}
       x^{\eta-1}y^{\eta-1}(1-x-y)^{\theta-1}.
\]
Here the two \(g\)'s use their weak measures from (8), and \(n^{2\eta+\theta-1}=1\). Its integral on the open triangle equals \(A_\rho\) by the Dirichlet integral. This is already all the limiting occurrence mass, so no mass remains on the boundary or diagonal; no pointwise Tauberian conclusion for \(g_j\) is needed.

## 5. Pinned renewal: measure and support

A renewal with step law \(f\) has probabilities \(p_j\) of visiting \(j\). Consider its closed set \(R_m\) of renewal times in \([0,m]\) divided by \(m\), conditional on visiting \(m\), and its counting measure \(\nu_m\) on that set divided by \(d_m\). We prove convergence to \((\mathcal R,\mathcal L)\) defined in §1. The usual conditioned stable regenerative-set limit under regular variation of the **interarrival mass** is [Caravenna–Sun–Zygouras, Proposition A.8](https://pmc.ncbi.nlm.nih.gov/articles/PMC4739578/pdf/#page=34); below we use only our pointwise asymptotic for the **renewal mass** \(p_m\).

For ordered distinct interior sites \(0<j_1<\cdots<j_s<m\), the conditional joint visit probability is \(p_{j_1}p_{j_2-j_1}\cdots p_{m-j_s}/p_m\). Thus the corresponding ordered factorial-measure integrals after scaling by \(d_m^s\) tend to the integrals with density
\[
 \frac{u_\theta(x_1)\,u_\theta(x_2-x_1)\cdots u_\theta(1-x_s)}{u_\theta(1)}.
                                                                            \tag{9}
\]
Interior Riemann sums follow from regular variation. For each fixed \(0<\theta'<\theta\), Potter bounds give \(p_j/p_m\le C((j+1)/m)^{\theta'-1}\) for \(0\le j\le m\), including \(j=0\) by \(m^{\theta-\theta'}\ell(m)^2\to\infty\). The normalized sum with any gap \(\le\delta m\) is \(O(\delta^{\theta'})+o(1)\): sum the other gaps by repeated use of \(\sum_{i=0}^M(i+1)^{a-1}(M-i+1)^{c-1}\le C_{a,c}(M+1)^{a+c-1}\) for \(a,c>0\), then sum the small-gap power. This proves (9) with continuous test weights. Repeated sites cost at least one fewer factor of \(d_m\), and the two deterministic endpoints have mass \(2/d_m\); all ordinary mixed moments therefore converge as well.

For the pinned subordinator, let \(h_t(x)\) denote its positive stable density. Its potential \(\int_0^\infty h_t(x)\,dt=u_\theta(x)\) follows by Laplace transform and stable scaling. At each duration \(t>0\), use the ordinary subordinator bridge with endpoint 1 defined by the density transition/residual density ratios. On each interval \([0,t-\epsilon]\) it is absolutely continuous with respect to the unpinned law, and bridge reversal of the increments implies continuity at the terminal endpoint as well as right continuity at the initial endpoint. The support of \(\mathcal L\) is consequently the whole closed range \(\mathcal R\): any neighborhood of a path value before \(t\) has a positive interval of time by right continuity, and the terminal point is a limit of such values. Mixing duration with density \(h_t(1)/u_\theta(1)\) cancels the bridge denominator. Integrating over the ordered times in a product of occupation measures and over the duration, all \(s+1\) time gaps independently integrate to potentials, giving exactly (9). In particular
\[
 \mathbb E T^s=s!\,\Gamma(\theta)/\Gamma((s+1)\theta).
\]
This follows either by integrating (9) or by the Laplace transform of \(\int t^s h_t(x)\,dt\). All exponential moments of \(T\) are finite by this formula. Total first moments of \(\nu_m\) yield tightness on the compact state interval, higher moments give uniform integrability for mixed moment limits, and the displayed growth determines the joint law of bounded continuous test integrals. Hence \(\nu_m\Rightarrow\mathcal L\).

To upgrade this to joint Hausdorff convergence, take any subsequential joint limit of \((R_m,\nu_m)\) and couple it with a.s. convergence. Support of the limiting measure is contained in the limiting closed set. For the reverse inclusion, fix a closed interval \(I=[a,c]\subset(0,1)\) and an open interval \(J\) compactly inside \((0,1)\) containing \(I\). Take a nonnegative continuous \(\phi\) supported in \(J\) and equal to one on \(I\) plus a small collar of width \(\delta>0\). When \(R_m\) meets \(I\), stop at its first renewal in \(I\), say \(j/m\). The conditional remaining roster is the same renewal pinned at \(m-j\), by independence of later gaps before the endpoint conditioning. For a fixed continuous \(0\le\chi\le1\) supported in \([0,\delta]\) with \(\chi(0)>0\), the mass \(\nu_m(\phi)\) is at least \((d_{m-j}/d_m)\nu_{m-j}(\chi)\). The ratio is uniformly bounded below since \(j/m\in I\); \(\nu_{m-j}(\chi)\) converges in law uniformly over these deterministic lengths to \(\mathcal L(\chi)>0\) almost surely. Therefore the limsup probability of \(R_m\) meeting \(I\) and \(\nu_m(\phi)\le t\) tends to zero as \(t\downarrow0\). In the a.s. coupling this rules out a limit-set point in \(\operatorname{int}(I)\) while the limit measure vanishes on \(J\). Use countably many rational intervals \(I,J\); endpoints already lie in \(\operatorname{supp}\mathcal L\). Thus every subsequential closed set is \(\mathcal R=\operatorname{supp}\mathcal L\), jointly with its measure.

Apply this deterministic-length pinned limit to the exact conditional law (4), with \(m=K_n-J_n\). By the Dirichlet limit \(m/n\) stays away from zero with arbitrarily high probability. Conditional application to deterministic lengths tending to infinity gives the independent pinned limit before rescaling, and \(d_m/d_n\to W^\theta\) by uniform regular variation. This proves (3). Finally \(W\sim\operatorname{Beta}(\theta,1-\theta)\) is independent of \(T\), so the moments of \(W^\theta T\) are \(s!/\Gamma(1+s\theta)\); this is also the inverse \(\theta\)-stable subordinator at level one (directly integrate its tail probability using Laplace transform).

The probability that either endpoint is a cut is at most \(2 q_n\), negligible relative to occurrence in each case by (1) and the stated asymptotics (at criticality \(P_n\) is slowly varying). Changing endpoint conventions therefore does not change any limit.