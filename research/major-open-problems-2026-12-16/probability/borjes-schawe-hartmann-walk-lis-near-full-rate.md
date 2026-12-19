# The linear correction near a completely increasing walk

This companion sharpens the endpoint estimate for the [centered-walk LIS tail theorem](borjes-schawe-hartmann-centered-walk-lis-sharp-tails.md). Here the increments are arbitrary real iid, without a moment or drift assumption, and increase is weak. Write \(p=\Pr(X_1\ge0)\). Assume first that the increment law gives positive probability to each strict sign, so \(0<p<1\). Let \(r\) be the smallest integer \(j\ge1\) for which \(j+1\) iid increments can have nonnegative sum and contain a negative increment, with positive probability.

Let \(U_1,\ldots,U_r,V_1,\ldots,V_r\) be independent with the increment law conditional on being nonnegative, and \(X\) have the original law independently. Define
\[
 b=\Pr\!\left(X<0,\quad X+\max_{0\le j\le r}
     \left(\sum_{i=1}^{j}U_i+\sum_{i=1}^{r-j}V_i\right)\ge0\right),
 \qquad c=b/p>0.
\]
Let \(I_*(u)=\inf_{m\ge1}-m^{-1}\log Q(m,\lceil u m\rceil)\) be the endpoint-to-endpoint rate, where \(Q(m,k)\) is the probability of an anchored chain with at least \(k\) links in \(m\) increments. For every \(0<t\le1\) the **unanchored** right rate is
\[
 J(t)=\lim_{n\to\infty}-n^{-1}\log\Pr(L_n\ge tn)
      =t\inf_{u\in[t,1]}\frac{I_*(u)}u .                            \tag{1}
\]
In particular \(J=I_*\) on a neighborhood of 1, and
\[
 J(1-\varepsilon)= -\log p
 -\frac{\varepsilon}{r}\left[\log(1/\varepsilon)+1+\log(rc)\right]
 +O_X(\varepsilon^{1+1/r}).                                         \tag{2}
\]
For symmetric nonatomic increments, \(r=1,\ c=2/3\), because the negative magnitude and its two conditionally nonnegative neighbors are three iid continuous magnitudes. For the weak simple symmetric walk, \(r=1,\ c=1\), because either positive neighbor rescues an isolated negative increment by equality. Thus these two natural cases have different linear corrections even though both have \(p=1/2\) and leading correction \(-\varepsilon\log(1/\varepsilon)\). The centered case is part of the same walk-LIS package, not a second answer to the historical conjecture.

### 1. The endpoint partition function

A chain including time \(0\) and time \(m\) splits the \(m\) increments into consecutive intervals each with nonnegative sum. Write \(D_m=m-\) (maximum anchored link count), setting \(D_m=\infty\) if no anchored chain exists. In a partition attaining the optimum, split every interval of all nonnegative increments into singletons. The nonsingleton intervals now contain negatives and are repairs; their costs are length minus one, their total cost is \(D_m\), and each cost is at least \(r\) almost surely. A repair of cost \(r\) contains exactly one negative almost surely. Indeed any positive-probability event of a successful shortest repair with two negatives gives, after a fixed one of those negatives is removed, a shorter iid list with nonnegative sum and a negative entry with positive probability. The location pair can be fixed beforehand by a finite union. Finiteness of \(r\) follows by bounding a negative increment below on a positive-probability event and then using sufficiently many positive increments bounded away from zero.

Put \(Z_m(z)=\mathbb E[z^{D_m};D_m<\infty]\) for \(0<z<1\). We show
\[
 \limsup_{m\to\infty}m^{-1}\log Z_m(z)
     \le\log p+c z^r+O_X(z^{r+1})\qquad(z\downarrow0).               \tag{3}
\]
On a realization with finite cost, choose any maximizing anchored partition. Replace the support of each cost-\(r\) repair by the symmetric radius-\(r\) window around its single negative increment, clipped to \([1,m]\); this contains the original repair. Leave the support of each more expensive repair equal to its own interval. Merge overlapping supports. Each resulting component is an integer interval, disjoint from the other components, with cost equal to the sum of its repairs' costs. There are three types:

* An interior solo consists of one cost-\(r\) repair whose radius-\(r\) window lies entirely in \([1,m]\). All positions of this window other than the center are nonnegative, because every negative belongs to an actual repair and any other repair meeting the window would have merged into this component. Conditional on these \(2r\) neighbors being nonnegative, the event that the center is negative and repairable in at least one of the \(r+1\) possible short windows has probability exactly \(b\).
* A boundary solo is the same case with a clipped window. Its possible left endpoints belong to the first or last \(2r\) indices (take \(m>4r\)); we do not impose any sign constraint in its interval for the upper bound.
* Every other component has cost \(q\ge r+1\) (either one longer repair or at least two repairs) and length \(L\le3q\): each radius-\(r\) window has at most \(2r+1\le3r\) positions, and any longer unreplaced repair has length at most twice its cost. We impose no sign constraint inside such an interval.

For any particular disjoint candidate configuration, require all increments outside its component intervals to be nonnegative and impose the stated solo tests. Independence gives probability at most \(p^m c^{\#\mathrm{interior\ solos}}\prod p^{-L}\), where the product is over the nonsolo and boundary-solo intervals. Every true optimum supplies a configuration, and the total exponent of \(z\) equals its total component cost. Thus we upper bound \(Z_m(z)\) by summing these weighted probability bounds. After applying the bounds to actual disjoint candidates we may drop the disjointness restriction in the numerical sum and allow at each left endpoint independently: no component, an interior solo of weight \(c z^r\) (one window for that left endpoint), or a nonsolo with any \((q,L)\) as above of weight \(z^q p^{-L}\). The bounded number of possible boundary-solo locations and lengths multiply the bound by a factor bounded in \(m\) for fixed small \(z\). Consequently
\[
 Z_m(z)\le O_{X,z}(1)\,p^m
 \left(1+c z^r+\sum_{q\ge r+1}\sum_{1\le L\le3q}z^q p^{-L}\right)^m.
\]
The double sum is \(O_X(z^{r+1})\) for \(z<p^3/2\). This proves (3) without counting a short repair multiple times for different successful placements of its interval.

### 2. Matching separated repairs

For \(d=\lfloor\varepsilon m\rfloor\) and \(h=\lfloor d/r\rfloor\), choose \(h\) centers in \([r+1,m-r]\) of pairwise distance at least \(2r+1\). The number of choices is \(\binom{m-2r h}{h}\) by removing \(2r\) unused positions between consecutive centers. Require precisely these centers to be negative and each to pass its masked solo test. Their full windows are disjoint, so the probability is \(p^{m-h}b^h\) for each fixed choice. Choices give disjoint events by their exact negative-position sets. One successful short repair per center, with all remaining increments singleton, costs \(r h\le d\). Therefore
\[
 \Pr(D_m\le d)\ge p^m c^h\binom{m-2r h}{h}.
\]
After \(m\to\infty\), the logarithm divided by \(m\) on the right is
\(\log p+(\varepsilon/r)[\log(1/\varepsilon)+1+\log(rc)]+O_X(\varepsilon^2)\): for \(h/m\to a\downarrow0\), the binomial term contributes \(a\log(1/a)+a+O_X(a^2)\). Conversely \(\Pr(D_m\le d)\le z^{-d}Z_m(z)\). In (3) take \(z=(\varepsilon/(rc))^{1/r}\), giving the matching bound with error \(O_X(\varepsilon^{1+1/r})\). By Fekete's limit for \(Q(m,\lceil u m\rceil)\), this proves (2) for \(I_*\).

### 3. Unanchored rate without centering

Fekete, convexity and monotonicity of \(I_*\) follow by concatenation as in the main tail proof, which uses no moments for these steps. The function is finite between 0 and \(-\log p\) (its value at 0 need not be zero), continuous on \((0,1)\) by convexity, and continuous at 1 by the just-proved expansion. Set \(J_0(t)=\inf_{s\in[t,1]}s I_*(t/s)\). It is continuous on \(0<t<1\), since \(I_*(u)/u\) is continuous on each compact interval \([t_0,1]\) for \(t_0>0\).

For each \(k=\lceil tn\rceil-1>0\), a score of at least \(k+1\) yields an interval of length \(m\ge k\) with an anchored chain of \(k\) links. Its probability is bounded above by \(\exp[-m I_*(k/m)]\le\exp[-n J_0(k/n)]\). Summing at most \(n^2\) intervals proves the lower limit in (1). For the upper limit, fix \(s\in(t,1]\), use an interval of \(\min(\lfloor sn\rfloor,n-1)\) increments, and require an anchored score density slightly above \(t/s\). Apply Fekete and then interior continuity; for \(s=t\), use \(k\) nonnegative increments in the first \(k\) positions. At \(t=1\) the probability is \(p^{n-1}\). This proves (1).

The infinite endpoint slope from (2) and convexity imply \(I_*(u)/u\) increases on a neighborhood of 1. Precisely, all secant slopes there are larger than \(2(-\log p)\), whereas \(I_*(u)/u\le2(-\log p)\) for \(u\ge1/2\). Apply this comparison to each pair of nearby arguments. Thus the infimum in (1) is at \(u=t\) for \(t\) close to 1, and (2) holds for the unanchored rate.

If \(0<p<1\) but there are no strictly positive increments, the weak score is one plus the longest zero run among the \(n-1\) increments. A single run and a union bound over start locations give \(J(t)=-t\log p\), with no repair correction. If \(p=0\) or \(p=1\) the weak score is deterministically \(1\) or \(n\), respectively.
