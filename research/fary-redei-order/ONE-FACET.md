# Fáry–Rédei at one excess facet in high dimension

Research draft. Proposed proof, pending independent review.

## 1. Theorem

Fix $0<\eta\le1/2$. In all sufficiently large dimensions $n$ (depending only on $\eta$), every full-dimensional polytope $K$ with at most $n+2$ **facets** has an interior point $p$ such that, simultaneously for $\eta\le a\le1-\eta$, $b=1-a$,
$$
 f_a(K,p):=\frac{|\operatorname{conv}(a(K-p),b(p-K))|}{|K|}
 \le M_n(a):=\max_j\binom nj a^j b^{n-j}.
 \tag{1}
$$
There is strict inequality throughout for nonsimplices. At $a=1/2$ this gives the sharp Fáry–Rédei bound $\binom n{\lfloor n/2\rfloor}$ after dilating by two.

The question is [Artstein-Avidan, Einhorn, Florentin and Ostrover, *On Godbersen's conjecture*, (4), Conjecture 1.2 and Lemma 2.1](https://arxiv.org/pdf/1408.2135). The count here concerns **facets**, not vertices: already products of two simplices can have order $n^2$ vertices. The assertion about the optimally translated hull does not follow just by bounding mixed volumes, as in the Godbersen inequality ([Kotrbatý and Mouamine](https://arxiv.org/pdf/2607.20387), [Fryš, Kotrbatý, Mouamine and Wang](https://arxiv.org/pdf/2610.06806)); compare also [Fryš and Kotrbatý, Conjectures 1.11 and 9.3](https://arxiv.org/pdf/2609.08612). We do not use these results. We do not claim (1) in all dimensions, for arbitrary numbers of facets, or uniformly down to either endpoint. Our center need not be the centroid.

There are two regimes. In the first, the prismatoid carrying the hull as a projection loses substantially more in mass than the projection can gain from fluctuating facet slopes. In the other, the cut can be so improbable that ordinary concentration estimates on the scale of the mass are useless. We compare **relative** losses after exponential tilting and use both possible endpoints of a median interval.

Write $N=n+1$. It suffices to prove (1) at **resonances** $a=k/N$ for integers $k$ in $[\eta N/2,(1-\eta/2)N]$, with one center independent of $k$. Indeed, after division by $b^n$ the log of the right side is piecewise linear in $\log(a/b)$ with just these possible breakpoints in that range. The log of the left side after the same division is convex. To see this, fix a parameter, triangulate the facets of the hull using its vertices and form pyramids to 0. As the parameter varies, keep the labels of these vertices (choose either at a tie) and rescale each according to its label. The cones of the pyramids are unchanged, so the new pyramids have disjoint interiors and stay in the new hull. Their total volume is a positive exponential sum in the parameter $\log(a/b)$. The hull volume is the supremum of these sums by exactness at the starting values. This proves the reduction, including strictness, for large $n$.

## 2. Coordinates

A simplex has (1) with equality at its centroid; see also §3. Suppose $K$ has $N+1$ facets. Use the cone $D$ over $K$ at height $z=1$ in dimension $N$. The facet forms embed it in the nonnegative orthant with one linear relation. Indeed their joint kernel is zero by pointedness; the image of the ambient space is a hyperplane, and intersecting it with the orthant gives exactly $D$. Rescale coordinates so the relation is
$$
 X_0+\sum X_i=Y_0+\sum Y_j ,
$$
with possible further coordinates free of the relation. Each side has at least two terms since the cone has interior and all inequalities are irredundant. Choose $X_0,Y_0$ of least height coefficient on each side. The sum of these two coefficients is positive by testing the corresponding pair-ray. By a common rescaling of the related coordinates and adding multiples of the relation we can therefore write the height coefficients as
$$
 1-\tau,\quad A_i-\tau,\quad \tau,\quad B_j+\tau,
 \qquad A_i\ge1,\quad B_j\ge0.
$$
The free coordinates can be scaled to have coefficient one.

Let $\tau$ vary in $[0,1]$ and consider
$$
 d(\tau)=\sum_i (A_i-\tau)^{-1}-\sum_j (B_j+\tau)^{-1}.
$$
This is strictly increasing, with the appropriate one-sided infinite limits allowed. Take its zero if there is one, the left endpoint if it is everywhere positive, and the right endpoint otherwise. Interchanging $X,Y$ if needed, we may suppose $0\le\tau\le1/2$ (interchange sends $\tau\mapsto1-\tau$ and changes the sign of $d$). All nonroot coefficients are positive. Multiply each nonroot coordinate by its height coefficient, denoting the resulting $n$ coordinates by $q=(q_i)$. Write $x=X_0$, $y=Y_0$, and let $w_i$ be the reciprocal nonroot coefficients with the indicated signs in $d$, or 0 for the free coordinates. Thus
$$
 D:\quad q,x,y\ge0,\quad y=x+w\cdot q,\qquad
 z=(1-\tau)x+\tau y+\sum_i q_i ,
 \tag{2}
$$
$$
 (1-\tau)w_i\le1,\quad -\tau w_i\le1,\qquad
 d=\sum_i w_i\ge0,\quad \tau d=0 .
$$
Our center $p=m/N$ has $m=(q=\mathbf1,x=1,y=1+d)$ and $zm=N$.

For $s\in\mathbb R$, $s^+=\max(s,0)$ and $s^-=(-s)^+$. Use independent rate-one exponentials $E_i$, and for any subset $S\subset[n]$ put
$$
 D_S=\sum_{i\in S}w_i E_i,\quad
 d_S=\sum_{i\in S}w_i,\quad \sigma_S^2=\sum_{i\in S} w_i^2,\quad
 \phi(s)=\tau s^++(1-\tau)s^-,\quad F(s)=e^{-\phi(s)},\quad Z_S=\mathbb E F(D_S).
$$
Omit the subscript for the full set on $\sigma,Z$. In $dq\,dx$ coordinates,
$$
 \int_D e^{-z}=Z :
$$
integrate first from $x=(w\cdot q)^-$ upwards.

## 3. The exact projected law

On the ambient space of (2) let
$$
 G(v)=\min_{U-V=v,\ U,V\in D} (zU/a+zV/b)
$$
be the gauge of $C=\operatorname{conv}(aK,-bK)$. At points of differentiability set
$$
 \theta=(a z+ab\,\mathrm d G)m.
$$
Then
$$
 2Nab f_a(K,p)=Z^{-1}\int e^{-G(v)}|\theta-Na|\,dv .
 \tag{3}
$$
Indeed project along $p$ onto $\{z=0\}$. A facet of $C$ of normalized form $h$ (support 1) projects with volume $N|hp|$ times its pyramid volume in coordinates using $z$ as transverse height. This follows by adjoining $p$ to a tangent parallelepiped. Each side covers once, up to null sets. The integral of $e^{-G}$ on its cone is $N!$ times its pyramid volume, and $\int_D e^{-z}$ equals $(N-1)!$ times the section volume at $z=1$ in the same coordinates. The constant change of volume element cancels, giving (3).

Here is a direct disintegration. For $v$ with nonroot part $q$, take $S=\{i:q_i>0\}$, $T=S^c$, $s=|S|$, and write $q_i=a E_i$ on $S$ and $q_i=-b E_i$ on $T$ as change of variables. The optimal nonroot split is $q^+,q^-$. Indeed a common addition $l\ge0$ increases $zU$ at fixed $x_U$ by $\sum_i(1+\tau w_i) l_i$, whereas the minimum feasible $x_U$ decreases by at most $(w\cdot l)^+$, from the four root inequalities. The former dominates by (2); minimizing $zU$ is equivalent to minimizing the gauge cost.

Now set $A=aD_S^-$, $B=bD_T^-$, $h=x_v-A+B$. The optimal $x_U,x_V$ are $A+h^+,B+h^-$. Therefore
$$
 G=\sum_i E_i+\phi(D_S)+\phi(D_T)+h^+/a+h^-/b.
$$
Also $\theta=\mathrm d(zU)m$ since $zU=abG+a zv$. For $h<0$, $zU=A+\sum_{i\in S}(1+\tau w_i)q_i$, so
$$
 \theta=s+\lambda_S,\qquad
 \lambda_S=
 \begin{cases}
 \tau d_S & D_S\ge0,\\
 -(1-\tau)d_S & D_S<0.
 \end{cases}
$$
For $h>0$ the same calculation on $V$ yields $\theta=s+1-\lambda_T$. The zero cases with all participating coefficients zero cause no ambiguity.

Thus in (3) sample $S$ by independent bits of parameter $a$, and independently sample a further bit $J$ of parameter $a$ and the exponentials $E_i$. Use $J=1$ for $h>0$. The right side is exactly
$$
 \mathbb E\frac{F(D_S)F(D_T)}{Z}
 \left|s+J-Na+(1-J)\lambda_S-J\lambda_T\right|.
 \tag{4}
$$
Here $\int_{h<0} e^{-h^-/b}\,dh=b$ and the other integral gives $a$. For a simplex use the same computation with $w=0$ (the ordinary positive orthant). Then $s+J$ is binomial $(N,a)$ and
$\mathbb E|s+J-Na|=2Nab M_n(a)$, by telescoping the upper tail at $\lfloor Na\rfloor$.

In general
$$
 R_S=\frac{Z_S Z_T}{Z}\le1,\qquad
 1-R_S=\frac1Z\,\mathbb E\left[
 F(D_S+D_T)(1-e^{-\min(|D_S|,|D_T|)})\,\mathbf1_{\{D_S D_T<0\}}\right],
 \tag{5}
$$
by the piecewise linear formula for $\phi$. Expectations here are over exponentials for the specified partition.

## 4. Splitting the regimes

Argue along any hypothetical sequence of failures of strictness for our center, with $n\to\infty$, at the specified resonances. All comparisons may depend on $\eta$, and on any fixed upper bounds explicitly assumed along a subsequence. Set $k=Na$ throughout.

We record two elementary facts used below.

* A nonconstant linear combination of independent exponentials of standard deviation $s_0$ and mean $\mu$ has density at most $C s_0^{-1}e^{-c|x-\mu|/s_0}$, and at least $c/s_0$ on $|x-\mu|\le c s_0$. Indeed the density is log-concave by convolution. To recall the bounds, normalize to mean zero and variance one. From the mode of height $M$ the density drops below $M/2$ within distance $3/M$ on either side by integration, giving exponential decay thereafter by log-concavity. Hence the second moment about the mode is $O(M^{-2})$, so $M=O(1)$; Chebyshev gives $M\gtrsim1$, and the mode is bounded. This proves the upper estimate. The bounded fourth moment implies $\mathbb E|X|\gtrsim1$, so each side of zero has first absolute moment bounded below. The tail estimate then gives a point of density bounded below a bounded distance away from zero on each side, and log-concavity proves the lower estimate.
* For centered weights $\sum v_i=0$, $\sum v_i^2=L^2>0$, the sum over a random subset has both positive and negative fluctuations of size between $c L$ and $C L$, each with probability bounded below. This holds for independent bits and for a uniform fixed-size subset, when the proportion is bounded away from 0 and 1. In both cases the variance is comparable to $L^2$ by the first two inclusion probabilities, and the fourth moment is $O(L^4)$. For the latter, expand by distinct indices: the all-equal, triple-single and two-pair sums are $O(L^4)$ by centering; the double-single-single sum has inner ordered distinct-pair sum $2v_i^2-L^2$ for fixed doubled $i$, and the all-distinct sum follows by subtraction from $(\sum v_i)^4=0$. Each type gets just its common inclusion probability. Now use the same first absolute moment argument as above. For weights of nonzero sum, subtract their average in the fixed-size case; the fourth moment about the subset mean is still $O((\sum v_i^2)^2)$.

When $d>0$ we have $\tau=0$. Introduce $r>0$ uniquely defined by
$$
 \sum_i\frac{w_i}{1+r w_i}=0,\qquad 1+r w_i>0 .
$$
Indeed there is a negative coefficient, and the sum decreases strictly to $-\infty$ at the first pole. Write
$$
 u_i=\frac{r w_i}{1+r w_i},\quad \sum u_i=0,\quad u_i<1,\qquad
 \rho^2=\sum u_i^2,\qquad
 I=\sum_i-\log(1-u_i)=\sum_i g(u_i),\quad g(u)=-\log(1-u)-u .
 \tag{6}
$$
For $S\subset[n]$, let $W_S=\sum_{i\in S}u_i E_i$, $I(S)=\sum_{i\in S}-\log(1-u_i)$. A change of exponential rates gives, for nonnegative measurable $H$,
$$
 \mathbb E H(D_S)=e^{-I(S)}\mathbb E[e^{W_S} H(W_S/r)] .
 \tag{7}
$$
The same formula applies to joint functions by rescaling each $E_i$ on $S$ by $1/(1+r w_i)$. We separate $d=0$ or bounded $I$ from the case $I\to\infty$, passing to subsequences as necessary.

## 5. The mass-dominated regime: $d=0$ or bounded $I$

Here $d=O(\sigma)$. For $d>0$ this follows from $d=\sum_i w_i u_i$, since bounded $I$ keeps $u_i$ in a compact subinterval of $(-\infty,1)$ and $\rho=O(1)$ by (6).

Put $m_0=\min(1,\sigma)>0$. We claim that, for independent bits as in (4),
$$
 \mathbb E(1-R_S)\gtrsim m_0,\qquad
 \mathbb E(1-R_S)^2\lesssim m_0^2,\qquad
 \mathbb E\frac{F(D_S)F(D_T)}Z (|\lambda_S|+|\lambda_T|)\lesssim m_0 .
 \tag{8}
$$

First take $d=0$ and $\tau\sigma\to\infty$. The density bounds about zero give $Z\asymp(1+\tau\sigma)^{-1}$; for any subset $T$ the density upper bound gives $Z_T\lesssim(1+\tau\sigma_T)^{-1}$. Since $\max_i|w_i|\le1/\tau$ by (2), the variance of $\sigma_T^2$ is at most $\sigma^2/\tau^2$. Consequently $\Pr(\sigma_T<c_\eta\sigma)=O((\tau\sigma)^{-2})$, and similarly for $S$. Thus $\mathbb E R_S=o(1)$ by splitting according to both estimates and using $R_S\le1$. Also $\mathbb E[Z_T/Z]=O(1)$ and likewise for $S$. For every fixed subset,
$$
 \mathbb E[F(D_S)|\lambda_S|]\le C .
$$
Indeed this amounts on either half-line to bounding the integral of $|d_S|\alpha e^{-\alpha|x|}$ against the law of $D_S$, with $\alpha=\tau$ or $1-\tau$. On $|x|\ge |d_S|/2$ the integrand is bounded; on the remainder the density bound gives a density $O(1/|d_S|)$, sufficient by integration. Zero means contribute nothing. Independence of the two sides now gives (8).

Otherwise, passing to a subsequence, $\tau\sigma$ is bounded and $Z\gtrsim1$: the estimate at zero works for $d=0$; when $d>0$ we have $\tau=0$ and $D_{[n]}$ has a fixed positive chance of exceeding its mean. The preceding uniform estimate and $|\lambda_S|\le|d_S|$ give the third bound in (8), since $\mathbb E d_S^2=O(\sigma^2)$. Likewise (5) bounds $1-R_S$ by $C\mathbb E|D_S|$ for each partition; together with $1-R_S\le1$ this proves the second bound.

For the first bound use centered coefficients $v_i=w_i$ if $d=0$ and $v_i=w_i/(1+r w_i)$ otherwise. Then $\sum v_i^2\asymp\sigma^2$; in the latter case $v_i=w_i(1-u_i)$. For these centered coefficients a positive proportion of partitions have positive subset mean $m_S=\sum_{i\in S} v_i\asymp\sigma$ and opposite complement mean $-m_S$. Given such a partition, with probability bounded below the two corresponding exponential sums lie respectively in
$$
 [m_S,m_S+m_S/2],\qquad [-m_S,-m_S+m_S/2].
$$
This follows by independence and the density lower bound at their means, since both standard deviations are $O(\sigma)$. Thus their sum is nonnegative and $O(\sigma)$ and both moduli are $\gtrsim\sigma$. When tilting was needed this event for the original sums has probability at least $e^{-I}$ times its tilted probability, by (7) applied jointly: the exponent $W_{[n]}$ is nonnegative there. Therefore (5) gives the first bound in (8).

Finally the full binomial $s+J$ has maximum atom $O_\eta(n^{-1/2})$, by Stirling. By Cauchy–Schwarz and (8), for small fixed $c_0>0$ at least a constant times $m_0$ of the expected deficit $1-R_S$ occurs on $|s+J-k|\ge c_0\sqrt n$. Hence
$$
 \mathbb E[(1-R_S)|s+J-k|]\gtrsim m_0\sqrt n .
$$
This exceeds the possible gain $O(m_0)$ from the last two terms of (4), however small $m_0$ is. This proves strictness in this regime.

## 6. Very rare cuts: the projected loss

It remains to handle $d>0$, $\tau=0$, $I\to\infty$. Forget the coordinate $y$ in (2). In the remaining coordinates indexed by $0,1,\ldots,n$ (root $x$ at 0), $K$ is precisely the standard simplex $\Sigma$ cut by
$$
 L\cdot x\ge0,\qquad L=(1,w_1,\ldots,w_n),\quad L_i\le1.
$$
The center $p=\mathbf1/N$ is the centroid of $\Sigma$. The fraction lost in this cut is
$$
 \epsilon=1-Z
 =e^{-I}\mathbb E\left[e^{W_{[n]}}(1-e^{W_{[n]}/r})\mathbf1_{\{W_{[n]}<0\}}\right]
 \le e^{-I}\min(1,\rho/r).
 \tag{9}
$$
Here we used (7) and the centered second moment in (6).

Identify the projected hull with the image of $C$ in $\mathbb R^N/\mathbb R\mathbf1$. Denote its gauge by $g_K$, and similarly use $g_\Sigma$ for the uncut simplex. The fraction lost in projected volume is
$$
 \epsilon_H=\mathbb E(1-e^{-(g_K-g_\Sigma)})
$$
under the probability density proportional to $e^{-g_\Sigma}$ on the quotient. This follows by radial integration. We will prove $\epsilon_H>\epsilon$, enough since (1) is equality on $\Sigma$.

For a representative $v$ of a quotient point put
$$
 \psi(v)=\sum_i(v_i^+/a+v_i^-/b),\quad
 g_\Sigma(v)=\min_{t\in\mathbb R}\psi(v+t\mathbf1).
$$
At resonance $k=Na$, if $S$ consists of the $k$ largest coordinates then a minimizing representative has the entries on $S$ nonnegative and the others nonpositive: the slope between the two middle breakpoints is $k/a-(N-k)/b=0$. Either endpoint of this interval may be used. Under our quotient law $S$ is uniform among $k$-sets of the $N$ indices. Conditional on $S$, at the endpoint with one zero **outside** $S$, the zero index is uniform outside $S$ and all other coordinates are independent exponentials times $a$ on $S$, times $-b$ off $S$. At the opposite endpoint the same holds with one uniform zero **in** $S$. Indeed fixing the zero gives a linear chart with the other coordinates varying freely in the prescribed orthant, and all these charts induce the same constant Jacobian by permutation symmetry. There $g_\Sigma=\psi$. Ties are null. Either description thus gives the same quotient law separately for each $S$.

Restrict to $0\notin S$, an event of probability $b$; thereafter $S$ is a uniform $k$-subset of $[n]$. Use the outside zero when $d_S\ge0$, the inside zero when $d_S<0$. For this minimizing representative $v$, set
$$
 R_i(t)=(v_i+t)^+-v_i^+-t\mathbf1_{\{i\in S\}}\ge0,\qquad
 R(t)=\sum_i R_i(t)=ab(\psi(v+t\mathbf1)-g_\Sigma).
$$
Any feasible representation for the projected cut gauge has difference $v+t\mathbf1$ and positive and negative parts $(v+t\mathbf1)^\pm+l$ with some common $l\ge0$. Its excess cost times $ab$ is $B=R(t)+\sum_i l_i$. Feasibility on the positive side alone gives
$$
 0\le L\cdot((v+t\mathbf1)^++l)
 \le L\cdot v^+ +t d_S+B ,
$$
since every $L_i\le1$. When $t d_S>0$, the chosen zero coordinate contributes $|t|$ to $R(t)$, so $t d_S\le|d_S| B$ in all cases. Minimizing shows
$$
 ab(g_K-g_\Sigma)\ge\frac{(-L\cdot v^+)_+}{1+|d_S|}.
$$
Consequently, using $L\cdot v^+=a D_A$,
$$
 \epsilon_H\ \gtrsim_\eta\
 \mathbb E_{S,j}\mathbb E\min\left(1,\frac{(-D_A)_+}{1+|d_S|}\right),\qquad
 A=\begin{cases}S&d_S\ge0,\\ S\setminus\{j\}&d_S<0,\end{cases}
 \tag{10}
$$
where $j$ is uniform in $S$, independent of the exponentials given $S$. The outside zero was integrated out in the first case.

## 7. A tilted subset estimate

We prove, after a further subsequence, that for some constants $c,C>0$ the following event has probability bounded below for uniform $k$-subsets of $[n]$ and independent rate-one exponentials:
$$
 \left|\sum_{i\in S} u_i\right|\le C\rho,\qquad
 W_S\le-c\rho,\qquad I(S)-W_S\le (1-c)I .
 \tag{11}
$$
Constants may differ on the subsequences; this suffices to exclude any sequence of failures.

From $g(u)\gtrsim u^2/(1+u^-)$ for $u<1$ we have $\rho^2\lesssim I(1+\max_i u_i^-)$ and $\max_i u_i^-\lesssim1+I$, so $\rho=O(1+I)$. Also $\rho$ is bounded away from zero since $I\to\infty$. For the logarithms $h_i=-\log(1-u_i)$,
$$
 h_i^2\lesssim g(u_i)\quad(h_i\le1),\qquad
 h_i\lesssim g(u_i)\quad(h_i>1).
$$
These estimates follow directly from $g=h-1+e^{-h}$.

**Case 1: $\rho=o(I)$.** Write $J_S=\sum_{i\in S}g(u_i)$. We first obtain with probability bounded below
$$
 -C\rho\le m_S:=\sum_{i\in S}u_i\le-c\rho,\qquad
 J_S\le(1-c)I .
$$
If $\max g(u_i)=o(I)$, $J_S$ has mean $(k/n)I$ and variance at most $\sum g(u_i)^2=o(I^2)$, so the assertion follows by the subset fluctuation bound of §4. Otherwise along a subsequence some $g(u_j)\ge c I$. Necessarily $u_j>0$ since $g(u)\le|u|$ for $u\le0$. Exclude $j$, an event of fixed positive probability. This secures the second inequality. The remaining sample has mean $-k u_j/(n-1)$ for $m_S$ and variance comparable to $\rho^2-u_j^2-u_j^2/(n-1)$. If that variance is comparable to $\rho^2$, the centered negative fluctuation bound applies. If it is $o(\rho^2)$ then $u_j\sim\rho$ and Chebyshev suffices. Subsequences cover both alternatives. Finally, conditional on such $S$, $W_S$ has mean $m_S$ and standard deviation at most $\rho$, so with probability bounded below it is negative with modulus between $c'\rho$ and $C'\rho$ by §4. Since $I(S)=J_S+m_S$, this proves (11).

**Case 2: $\rho\gtrsim I$.** Some $u_i\le-c I$ by the bound on $\rho^2$. Require $i\in S$, and exclude **all** indices with $h_l>\delta I$ for a fixed sufficiently small $\delta>0$. There are $O(1/\delta)$ of these by the estimates on $h_l$ above, so the requirements have probability bounded below. Conditional on them, $I(S)$ has mean at most $(k/n)I+o(I)$ by uniform sampling of the remaining indices, since the exclusions are positive and $|h_i|=O(\log(2+I))$. Its variance is $O(I+\delta I^2)$, with constants independent of $\delta$ for large $n$: indeed the retained $h_l\le1$ have total squared sum $O(I)$ and the retained $h_l>1$ have total $O(I)$ and maximum $\delta I$.

Conditional on these same requirements, $m'_S=\sum_{l\in S\setminus\{i\}}u_l$ has mean
$$
 \frac{k-1}{n-1-\#\{\text{excluded}\}}
 \left(-u_i-\sum_{\text{excluded}}u_l\right)\gtrsim I
$$
because the finitely many excluded $u_l$ are positive and less than 1. Its second moment is $O(I^2)$ from the subset variance formula. Therefore $c_1 I\le m'_S\le C_1 I$ with conditional probability at least $c_2>0$ by Cauchy–Schwarz and truncation. The three constants here may be chosen independent of $\delta$ for large $n$ since $\rho=O(I)$ and $k/n$ stays in a compact subinterval of $(0,1)$. Choose $\delta$ small enough that the variance estimate for $I(S)$ gives simultaneously $I(S)\le(1-c_3)I$ with conditional probability at least $c_2/2$ for the intersection. Clearly $|m_S|=O(\rho)$ there.

Now $W_{S\setminus\{i\}}$ has mean in $[c_1 I,C_1 I]$ and standard deviation $O(I)$, hence lies in $[c_1 I/2,2C_1 I]$ with probability bounded below. Given that value, choose $E_i$ so $-c_3 I/2\le W_S\le-c_3 I/4$. This is an interval of length bounded below within a fixed bounded positive range because $|u_i|\asymp I$. Thus (11) follows.

### Applying the estimate

On (11), with probability still bounded below after sampling $j$, we have
$$
 W_A\le -c'\rho,\qquad I(A)-W_A\le(1-c')I .
 \tag{12}
$$
Indeed $\sum u_i^-=\sum u_i^+\le n$, so except with arbitrarily small probability $u_j^-$ is bounded by a fixed constant and $h_j$ is bounded below. Also $\mathbb E (u_j E_j)^2=2\rho^2/n$, hence $u_jE_j=o(\rho)$ in probability. Since $\rho=O(I)$ deletion is harmless for (12).

On (11) also
$$
 r|d_S|=\left|\sum_{i\in S}\frac{u_i}{1-u_i}\right|
 \le C\rho+(1+r)\rho^2 ,
$$
using $1/(1-u_i)=1+r w_i\le1+r$. Apply (7) on $A$ in (10) and lower bound the resulting expectation on the event (11)–(12); unused exponentials may be sampled independently. We obtain
$$
 \epsilon_H\gtrsim e^{-(1-c')I}
 \min\left(1,\frac{c'\rho}{r+C\rho+(1+r)\rho^2}\right)
 \ \gtrsim\ \frac{e^{-(1-c')I}}{(1+\rho)^2}\min(1,\rho/r).
$$
Since $I\to\infty$ and $\rho=O(I)$ this strictly exceeds (9) for large $n$. This rules out the last possible sequence of failures and proves (1).
