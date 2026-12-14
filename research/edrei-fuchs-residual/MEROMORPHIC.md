# No residual deficient values for meromorphic functions with sum close to two

Research draft, companion to [the near-∞ theorem](PROOF.md). We remove the hypothesis that a designated deficiency is near one. We keep the notations $\mu,\rho,T,\delta$ of that note; sums and numbers of deficient values here include $\infty$.

## 1. Result and scope

**Theorem.** Given $B<\infty$ and $\eta>0$, there exists $\varepsilon>0$ such that if $f$ is transcendental meromorphic in the plane,
$$
 \mu\le B,\qquad \sum_{a\in\widehat{\mathbb C}}\delta(a)>2-\varepsilon,
$$
then there are an integer $n\ge2$ and a cyclic list $a_1,\ldots,a_n$ in the sphere with unequal neighbors such that

1. $|2\mu-n|+|2\rho-n|<\eta$;
2. the set of deficient values is **exactly** the set of distinct entries of the list, and all are asymptotic;
3. with $k(a)$ the multiplicity in the list, $|\delta(a)-2k(a)/n|<\eta$ for every $a$.

Thus the count is at most $n$. In the near-∞ case the list must have even length with $\infty$ in every other slot if both errors are sufficiently small in terms of $B$. There is no threshold claimed uniform in unbounded orders.

The exact sum-two case is classical: see [Drasin](https://archive.ymsc.tsinghua.edu.cn/pacm_download/117/6395-11511_2006_Article_BF02392256.pdf), [Eremenko–Sodin](https://www.math.purdue.edu/~eremenko/Springer/maxdef.pdf) and [Eremenko's small ramification theorem](https://www.math.purdue.edu/~eremenko/dvi/smallram.pdf#page=4). We use their limit-function framework, specifically two potential-theoretic statements in Eremenko–Sodin below. Compare also [Eremenko–Zhang, arXiv:2609.38032](https://arxiv.org/abs/2609.38032), whose growth theorem assumes $N_1=o(T)$ for the inflection count, not a fixed positive shortfall in the defect relation. For the distinct problem of optimizing the deficiency sum as a function of order, see Drasin–Weitsman [1975](https://doi.org/10.1016/0001-8708(75)90126-7), [1989](https://doi.org/10.1080/17476938908814382) and [this survey, pp. 472–473](https://www.math.purdue.edu/~eremenko/dvi/GOmainfile.pdf#page=483). We do not determine that optimum. Conversely [Eremenko's inverse theorem](https://www.math.purdue.edu/~eremenko/Springer/inverse.pdf#page=2) constructs finite-order examples with prescribed strictly subunit deficiencies of sum less than two under a cube-root summability condition; it does not impose a fixed bound on the orders as the sum tends to two.

The point of the argument is the **exact exclusion of any extra labels**, not just a finite set accounting for almost all the mass. First we prevent loss of labels in a compactness limit by a connected grid; finally we rule out even deficiencies invisible in that limit by signed single crossings at the sector interfaces.

## 2. Spherical normalizations and compactness

Suppose there is a sequence $f_j$ of counterexamples with $\varepsilon_j\downarrow0$. Write $T_j=T(\cdot,f_j)$. Choose a finite list $E_j$ of distinct deficient values of total deficiency $>2-2\varepsilon_j$, in order of nonincreasing deficiency. Denote its entries by $a_{ji}$, and their deficiencies by $d_{ji}$. Pad the sequence of numbers with zeros. After subselection $d_{ji}\to d_i$ for each $i$, and $\mu_j\to\lambda\in[0,B]$.

Use chordal distance $[\, ,\,]$ of diameter one and spherical derivative $f^\#=|f'|/(1+|f|^2)$, taken in the reciprocal chart at a pole. Set
$$
 F=-\log f^\#,\qquad p_a=-\log[f,a],\qquad
 d\sigma=(f^\#)^2\,dA/\pi .
$$
With $\mathcal L=(2\pi)^{-1}\Delta$ we have
$$
 \mathcal L F=2\sigma-\nu_{\rm ram},\qquad \mathcal L p_a=\sigma-\nu_a ,
 \tag{1}
$$
where $\nu_{\rm ram}$ is the ramification divisor (local degree minus one), and $\nu_a$ in the second formula means the $a$-point divisor with multiplicities. Indeed $\tfrac12\log(1+|f|^2)$ has charge $\sigma-\nu_\infty$; use $F=\log(1+|f|^2)-\log|f'|$ and the chordal formula. These identities and Jensen's formula give, with brackets denoting angular mean and $r$ large,
$$
 \langle F\rangle_r=2T(r)-N_{\rm ram}(r)+O_f(1),\qquad
 \langle p_a\rangle_r=T(r)-N(r,a;f)+O_{f,a}(1).
 \tag{2}
$$
The integrated mass of $\sigma$ is $T(r)+O_f(1)$.

As in [§2 of the near-∞ proof](PROOF.md), take lower cutoffs $b_j\to\infty$ in log radius. We analyze any **regular** sequence of scales, meaning $\log R_j-b_j\to\infty$ and $T_j(sR_j)/T_j(R_j)$ bounded for each fixed $s>0$. All the statements apply along subsequences. Write $L_j=T_j(R_j)$ and
$$
 U_j(z)=F_j(R_jz)/L_j,\qquad
 u_{ji}(z)=p_{a_{ji}}(R_j z)/L_j,\qquad V_{ji}=U_j-2u_{ji},
$$
where $F_j,p_a$ refer to $f_j$ and the padded $u_{ji}$ are zero. We arrange $\log R_j=o(L_j)$, and all fixed-data errors divided by $L_j$ below to be negligible. This is possible since each $f_j$ is transcendental. More explicitly:

* For every $r\ge e^{b_j}$ we may take the sum of the negative parts of $\langle p_{a_{ji}}\rangle_r/T_j(r)-d_{ji}$ over $E_j$ to be $\le\varepsilon_j$, by (2) and the definition of deficiency.
* Let $\kappa_j$ be half the least chordal separation in $E_j$. We require $|E_j|\log(1/\kappa_j)=o(L_j)$, since all but one of the chordal proximities are bounded pointwise by $\log(1/\kappa_j)$. No separation independent of $j$ is needed.
* $\big(p_a-F_j\big)^+\le\log^+(f_j^\#/[f_j,a])$. For finite $a$ the quotient is at most $\sqrt{1+|a|^2}\,|f_j'/(f_j-a)|$, and for $\infty$ at most $|f_j'/f_j|$. By (3) of the near-∞ proof the sum of these positive-part means over $E_j$ is $o(L_j)$ uniformly for $r=sR_j$ with $s$ in compact subintervals of $(0,\infty)$. As there, include the intervals $[1/k,k]$, $k\le j$, in choosing $b_j$, requiring the error ratios $\le1/j$ when $T_j(4kR_j)\le jL_j$. Include also the additive constants in (2) and in the integrated area formula.

Thus $(\sum_i u_{ji}-U_j)^+$ has mean $o(1)$ on these circles. By (2), the sum of the $u_{ji}$ has mean at least $(2-o(1))T_j(sR_j)/L_j$ and the mean of $U_j$ is at most $2T_j(sR_j)/L_j+o(1)$. We obtain, uniformly on the same $s$ intervals,
$$
 \begin{aligned}
 N_{\rm ram}(sR_j)&=o(L_j),&
 \left\langle\left|U_j-\sum_i u_{ji}\right|\right\rangle_s&=o(1),\\
 \langle U_j\rangle_s&=2T_j(sR_j)/L_j+o(1),&
 \langle u_{ji}\rangle_s&=d_{ji} T_j(sR_j)/L_j+o(1).
 \end{aligned}
 \tag{3}
$$
The last error is uniform in the label by subtracting the lower estimates for all other labels.

By (1)–(3), on every fixed disk the scaled Laplacians of $U_j,u_{ji}$ have bounded total variation; the ramification term tends to zero there. Use the integrated counts at twice the radius, noting $N(r,a;f_j)\le T_j(r)+O_{f_j,a}(1)$. After diagonal extraction we have local $L^1$ limits $U,u_i$ for every fixed $i$, and $V_{ji}\to V_i=U-2u_i$. Both $U$ and every $V_i$ are subharmonic by (1), and
$$
 U\ge0,\qquad u_i\ge0,\qquad \sum_{i=1}^k u_i\le U \quad(k<\infty).
 \tag{4}
$$
The assertions first hold almost everywhere by (3), then everywhere by taking ball means: the subharmonic representatives of $U,V_i$ are locally bounded above and below since $|V_i|\le U$ almost everywhere. Define $u_i=(U-V_i)/2$ pointwise.

Here and below compactness includes the following forms of convergence, with $g_j\to g$ any of these limits:
$$
 \sup_{s\in I}\langle |g_j-g|\rangle_s\to0,\qquad
 \int_I\sup_\theta|g_j(se^{i\theta})-g(se^{i\theta})|\,ds\to0,\qquad
 \int_0^{2\pi}\sup_{s\in I}|g_j(se^{i\theta})-g(se^{i\theta})|\,d\theta\to0
 \tag{5}
$$
for compact intervals $I\subset(0,\infty)$. To check this, on a larger fixed disk subtract the log potential of the signed charges there. The charges have bounded mass in variation and we can take weak limits on its closure. The harmonic remainders are compact on smaller disks by the absolute circular mean bounds from (3) and uniform angular integrability of the log kernels on a surrounding circle. For potentials truncated below at $\log d$, $0<d<1$, weak convergence gives uniform convergence on compacta. The omitted kernels $\log^+(d/|z-a|)$ cost $O_I(d)$ in each of (5) uniformly in $a$: use $|s-|a||$ on circles for the second integral, and $s|\sin(\theta-\arg a)|$ for the angular integrals, treating $a=0$ directly. They cost $O(d^2)$ in area. Multiplying by the variation bounds and letting $d$ decrease proves the claims. The potential formulas agree with the indicated representatives by shrinking means (or outside their singularities for the finite-scale logs). In particular for $s>0$
$$
 \langle U\rangle_1=2,\qquad
 \langle U\rangle_s=2\lim_j T_j(sR_j)/L_j,\qquad
 \langle u_i\rangle_s=d_i\langle U\rangle_s/2 .
 \tag{6}
$$

## 3. The connected grid: no mass escapes into small labels

We prove that **at each $z_0$ with $U(z_0)=c>0$, one $u_i(z_0)$ equals $c$**. Uniform integrability of each individual label alone would not justify this.

Fix $0<\gamma<1/100$. On all sufficiently small squares $Q$ centered at $z_0$ with sides parallel to the axes, $U\le(1+\gamma)c$ and the mean of $|U-c|$ tends to zero as the size goes to zero. This follows from upper semicontinuity and the submean inequality on circumscribed disks. The Riesz measure of $U$ has no atom at $z_0$ since $U$ is finite there. Thus we can also make the total variation of $\mathcal L U_j$ on $2Q$ arbitrarily small for all sufficiently large $j$ (depending on $Q$), by (1), weak convergence and the vanishing ramification term.

For each such fixed small $Q$ and sufficiently large $j$, on a connected grid $G_j\subset Q$ occupying at least $1-\gamma$ of its area we have $U_j\ge(1-\gamma)c$ everywhere. Indeed scale $Q$ to the unit square, so the charge mass on twice that square is unchanged. Subtract the log potential of that charge in scaled coordinates. Its integral in one coordinate of the supremum of its absolute value in the other is bounded by a constant times the charge variation, in either order, by integrability of $|\log|x||$ near zero. The harmonic remainder is uniformly close to $c$ on the inner square by the small mean deviation on the larger one and local $L^1$ convergence. Consequently the desired lower bound holds on every segment of most horizontal rows and most vertical columns by Markov's inequality. Take their union; any two points on it can be joined inside it by at most three axis-parallel segments of total length $O(\operatorname{diam}Q)$.

By (3), on some point of $G_j$ we have $\sum_i u_{ji}\ge(1-2\gamma)c$. Here one may restrict to a fixed annulus excluding an arbitrarily small disk about zero, so the circular mean error indeed gives a small area error. The separation choice then gives a label $i_j$ with $u_{j i_j}\ge(1-3\gamma)c$ there. Since the spherical speed of $f_j(R_j z)$ on the grid is at most $R_j e^{-(1-\gamma)cL_j}$, the chordal triangle inequality and $\log R_j=o(L_j)$ give
$$
 u_{j i_j}\ge (1-4\gamma)c\qquad\text{everywhere on }G_j.
$$
The indices $i_j$ are bounded for this fixed square: otherwise $d_{j i_j}\le2/i_j$ tends to zero along a subsequence, and (3) gives vanishing area integral on a fixed annulus covering all but a small fraction of $Q$, a contradiction. Passing to an index occurring infinitely often and using local $L^1$ convergence, we obtain
$$
 \frac1{|Q|}\int_Q u_i\ge(1-5\gamma)c .
$$
On a nested sequence of squares with sides successively halved the same index must serve throughout, since two different consecutive indices would contribute at least $(1+1/4)(1-5\gamma)c$ to the mean on the larger square, contrary to (4) and $U\le(1+\gamma)c$. Shrinking to $z_0$ gives $u_i(z_0)\ge(1-5\gamma)c$, as the bounded subharmonic functions $U,V_i$ converge in square mean absolute deviation to their values. By (4) the index cannot change when $\gamma$ decreases. This proves the assertion.

In particular $U=\sum_i u_i=\max_i u_i$ pointwise. The sets $D_i=\{u_i>0\}=\{V_i<0\}$ are open and disjoint. On $D_i$, $V_i=-U$, so $U$ is harmonic there. At its zeros $U$ is continuous by nonnegativity and upper semicontinuity. Thus $U$ and all $u_i$ are continuous; $u_i$ is subharmonic by harmonicity on $D_i$ and nonnegativity at the remaining points. Every component of $D_i$ is simply connected by the maximum principle applied to $V_i$ inside Jordan curves. Nonzero $u_i$ have $d_i>0$ by (6).

## 4. Classification of the limit, and exponents

We use the following classical potential-theoretic inputs, matching the hypotheses explicitly. Suppose
$$
 \langle U\rangle_s =
 \begin{cases}
 O(s^{p_+}) & (s\to\infty),\\
 O(s^{p_-}) & (s\to0)
 \end{cases}
 \tag{7}
$$
with $0<p_-\le p_+$ and $p_+-p_-<1/4$. First, the subharmonic Denjoy–Carleman–Ahlfors theorem gives finiteness of the total number of components of the $D_i$, also using just the bound at infinity. Here each component carries a nonzero nonnegative subharmonic function equal to $U$ there and zero elsewhere, by continuity and the mean inequality at zero; components are unbounded by the maximum principle. Their common growth bound $O(|z|^{p_+})$ at infinity follows by submean on disks using (7). For clarity, the usual bound of $2p_+$ on any finite collection of at least two such components follows from the energy argument below. There are at least two by (6), since one label alone would have $d_i=2$.

Write $\mu_i=\mathcal L u_i$, $\nu=\mathcal L U/2$. Then $\mu_i\le\nu$ by subharmonicity of $V_i$, and $\sum\mu_i=2\nu$. [Eremenko–Sodin, Theorem 2, p. 644](https://www.math.purdue.edu/~eremenko/Springer/maxdef.pdf#page=2) gives $\sum\mu_i\le2\bigvee\mu_i$ since the functions are nonnegative with disjoint positivity sets, and their Riesz charges have a common upper bound. Thus
$$
 \sum_i\mu_i=2\bigvee_i\mu_i=2\nu,
$$
where $\vee$ is the lattice supremum of measures. We can now apply the [Fundamental Lemma, ibid., Lemma 1, p. 647, (2.21)–(2.23)](https://www.math.purdue.edu/~eremenko/Springer/maxdef.pdf#page=5), originally proved by [Eremenko](https://www.math.purdue.edu/~eremenko/Springer/newdrasin2.pdf). Discard zero functions. There are finitely many simply connected regions in the disjoint open sets $D_i$, the carriers in the sense of nonzero sets; the measure identity holds, and (7) gives (2.22) with central exponent $(p_-+p_+)/2$ and an error strictly between $(p_+-p_-)/2$ and $1/4$. We obtain
$$
 U(se^{i\theta})=\pi s^{n/2}\left|\cos\left(\tfrac n2(\theta-\theta_0)\right)\right|,
 \qquad n\ge2\text{ an integer},\qquad p_-\le n/2\le p_+ .
 \tag{8}
$$
The multiplier is fixed by (6), and the exponent range follows by substitution into (7). Each of the $n$ sectors has a single label $i$, since its positivity region is connected. Neighbors have distinct labels: otherwise $V_i=-U$ would be subharmonic across an interface with a strict transverse maximum, contrary to the maximum principle. By (6), if $i$ occurs $k_i$ times then $d_i=2k_i/n$.

Here are details of the component bound used above. For a finite selection of $q\ge2$ components write $v$ for one of their zero-extended functions and $I(r)=\int_{|z|<r}|\nabla v|^2$. Testing harmonicity on the component with a cutoff times $(v-b)^+$, $b>0$, and then taking $b\downarrow0$ gives the usual energy bound $I(r)\le C r^{-2}\int_{|z|<2r} v^2=O(r^{2p_+})$: use the square of a cutoff equal to one on the smaller disk, and absorb the mixed term by Cauchy–Schwarz. The truncations lie in local $W^{1,2}$ since $v$ is continuous and harmonic wherever positive, hence the bound also puts $v$ in local $W^{1,2}$ by weak compactness. The same test with a general smooth cutoff gives $\int\phi|\nabla v|^2=-\int v\nabla v\cdot\nabla\phi$ (the gradient vanishes almost everywhere on the zero set). Approximating the disk indicator radially gives $I(r)=\int_{\partial B_r}v\,\partial_r v$ for almost every $r$. If the angular length occupied is $\ell(r)$, the interval Dirichlet inequality on each positive arc and Cauchy–Schwarz give $I(r)\le r\ell(r) I'(r)/(2\pi)$. These arcs are proper and nonempty for all large radii by unboundedness and connectedness of each component. Summing logarithmic derivatives, $\sum_i I_i'/I_i\ge q^2/r$ since $\sum_i\ell_i\le2\pi$; integration and the energy upper bounds give $q\le2p_+$.

We apply [the elementary peak selection in §3 of the near-∞ proof](PROOF.md), with **non-half-integral** exponents, meaning $2p\notin\mathbb Z$. In detail, write $D_j(x)=\log T_j(e^x)$. For each fixed such $p>\lambda$ we must have
$$
 D_j(y)-D_j(x)\le p(y-x)+C\qquad(y\ge x\ge b_j+j)
 \tag{9}
$$
for large $j$. Otherwise take excess tending to infinity at $x_j<y_j$ and maximize $G_j(t)=D_j(t)-pt$ over $[x_j,z_j]$, where $z_j>y_j$ and $G_j(z_j)<G_j(x_j)-j$ by the lower order. At a maximizer $w_j$, $z_j-w_j\ge j/p$ by monotonicity of $D_j$. Thus $R_j=e^{w_j}$ is a regular sequence with limiting ratios at most $s^p$ for every fixed $s>0$, since to the left of $x_j$ they are bounded by $e^{G_j(x_j)-G_j(w_j)}\to0$. By (6) this gives (7) with $p_-=p_+=p$, impossible by (8). Likewise for fixed $0<p<\lambda$ with $2p\notin\mathbb Z$,
$$
 D_j(y)-D_j(x)\ge p(y-x)-C\qquad(y\ge x\ge b'_j)
 \tag{10}
$$
after increasing the cutoffs. Choose $b'_j>b_j+j$ so $G_j(x)>\max_{[b_j,b_j+j]}G_j$ thereafter, using $\mu_j>p$. At violations with unbounded deficit maximize $G_j$ on $[b_j,y_j]$; now $w_j-b_j\ge j$ and $y_j-w_j\to\infty$ by the deficit and monotonicity. This gives the same impossible limit.

Take $p_+>\lambda$ close, and if $\lambda>0$ take $0<p_-<\lambda$ close, both non-half-integral. Every sequence of log radii beyond the last cutoffs by at least $j$ is regular by (9). Its limits satisfy the bound at infinity in (7) by (6) and (9), and for $\lambda>0$ also the bound at zero by (10). If $\lambda=0$ take $p_+<1$ and use the component bound for a contradiction. Otherwise take the exponents close enough that the only possible half-integer between them is $\lambda$ itself. We obtain $\lambda=n/2$ and (8) for every such limit. Also $\rho_j\to\lambda$ by (9) for arbitrarily close $p>\lambda$. In particular the indices with $d_i>0$ form a fixed finite set $I$ and every one occurs in every such limit, with fixed multiplicity $nd_i/2$.

## 5. Uniform sector models, including interfaces

We now work on all radii $R$ beyond the cutoffs just described, writing $L=T_j(R)$, $f=f_j$. Use $z=e^{t+i\theta}$, $|t|\le1/2$, and denote the normalized functions at scale $R$ by $U_R,u_{R,i},V_{R,i}$. For all sufficiently large $j$ the labels of $I$ are present. Put
$$
 P_R(t,\theta)=\pi e^{\lambda t}|\cos(\lambda(\theta-\theta_R))|.
$$
There is a choice of phase and sector labels (from $I$, with the multiplicities of §4) such that, with $P_{R,i}$ equal to $P_R$ on sectors labeled $i$ and zero elsewhere, the following errors are $o_j(1)$ uniformly in $R$:

* $T_j(sR)/L-s^\lambda$ uniformly for $1/4\le s\le 10$;
* $U_R-P_R$ and $u_{R,i}-P_{R,i}$ for $i\in I$ in each of the three norms in (5), using the equivalent log-radius coordinate $t$ on this cylinder.

Indeed a violating sequence would have a subsequence with (5), (6), (8), and this labeled limit. Neighboring profiles at $R$ and $sR$ for $1\le s\le e^{1/4}$ agree up to angular shifts $o_j(1)$ with exactly matching labels: compare on their common circle of radius $sR$, dividing out the scale factors by the first assertion. The angular $L^1$ errors go to zero, and the finitely many labelings modulo rotation are compact, with the centers and labels uniquely determined by the tuple of angular functions. This uses **label indices**, not a lower bound on spherical distances between target values.

For an interface take the label $i$ on the left in increasing angle, and the distinct label $k$ on the right. In a fixed small neighborhood of the interface angle $\theta_*$, the model for $V_{R,i}$ is
$$
 P_R-2P_{R,i}=\pi e^{\lambda t}\sin(\lambda(\theta-\theta_*)).
 \tag{11}
$$
This is harmonic. On $|t|\le 1/4$, $|\theta-\theta_*|\le \pi/(3n)$, the **total variation** of $\mathcal L V_{R,i}$ tends to zero uniformly. Indeed (1) makes the negative part at most the normalized ramification charge, which tends to zero by (3). Distributional convergence to (11) in a larger rectangle gives the assertion by testing against a smooth majorizing cutoff, translating to the interface angle first. Conformal coordinates preserve charge mass under pullback. For a spherical rotation $M_i$ taking $a_{ji}$ to $\infty$, write $g_i=M_i\circ f$. We have exactly
$$
 V_{R,i}(t,\theta)=-L^{-1}\log |g_i'(R e^{t+i\theta})| .
 \tag{12}
$$
In fact $p_{a_{ji}}=\tfrac12\log(1+|g_i|^2)$ and $g_i^\#=f^\#$. Interpret (12) by its own log singularities at divisor points. No derivative of the moving phase or non-isometric change of target is involved.

## 6. A single crossing on each interface suffices

Take $h>0$ sufficiently small in terms of $n$, then $j$ sufficiently large, and keep this $f=f_j$ fixed. Use $R_\ell=e^{\ell h}$ for all large integers $\ell$. At $R=R_\ell$ set $\tau=L^{-1/2}$. We can choose $0<t_\ell<h/4$ so that on the circle $r_\ell=Re^{t_\ell}$:

* all the errors of $U_R,u_{R,i}$, $i\in I$, against their models are uniformly $\le h^2$;
* on $|\theta-\theta_*|\le2h$ at **each** interface, with the left label $i$, $V_{R,i}-\tau$ has just one zero and changes from negative to positive.

For the first assertion use (5), losing $o_j(1)$ in $t$ for fixed $h$. For the second apply the [signed single-crossing estimate in §4 of the near-∞ proof](PROOF.md), based on [the local theorem](../eremenko-single-crossing/PROOF.md), to
$$
 w(x,y)=\frac{V_{R,i}(4hy,\theta_*+4hx)-\tau}{4\pi\lambda h},\quad |x|,|y|<1 .
$$
It is harmonic plus finitely many signed log singularities by (12). The normalized model (11) is $x+O_n(h)$; for fixed $h$ the other errors in the $L^1$ distance and the total Laplacian variation go to zero by §5 and $\tau\to0$. Thus the exceptional $t$-length per interface is $O_n(h^2)$ for sufficiently large $j,\ell$, less in total than $h/8$ by choice of $h$. This proves the two assertions simultaneously. No conditions involving any putative residual value enter the choice of circles.

Follow each sector center to the matching center at the next scale. They have the same label $i$ and differ by less than $h$ in angle. Join the points on consecutive chosen circles via a short arc, a ray, and a short arc, using a ray within $h$ of the first center with $|u_{R,i}-P_{R,i}|\le h^2$ for $0\le t\le2h$. This is possible by (5) and §5. On both arcs and the segment the normalized proximity to $a_{ji}$ at the relevant scale is at least one, by the models and the angular bounds. Hence $[f,a_{ji}]\to0$ along the resulting path to infinity. Every listed value is asymptotic, and deficient since its $d_{ji}$ is close to $d_i>0$.

Suppose now that $b$ is a deficient value distinct from all these labels, with $j$ still fixed. On every sufficiently late chosen circle $\langle p_b\rangle_{r_\ell}\ge c_b L$ for some fixed $c_b>0$ by (2), whereas the mean of $(p_b-F)^+$ is $o(L)$ by the logarithmic derivative bound in §2 applied to this fixed value. Thus there exists a point of the circle with both $p_b/L$ and $F/L$ at least $c_b/3$; otherwise the mean of $p_b$ would be at most $c_bL/3+o(L)$. At such a point, every $u_{R,i}$, $i\in I$, is $o(1)$ as $\ell\to\infty$ since $[b,a_{ji}]>0$ for this fixed function. Away from all the interface intervals the sector label has modeled proximity at least $c_n h$, impossible by the first circle property.

Thus our point lies on an interface interval. With the notation of (11), $V_{R,i}=U_R-2u_{R,i}>\tau$ there for all large $\ell$. By the second circle property this inequality persists along the circle to the right endpoint of that interval. It continues all the way to the right-hand sector center by the first property, since the signed model on that stretch is at least $c_n h$. By (12), on that whole connecting arc
$$
 f^\#=g_i^\#\le |g_i'|\le e^{-\sqrt L}.
$$
The chordal distance between the images of its endpoints is at most $2\pi r_\ell e^{-\sqrt L}=o(1)$ since $\mu_j>1/2$. But the first endpoint tends in image to $b$, the other to the finite set $\{a_{ji}:i\in I\}$, a contradiction.

This proves exact exclusion of residual deficiencies. For large $j$ the cyclic list of the labeled sectors now has every property in §1 by the convergence of the orders and deficiencies in §4, contradicting the counterexamples.
