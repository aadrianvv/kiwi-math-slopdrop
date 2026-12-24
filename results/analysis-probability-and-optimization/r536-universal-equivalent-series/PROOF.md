# One uniformly convergent Taylor series, simultaneous divergence under all nonrotational automorphisms

> **Verification campaign (2026-12):** VERIFIED (internal review) — [report](../../../review/reports/r536.md). This is not peer review or formal verification.

Proposed proof, not externally reviewed.

Identify the circle with $\mathbb T=\mathbb R/(2\pi\mathbb Z)$, equipped with its angular distance for Hausdorff measure. For a boundary function $G$, let $S_nG$ be its **symmetric** Fourier partial sum through $n$. For a disk-algebra function this is its Taylor partial sum on the circle.

**Theorem.** Let $g$ be a Hausdorff gauge (positive and nondecreasing for small positive $r$, tending to zero at zero), with $g(r)/r\to\infty$. Let $B$ be any countable subset of the circle. There are a function $f$ in the disk algebra with $f(0)=0$, and a dense $G_\delta$ set $E\supset B$, such that:

1. The Taylor series of $f$ converges uniformly on the closed disk.
2. $\mathcal H^g(E\cap I)=\infty$ and $\dim_H(E\cap I)=1$ for every nonempty open arc $I$.
3. For **every** disk automorphism $\Phi$ other than a rotation, and **every** $\xi\in E$,
$$
\sup_n\big|S_n(f\circ\Phi)(\Phi^{-1}(\xi))\big|=\infty.
$$

Both $f$ and $E$ are common to the entire family. Rotations preserve uniform convergence, and positive length is impossible even for one fixed automorphism by [Carleson's theorem](https://www.mathnet.ru/eng/mat441) and smooth change of variables. The gauge is prescribed **before** constructing $f,E$.

In fact write $F(t)=f(e^{it})$. For the same $F,E$, take **any** smooth circle map $\phi$ and $y$ with $x=\phi(y)\in E$. Suppose $\phi'(y)\ne0$ and a local inverse at $x$ has a nonzero derivative of some order $\ge2$. Then
$$
\sup_n|S_n(F\circ\phi)(y)|=\infty. \tag{1}
$$
No analyticity of $F\circ\phi$ is asserted here. For a nonaffine real-analytic circle map the jet condition is automatic at each regular point by analytic continuation. In particular (1) gives part 3, and the same assertion at every preimage for a nonconstant finite Blaschke product other than a unimodular multiple of a monomial: its angular derivative is a sum of positive Poisson kernels, one per zero with multiplicity. In these analytic disk cases the sums are again Taylor sums.

**Historical scope.** [Turán's 1961 Problem 20, p. 422](https://real.mtak.hu/201201/1/cut_MATKUTINT_6_3_1961_pp417_-_423.pdf#page=6) asks for a continuous disk-algebra example with convergence at $1$ lost at $1$ under one fixed Möbius change. [J. Clunie (1967)](https://doi.org/10.1007/BF02020969) answered it. [Turán's 1967 follow-up, §§1–2](https://real-j.mtak.hu/7414/1/MTA_ActaMathHung_18.pdf#page=177) describes a countable divergence set for each fixed conformal change and a one-point Fourier example with an analytic change near the point. For a chosen conformal change, Alpár's 1971 results already provide uniform convergence of the source Taylor series and divergence on a dense countable set after composition, also with logarithmic modulus control, as recorded in [L. Alpár, *Convergence uniforme et changement de variable* (1974), pp. 267–268](https://real-j.mtak.hu/5460/1/StudScientMath_09.pdf#page=273). The theorem on p. 268 likewise fixes an analytic reparametrization before choosing its two-sided Fourier series. For the logarithmic modulus in the fixed conformal case see [Indlekofer (1972)](https://doi.org/10.1007/BF01298278) and [Schwarz (1971), §1](https://publi.math.unideb.hu/paper/3192). The 2026 paper [*Remarks on a result of Hardy*, §2](https://ac.inf.elte.hu/Vol_059_2026/141_59.pdf#page=4) concerns loss of **absolute** convergence, with uniform convergence of the transformed Taylor series retained. The assertion here concerns one common source and one common large set for all of the stated transformations; it does not impose the earlier logarithmic modulus.

## 1. A periodic packet

Here and below all derivatives on the circle are in angular coordinates. At a single stage fix integers $m\ge d\ge2$. After reflecting the output parameter about $y$ if necessary (the symmetric kernel is even), write the inverse branch as $y+\psi(t)$ at target angle $t$, with $\psi(x)=0$ and
$$
\psi(x+w)=a(w+c w^d)+O_m(|w|^{d+1}).
\tag{2}
$$
We consider maps with $\|\phi'\|_\infty\le m$, $a,|c|\in[1/m,m]$, and the indicated branch on $|w|\le1/m$ taking values $|\psi|<\pi$, with derivatives of orders $1$ through $d+1$ bounded by $m$. The Taylor coefficients of orders $2,\ldots,d-1$ vanish. Taylor's theorem gives (2) with differentiated remainders through order two. Every map and point covered by (1) meet these conditions for all sufficiently large $m$, taking $d$ to be the first nonlinear order. Constants depending on $m$ can include a maximum over $2\le d\le m$.

Fix a large number $D=D_m\ge10$, chosen below independently of the desired amplification $\lambda\ge4$. Take a finite net $c_1,\ldots,c_J$ of the allowed signed $c$'s, consisting of allowed values, of mesh at most $10^{-2}e^{-d\lambda}$. Define
$$
b_j=\tfrac12(10 e^\lambda)^{1-j},\qquad A_j=e^{-\lambda} b_j,\qquad
H=\frac{2\pi}{LD},\qquad \alpha_j=(HA_j)^{-d}.
$$
Here $L$ is an integer that will be taken arbitrarily large **after** fixing $m,d,\lambda$ and the net. On a grid of $L$ centers $z$ of spacing $P=DH$ with arbitrary common shift, use $u=(t-z)/H$ in each cell, $-D/2\le u<D/2$. Write
$$
V_j(t)=\chi_j(u)\exp\!\left(i\alpha_j[Hu+c_j(Hu)^d]\right),\qquad V=\sum_{j=1}^J V_j .
\tag{3}
$$
The smooth cutoffs $0\le\chi_j\le1$ are supported on $[A_j,b_j]$, equal one on $[2A_j,b_j/2]$, with $|\chi_j'(u)|\le C/u$ for $u>0$ and total variation $\le C$ (use a fixed smooth monotone transition at each end). Supports are disjoint; $\|V\|_\infty\le1$.

Keep in $V_j$ just the frequencies in $[\alpha_j/2,2\alpha_j]$ and call the resulting analytic polynomial $Q_j$. These bands are disjoint and increasing. Put $Q=\sum Q_j$. Uniformly in the grid shift,
$$
\sum_j\sum_{k\notin[\alpha_j/2,2\alpha_j]}|\widehat V_j(k)|
=O_{m,\lambda}(H^{d-1}).
\tag{4}
$$
Indeed only $k\in L\mathbb Z$ occur. Up to a unit phase the coefficient is the normalized integral on a period of length $D$ of
$\chi_j(u)e^{ic_j(u/A_j)^d} e^{i(\alpha_j-k)Hu}$.
The first two factors are a fixed smooth compactly supported amplitude at this stage. Integrating twice gives a bound $C_{m,\lambda}(1+|(\alpha_j-k)H|)^{-2}$. The lattice of $kH$ has spacing $2\pi/D$, and the omitted terms have $|(\alpha_j-k)H|\ge\alpha_jH/2\gg H^{1-d}$. This proves (4) by summation.

We claim, for all sufficiently large $L$ (threshold may depend on $\lambda$),
$$
\sup_{n\ge0}\|S_nQ\|_\infty\le C_m,\qquad \|Q\|_\infty\le2 ,
\tag{5}
$$
**independently of $\lambda$**. Only one band can be cut by $n$; the completed ones together have norm at most $1+o(1)$ by disjoint supports and (4). For a cut band we give the uniform oscillatory bound next.

## 2. All cutoffs in one band

After rescaling to a period $D$, any interval sum of Fourier modes of $V_j$ has norm $O_m(1)$. By the finite geometric sum kernel it suffices to bound
$$
{\rm pv}\!\int_{-D/2}^{D/2}
\frac{\chi_j(u)e^{i\theta(u)}}{u-s}\,du,\qquad
\theta(u)=\tau u+c_j(u/A_j)^d ,
\tag{6}
$$
uniformly in real $\tau$ and $|s|\le D/2$. Indeed each endpoint of the interval gives a linear modulation, and the normalized periodic kernel differs from a fixed constant times $1/(u-s)$ by $O(1/D)$ on the support, where $|u-s|\le D/2+1/2$. Taking the interval to be the retained portion of a band proves the remaining assertion of (5).

On an interval where $|\theta''|\ge B_0>0$, an integral of $e^{i\theta}$ against an amplitude of supremum plus variation $M$ is $O(M B_0^{-1/2})$. To see this on every subinterval, the region $|\theta'|\le\sqrt{B_0}$ has length at most $2/\sqrt{B_0}$, and on either remaining piece integrate by parts using monotonicity of $1/\theta'$; then use partial summation.

Write $A=A_j$. On the portion outside $|u-s|<s/2$ for $s>0$, or the whole support for $s\le0$, one has $|u-s|\gg u$. On each dyadic interval $u\asymp h$ starting at $A$, the amplitude in (6) has supremum plus variation $O(1/h)$ and $|\theta''|\gg_m h^{d-2}/A^d$. The resulting bounds $O_m((A/h)^{d/2})$ sum uniformly.

For the remaining symmetric interval about $s>0$ it suffices to consider $s\asymp u$ somewhere on the support; in particular $s\le 2b_j$, and the symmetric interval lies inside the integration range. Set $\ell=(A^d/s^{d-2})^{1/2}$. In $|u-s|\le\min(\ell,s/2)$ replace $\chi_j(u)$ by $\chi_j(s)$ and $\theta$ by its linearization at $s$. The absolute integral of the error after division by $|u-s|$ is $O_m(1)$ from the bounds $C|u-s|/s$ and $C_m|u-s|^2/\ell^2$. The linearized principal value is uniformly bounded by the bounded sine integral, whatever the slope. In the remaining range, each dyadic piece $|u-s|\asymp h$ starting at $\ell$ gives $O_m(\ell/h)$ by the preceding second-derivative estimate, again summable. This proves (6).

## 3. Simultaneous output peaks

There is a constant $\rho=\rho(m,d,\lambda)>0$, **independent of $L$**, such that whenever $|x-z|\le\rho H$ at a grid center and (2) holds with the stage bounds, some integer
$$
\alpha_1/(2m)\le n\le 2m\alpha_J
$$
satisfies
$$
|S_n(Q\circ\phi)(y)|\ge c_*\lambda-C_m
\tag{7}
$$
with absolute $c_*>0$. Here $Q$ denotes the boundary polynomial in angular coordinates. As in (5) we require only that $L$ be sufficiently large after the other choices.

Select $j$ with $|c_j-c|\le 10^{-2}e^{-d\lambda}$, and choose $n$ with $N=n+1/2$ nearest to $\alpha_j/a$. By the $O(\log(n+2))$ normalized $L^1$ bound on the Dirichlet kernel (immediate by splitting at $1/(n+1)$), (4) permits replacing $Q$ by $V$ with error $o_{m,\lambda}(1)$ as $L\to\infty$. Take a sufficiently small $r_m>0$ in (2) so that $\psi'(x+w)/a$ is between $9/10$ and $11/10$ for $|w|\le r_m$. In the output integral restrict to the arc parametrized by $t\in[x-r_m,x+r_m]$ through the local inverse. The rest contributes $O_m(1)$ absolutely, since the omitted points are a fixed positive angular distance (depending on $m$) from $y$. This does not require global injectivity. On the retained arc
$$
\frac{\psi'(t)}{\sin(\psi(t)/2)}=\frac{2}{t-x}+O_m(1).
$$
Thus, up to $O_m(1)$, the symmetric sum equals
$$
\frac{1}{2\pi i}\int_{|t-x|\le r_m}
 V(t)\big(e^{iN\psi(t)}-e^{-iN\psi(t)}\big)\,\frac{dt}{t-x}.
\tag{8}
$$
We take $\rho<A_J/10$ so there is no singularity on the support in this formula.

In the cell at $z$ write $q=(x-z)/H$. The phase of the minus term for packet $j$ equals
$$
\alpha_j H q+
 A_j^{-d}\left[c_j u^d-c(u-q)^d\right]+o_{m,\lambda}(1).
\tag{9}
$$
The error is uniform: rounding costs $O_m(H)$ and the Taylor remainder costs $O_{m,\lambda}(H)$. The part $(c_j-c)u^d/A_j^d$ is at most $10^{-2}$ in absolute value. By taking $\rho$ smaller if necessary, uniformly in the finite net and $|c|\le m$, the remaining variation from the shift $q$ is also at most $10^{-2}$. For example it suffices that $m d\rho/A_J^d\le10^{-2}$, since $|u|,|u-q|\le1$. After removing a constant phase the real part of the exponential is at least $1/2$. Therefore this one integral has magnitude at least a fixed positive multiple of $\lambda-O(1)$, because
$$
\int \chi_j(u)\frac{du}{u-q}
\ \ge\ \tfrac12\int_{2A_j}^{b_j/2}\frac{du}{u}
=\tfrac12(\lambda-\log4).
$$

We bound all other contributions to (8). For an integral over one packet of $e^{i\Theta(t)}$ against $W(t)$ on an interval $I_0$, with $|\Theta'|\ge B_0$, we use
$$
\left|\int_{I_0} W e^{i\Theta}\right|
\le \frac{2\|W\|_\infty+\operatorname{Var}(W)}{B_0}
 +\frac{\|W\|_\infty |I_0|\sup|\Theta''|}{B_0^2}.
\tag{10}
$$
This follows by one integration by parts, also for clipped intervals.

* For every plus term, and for each minus term on index $k\ne j$, the derivative has absolute value $\gg_m\max(\alpha_j,\alpha_k)$ since the carriers are separated by a factor $(10e^\lambda)^d$, $\psi'/a$ is close to one, and the nonlinear derivative correction in (3) is $O_m(H^{d-1})$ relative to its carrier. The second derivative is $O_m(\max(\alpha_j,\alpha_k))$. In the central cell the supremum plus variation of $W=\chi_k(u)/(t-x)$ is $O_{m,\lambda}(1/H)$, while in the cell at $z+pDH$, $p\ne0$, it is $O_m(1/(|p|DH))$. Here and below use lifted centers in the local interval, allowing clipping. Hence (10), summed over all cells and the fixed finite dictionary, gives $O_{m,\lambda}(H^{d-1}\log(2/H))=o(1)$.
* For the minus term of the matched index $j$ in another cell let $R=|p|DH$, $p\ne0$, so $|t-x|\asymp R$. With $v=t-(z+pDH)$ its phase derivative, divided by $\alpha_j$, is
$$
d c_j v^{d-1}-dc(t-x)^{d-1}+O_m(|t-x|^d+\alpha_j^{-1}).
$$
First shrink $r_m$ so that the Taylor error is at most a quarter of the magnitude of the second displayed term, then choose $D_m$ sufficiently large that the first term is at most another quarter (use $|v|\le H/2$ and $|c|\ge1/m$). For large $L$ the rounding error is smaller still since $\alpha_j^{-1}\le H^d$ and $|t-x|\gg H$. The absolute derivative is consequently $\gg_m\alpha_j R^{d-1}$, the second derivative $O_m(\alpha_j R^{d-2})$ by (2), and the amplitude supremum plus variation is $O(1/R)$. With $|I_0|\le H$, (10) gives
$$
O_m\big((\alpha_j R^d)^{-1}\big)\ll_m |p|^{-d}.
$$
This sum is bounded **independently of $\lambda$**, even as the number of cells increases.

Together these estimates prove (7). It is the last summable bound that allows constant relative spacing of cells, essential for gauges arbitrarily close to length.

## 4. Assembly and the common set

Choose a sequence $d_m\in[2,m]\cap\mathbb Z$, $m=2,3,\ldots$, in which every order occurs infinitely often. At stages of each order, prescribe one grid center so that each point of $B$ is prescribed infinitely often (cycle through increasing finite lists; when $B$ is empty choose freely). For each stage fix a common upper constant $C_m\ge2$ for (5) and the loss in (7).

Construct $F=\sum_{m\ge2} w_m Q^{(m)}$ as follows. With all previous stages already fixed, take $w_m>0$ so small that $w_m C_m\le 2^{-m}$. Additionally, for each previous stage $i$ with maximal test cutoff $T_i=\lceil2i\alpha_{J_i}^{(i)}\rceil$, require
$$
2w_m C\log(T_i+2)\le 2^{-m}
$$
where $C$ bounds the normalized $L^1$ Dirichlet norms divided by $\log(n+2)$. The sum of all later errors at any test cutoff for stage $i$ is then at most one, for every map.

Let $U$ denote the sum of previous weighted polynomials. Uniformly for $\|\phi'\|_\infty\le m$ and all $n$,
$$
\|S_n(U\circ\phi)\|_\infty\le \|U\|_\infty+C' m\|U'\|_\infty=:M_m.
$$
Indeed subtract the value at the evaluation point in the convolution and use the Lipschitz bound against $O(1/|v|)$ for the kernel. Choose $\lambda$ so large that $w_m(c_*\lambda-C_m)\ge M_m+m+2$. Fix the dictionary, obtain $\rho$, and put $\eta_m=\rho/(2D_m)<1/10$. Only now take the grid size $L_m$ sufficiently large for (4)–(7). We may require all new band frequencies and test cutoffs larger than any previous ones, since the lower limits grow like $H^{-d_m}$. We can also meet all spacing requirements below by further increasing $L_m$. The resulting $Q^{(m)}$ has only positive frequencies. By (5) the full Taylor series converges uniformly: a finite initial collection is polynomial and the remaining partial sums have uniformly summable norm bounds. This gives $f$ as stated, using the maximum principle inside the disk.

Let $P_m=2\pi/L_m$ and $O_m$ be the union of open intervals of radius $2\eta_mP_m$ at the stage centers. Set
$$
E=\bigcap_{d\ge2}\ \bigcap_{M\ge2}\ \bigcup_{\substack{m\ge M\\d_m=d}} O_m .
$$
This is a dense $G_\delta$ since $P_m\to0$, and contains $B$. For fixed $\phi,y,x$ as in (1), take the first nonlinear inverse order $d$. At infinitely many stages of this order, $x\in O_m$, and eventually all stage regularity bounds hold. By (7) and the choice of weights, the modulus of the full sum at a corresponding cutoff is at least $m$. This proves (1).

For completeness we specify the remaining choices of $P_m$ and verify the size claim. In the following it costs nothing to make $P_m$ still smaller. Define
$$
K_1=1,\qquad K_m=\prod_{i=2}^m(4/\eta_i).
$$
Require $P_m\le 2^{-m}$, $P_m\le\eta_{m-1}P_{m-1}/10$ for $m>2$, and
$$
g(r)/r\ge 2^m K_m\qquad(0<r\le P_m).
\tag{11}
$$
To ensure full dimension for an arbitrary gauge, impose (11) also for each $g_j(r)=r^{1-1/j}$, $2\le j\le m$. This is possible since $\eta_m$ was fixed before $P_m$.

Inside any fixed open arc choose a closed interval of length $b>0$ and start at a stage $s$ with $P_s<b/10$. At every stage $m\ge s$ keep all closed intervals of radius $\eta_m P_m$ about grid centers contained in each preceding interval, beginning with the chosen interval. A parent of length $l$ has at least $l/(2P_m)$ children by spacing. The nested limit lies in $E$ because it belongs to every $O_m$ from $s$ onward. Distribute a probability measure equally among children of each parent. The mass divided by length on a child is at most $1/\eta_m$ times the corresponding parent ratio. Hence each level $m$ interval has mass at most $2 K_{m-1}P_m/b$, by the lower child count. If $P_m\le r<P_{m-1}$, an interval of length $r$ meets at most $4r/P_m$ level $m$ intervals, so its mass is at most $8K_{m-1}r/b$. By (11) at stage $m-1$ this is $o(g(r))$ as $r\downarrow0$, and similarly $o(g_j(r))$ for every fixed $j\ge2$. Summing over interval covers of arbitrarily small mesh proves infinite measure for all these gauges (small sets on a circle fit in arcs of their diameter). This proves part 2 and completes the proof.
