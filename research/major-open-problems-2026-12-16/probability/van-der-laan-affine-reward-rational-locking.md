# Two-state open-loop control with affine rewards: exact optimum and rational locking

Proposed proof, not externally refereed. This is a structural companion to [the periodic-optimality proof](van-der-laan-work-repair-periodic-optimality.md), which proves the [2011 van der Laan nine-period conjecture](https://doi.org/10.1017/S0269964811000039) by optimizing at each work frequency. Here the action rewards may be arbitrary affine functions, and both extremal frequency-constrained averages and the full response to a linear work bonus are explicit. In the regime favoring regular schedules, every positive rational work-to-repair ratio is optimal on a nondegenerate bonus interval. These plateaus fill full Lebesgue measure in the interior bonus range; the complementary set has upper box dimension zero. The equal-contraction-slope special case reduces to the classical strictly convex lattice gas of [Hubbard (1978)](https://doi.org/10.1103/PhysRevB.17.494) and the complete staircase of [Bak–Bruinsma (1982)](https://doi.org/10.1103/PhysRevLett.49.249); it is not a fresh staircase mechanism. [Gaujal–Hordijk–van der Laan (2007)](https://doi.org/10.1017/S0269964807070118) obtain fractal parameter dependence in a different open-loop polling model. The present assertions concern arbitrary positive, not necessarily equal, contraction slopes, and explicit affine reward dependence and interval lengths in the finite-state work/repair model.

## 1. Exact affine-reward classification

Consider a two-state model with two actions whose probability-state maps are increasing affine strict contractions, with slopes in \((0,1)\). If the fixed points differ, name the lower-fixed-point action \(W\) and the higher-fixed-point action \(R\). Their fixed-point interval is invariant. By affine conjugacy from that interval to \([0,1]\) the maps become \(x\mapsto a x\) and \(x\mapsto b x+1-b\), with \(a,b\in(0,1)\). The long-run averages for any action word are unchanged by taking the initial probability in the fixed-point interval: the initial perturbation contributes only a uniformly bounded accumulated error by contraction. Let the conjugated expected rewards be \(W:A_W x+B_W\) and \(R:A_R x+B_R\), with arbitrary real coefficients. Set
\[
C=\frac{1-b}{1-a},\qquad D=C A_W-A_R,\qquad
N(m)=1-(1-b)\sum_{j\ge1}b^{j-1}\ell_a(jm),
\]
where \(\ell_a\) linearly interpolates \(a^k\) at the nonnegative integers, and \(m\) is the limiting work-to-repair ratio. For \(m\in[0,\infty)\) put
\[
V_{\rm block}(m)=\frac{B_R+A_R+B_W m}{1+m},
\qquad
V_{\rm reg}(m)=V_{\rm block}(m)+\frac{D\,N(m)}{1+m}.
\tag{1}
\]
Then every limiting-frequency word satisfies the lower and upper bounds \(\min(V_{\rm block},V_{\rm reg})\) on its liminf and \(\max(V_{\rm block},V_{\rm reg})\) on its limsup. Both bounds are attained as actual limits. At \(m=\infty\) both values are \(B_W\). At a common fixed point, instead, every limiting frequency gives the affine interpolation of the two action rewards at that point. No result for negative slopes is claimed.

To prove (1), let \(W_n,R_n\) count work and repair in a prefix, and denote its pre-repair probability mean by \(\bar y_n\) when \(R_n>0\). The exact telescoping identity
\[
(1-a)\sum_{t:\,W}x_t=(1-b)\sum_{t:\,R}(1-x_t)+x_0-x_n
\]
rewrites the average reward as
\[
\frac{R_n(B_R+A_R)+W_n B_W+R_n D(1-\bar y_n)}n+O(n^{-1}).
\tag{2}
\]
Clearly \(1-\bar y_n\ge0\). From the main note, periodic-prefix comparison and the repair-gap Jensen bound give \(\limsup(1-\bar y_n)\le N(m)\) if \(m<\infty\): periodic comparison changes the total pre-repair probability by at most \(1/(1-\max(a,b))\), and \(R_n\to\infty\) for finite ratio. The mechanical schedule attains \(1-\bar y_n\to N(m)\), as in the main note. To attain zero at any finite \(m\), take consecutive blocks \(R^k W^{\lfloor mk\rfloor}\), for \(k=1,2,\ldots\). Their full-prefix limiting ratio is \(m\): counts are of order \(k^2\) at block endpoints and one intervening block has length \(O(k)\). The sum of pre-repair deficiencies \(1-x_t\) in each repair run is at most \(1/(1-b)\). Hence the pre-repair mean deficiency tends to zero. At infinite ratio (2) gives \(B_W\) since \(R_n/n\to0\). When the action maps have a common fixed point, probabilities converge uniformly geometrically over all words, so the average reward difference from simply inserting the fixed point at every step tends to zero. This proves all cases of (1).

The same finite-prefix argument gives the no-frequency optimum by maximizing the larger value in (1), with \(m=\infty\) included, and similarly for the unrestricted minimum. If \(D\le0\) the block value is the larger one and the optimal unrestricted gain is the larger of the two endpoint gains. If \(D=0\), no arrangement has a gain advantage over another at the same frequency. If \(D>0\), the regular value is the upper one and its arrangement advantage is strict at every interior frequency. The threshold question about the maximizing frequency is then exactly the bonus problem below.

## 2. Full bonus staircase, exact intervals and exceptional set

Assume \(D>0\). After subtracting the constant \(B_R+A_R\) in (1), put \(s=B_W-(B_R+A_R)\). Then the global maximizing ratio maximizes
\[
J_s(m)=\frac{D N(m)+s m}{1+m},\qquad m\in[0,\infty].
\tag{3}
\]
Adding a work bonus means varying \(s\) only. In the original reward model \(D=C\), so \(s\) is exactly the work bonus. The maximizing work fraction \(\vartheta(s)=m(s)/(1+m(s))\) is well defined, continuous and nondecreasing. One has \(m(s)=0\) for \(s\le-D/C\), \(m(s)=\infty\) for \(s\ge D\), and a unique interior optimizer for the remaining \(s\). For any finite \(m>0\), the optimizer is \(m\) exactly for bonuses in
\[
I_m=\big[D\{N(m)-(1+m)N'_-(m)\},
          D\{N(m)-(1+m)N'_+(m)\}\big].
\tag{4}
\]
For \(m=p/q>0\) reduced, put \(\eta=a^p b^q\). Its interval has length
\[
\boxed{\displaystyle
|I_{p/q}|=
\frac{D(1-b)(1-a)^2}{ab}\,\frac{(p+q)\eta}{(1-\eta)^2}.}
\tag{5}
\]
For irrational \(m\), the interval is a singleton. The interior bonus parameters not in the interiors of rational intervals form a set of upper box dimension zero; in particular, almost every interior bonus selects a periodic mechanical word.

For details, \(N(0)=0\), \(N'_+(0)=(1-a)/(1-b)=1/C\) by termwise differentiation, \(N\) is strictly concave, \(N(m)<1\) for finite \(m\), and \(N(m)\to1\). Formula (3) has limit \(s\) at infinity. If \(s\le-D/C\), the supporting tangent at zero gives strict inequality \(J_s(m)<J_s(0)=0\) for finite \(m>0\), and the value at infinity is also smaller. If \(s\ge D\), \(J_s(m)-s=(D N(m)-s)/(1+m)<0\) for finite \(m\). For strictly intermediate \(s\), the positive right derivative at zero rules out zero, and \(D N(m)>s\) eventually rules out infinity. On the compactified line a maximum exists. Concavity makes (4), the one-sided derivative condition, sufficient: the affine supporting line to \(D N(m)+s m\) has slope \(J_s(m)\), proving maximality and uniqueness by strict concavity. The optimizer is continuous in work-fraction coordinates by joint continuity of (3) on the compactified interval and uniqueness. It is nondecreasing in \(s\) by adding the two maximizing inequalities for two bonuses and using \(J_s(m)=J_0(m)+s\vartheta\).

The left and right derivatives of \(N\) are termwise, dominated by the summable coefficients \((1-b)(1-a)j b^{j-1}\). The only terms whose derivatives differ are those with \(jm\) a positive integer. At \(m=p/q\), (4) therefore gives
\[
|I_m|=D(1+m)(1-b)(1-a)^2\sum_{q\mid j}j b^{j-1}a^{jm-1},
\]
and summing the series gives (5). Different \(m\)'s have disjoint \(I_m\) by uniqueness. All positive rational intervals lie in \((-D/C,D)\); the endpoints optimize only pure actions. The sum of their lengths is \(D+D/C\), the length of that entire range: expand \(\eta/(1-\eta)^2=\sum_{\ell\ge1}\ell \eta^\ell\), and notice that \((\ell p,\ell q)\) runs uniquely through all positive integer pairs. Then the summed factor \((p+q)\sum_\ell \ell(a^p b^q)^\ell\) is
\[
\sum_{u,v\ge1}(u+v)a^u b^v
 =\frac{ab}{(1-a)^2(1-b)}+\frac{ab}{(1-a)(1-b)^2}.
\]
This proves the full-length assertion without requiring a differentiation theorem for singular monotone functions.

For the quantitative exceptional set, remove the interiors of intervals with \(p+q\le n\) from the closed bonus range. The remainder is a union of \(O(n^2)\) closed intervals, possibly including singleton components. Their total length is the sum of the other interval lengths. By (5) it is \(O(n^2 r^n)\) for \(r=\max(a,b)<1\): there are at most \(k\) pairs with \(p+q=k\) and each interval has length \(O(k r^k)\). Each component therefore has length \(O(n^2 r^n)\), yielding \(O(\log^2(1/\epsilon))\) covering intervals at scale \(\epsilon\) by taking \(n\) a sufficiently large constant times \(\log(1/\epsilon)\). This proves the claimed upper box dimension, hence Hausdorff dimension, zero. The countably many endpoints of rational plateaus are safely included in this estimate.

To see the exact relationship to the classical equal-slope prior, suppose \(a=b=\alpha\) and use repair indicators \(r_t\). On a periodic probability trajectory (or a stationary two-sided word) one has \(x_t=(1-\alpha)\sum_{h\ge1}\alpha^{h-1}r_{t-h}\). For work reward \(x_t\), repair reward zero and work bonus \(s\), the averaged reward is
\[
s+(1-s)\overline{r_t}-(1-\alpha)\sum_{h\ge1}\alpha^{h-1}\overline{r_t r_{t-h}}.
\]
This is a lattice gas with geometric convex repulsion and variable chemical potential, up to a sign and constant. With different slopes, the corresponding interaction of two repairs also depends on the number of intervening repair epochs, as in the main note's repair-gap expansion. The equal-slope lattice-gas result therefore does not by itself give the unequal-slope reward classification or formula (5) in that model.
