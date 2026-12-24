# All finite-energy isolated singularity profiles for the Frehse system

Research draft, 18 December 2026. Proposed proof, not externally refereed.

## 1. Scope and new conclusions

Consider the planar equation in complex notation
\[
 \Delta z=g_\kappa(z)|\nabla z|^2,\qquad
 g_\kappa(z)=-\frac{2(1+i\kappa)z}{1+|z|^2},\qquad \kappa>0.
 \tag{F}
\]
For \(\kappa=1\) this is the actual Frehse system up to complex conjugation, as identified by [Frehse (1973)](https://doi.org/10.1007/BF01214096) and spelled out in (1.2)–(1.3) of [Petraszczuk (2025)](https://doi.org/10.1007/s00209-025-03851-2). The [published text of Maz’ya’s Problem 53, PDF p. 28](https://link.springer.com/content/pdf/10.1007%2Fs00020-018-2460-8.pdf#page=28) omits the skew term and prints a different equation and profile; the literal system is discussed separately in §5. Here we treat the genuine Frehse equation that motivated the question. Petraszczuk prescribes arbitrary compact singular sets by constructing unit-circle-valued solutions; the issue here is the converse classification at an isolated point for arbitrary finite-energy solutions, including ones not known to be circle-valued.

**Theorem.** Suppose \(z\) is smooth on a punctured planar disk, solves (F) there, and has finite Dirichlet energy. It extends across zero as a \(W^{1,2}\) weak solution. Set \(t=\log(1/|x|)\). Every such solution is exponentially close, uniformly and in first derivatives in the cylindrical coordinates \((t,\theta)\), to one exact radial trajectory \(Y(t)\):
\[
 |z(e^{-t+i\theta})-Y(t)|+
 |\partial_t z(e^{-t+i\theta})-Y'(t)|+
 |\partial_\theta z(e^{-t+i\theta})|=O(e^{-t/4}).
 \tag{1}
\]
There are exactly the following types of \(Y\).

* Constant: the original singularity is smoothly removable.
* Bounded nonconstant: \(Y(t)=\exp(i\gamma+(i/\kappa)\log(t+b))\). Thus every bounded nonremovable isolated singularity has Frehse’s log–log profile, to the precision (1), without assuming it is circle-valued.
* Unbounded: set \(p=3+4\kappa^2\). For some \(A>0\) and \(\gamma\in\mathbb R/(2\pi\mathbb Z)\),
  \[
     Y(t)=A e^{i\gamma}t^{(1+2i\kappa)/p}
        \bigl(1+O(t^{-2/p})\bigr).
     \tag{2}
  \]
  Exact radial trajectories of this type exist and are finite-energy. For the Frehse equation \(\kappa=1\), the modulus grows like \((\log(1/|x|))^{1/7}\), and the argument grows like \((2/7)\log\log(1/|x|)\), not the bounded original oscillation.

Thus uniqueness of the original *type* holds for bounded isolated solutions, but fails in the unrestricted finite-energy weak class. Neither exact equality to a radial circle (rather than the asymptotic profile), nor smoothness outside an arbitrary singular set, is claimed. A targeted literature search and a check of the project index did not locate the classification for the genuine Frehse equation or the growing spiral.

## 2. Weak extension and exponential radial shadowing

The proof here applies to every smooth coefficient \(g:\mathbb R^2\to\mathbb R^2\) for which \(g,Dg\) are globally bounded, and any smooth solution of \(\Delta z=g(z)|\nabla z|^2\) off the origin with finite Dirichlet energy. All these hypotheses hold for \(g_\kappa\).

For any smooth punctured finite-energy map, its cylindrical mean grows at most \(O(1+\sqrt t)\) by Cauchy–Schwarz on its mean derivative, and its angular mean-zero part is square-integrable on the cylinder by the circle Poincaré inequality. Multiplication of the cylindrical volume by \(e^{-2t}\) therefore gives \(z\in L^2\) on a smaller disk. Use a logarithmic cutoff \(\chi_\epsilon\) equal to zero for \(r\le\epsilon^2\), one for \(r\ge\epsilon\), and linear in \(\log r\) between. Then \(\|\nabla\chi_\epsilon\|_2^2=2\pi/\log(1/\epsilon)\). Testing the punctured first-derivative identities with \(\chi_\epsilon\varphi\) proves the \(W^{1,2}\) extension, since the cutoff term pairs \(z\in L^2\) with \(\nabla\chi_\epsilon\to0\) in \(L^2\). The same test in the equation pairs the cutoff derivative with \(\nabla z\in L^2\), and the right side is in \(L^1\) because \(g\) is bounded. This proves the weak equation on the full disk. Cutoffs may be approximated smoothly away from zero.

**Small gradient on the cylinder.** In cylindrical variables write \(Z(t,\theta)=z(e^{-t+i\theta})\). It solves the same equation with the flat cylinder gradient, and its tail energy tends to zero.

First, \(\|\nabla Z(t,\cdot)\|_\infty\to0\). Indeed, \(e=|\nabla Z|^2\) satisfies \(\Delta e\ge-Ce^2\): differentiating the equation and using the boundedness of \(g,Dg\) gives first \(2|D^2Z|^2-Ce^2-Ce|D^2Z|\). For completeness, on a unit disk select a maximizer \(x_0\) of \((1-|x|)^2e(x)\) and let \(d=(1-|x_0|)/2\); the zero-energy case is trivial. On \(B_d(x_0)\) one has \(e\le4e(x_0)\). The submean inequality after adding \(4Ce(x_0)^2|x-x_0|^2\) gives \(e(x_0)\le 2(\pi\rho^2)^{-1}\int e\) for \(\rho=\min\{d,c_0 e(x_0)^{-1/2}\}\) with \(c_0\) sufficiently small. If the energy is small enough, \(\rho=c_0 e(x_0)^{-1/2}\) is impossible by this same inequality. Hence \(e\) on the half disk is bounded by a constant times its integral on the disk. The translated cylindrical disks have energy uniformly tending to zero.

Put \(m(t)=\fint_{\mathbb S^1}Z(t,\theta)d\theta\), \(w=Z-m\); write \(P_0\) for the angular averaging projection. For \(|\nabla Z|\le \epsilon\) the function
\[
 H=g(Z)|\nabla Z|^2-g(m)|m'|^2
\]
satisfies the pointwise bound \(|H|\le C\epsilon^2|w|+C\epsilon|\nabla w|\), using also \(|m'|\le\epsilon\). We have \(\Delta w=(I-P_0)H\). Set \(\rho(t)=\frac12\int_{\mathbb S^1}|w|^2\). Integration by parts in \(\theta\) shows
\[
 \rho''=\int_{\mathbb S^1}(|w_t|^2+|w_\theta|^2)+\operatorname{Re}\int_{\mathbb S^1}\bar w H
 \ \ge\ \rho
\]
for sufficiently small \(\epsilon\), by Young’s inequality and \(\int|w_\theta|^2\ge\int |w|^2\). The function \(\rho\) is bounded on the tail (in fact tends to zero from \(\nabla Z\to0\)). The comparison principle for \(D_t^2-1\) on \([T,N]\) with a sum of decreasing and increasing exponentials from the two ends, followed by \(N\to\infty\), gives \(\rho(t)=O(e^{-t})\).

On every unit strip in this tail, \(w,\nabla w\) are \(O(e^{-t/2})\) in supremum norm. Here are the exact interior estimates used. Testing \(\Delta w\) against a \(t\)-cutoff times \(w\), using the bound on \(H\) and Young’s inequality, bounds the \(L^2\) gradient norm on a strip by a constant times the \(L^2\) norm of \(w\) on a wider strip. The projection \(I-P_0\) is bounded on every \(L^p\) by Jensen, so the same bound on \(H\) and the interior Poisson estimate yield \(W^{2,2}\) on a narrower strip, then \(W^{1,4}\) by the planar Sobolev embedding, then \(W^{2,4}\) by the same Poisson estimate, and hence \(C^1\). Fixed nested strip widths give uniform constants. In particular \(m''=g(m)|m'|^2+P_0H\), with \(P_0H=O(e^{-t/2})\).

To replace this approximate radial solution by an exact one, write \(X=(m,m')\), \(F(y,p)=(p,g(y)|p|^2)\), \(X'=F(X)+E\), where \(E=(0,P_0H)\). Equip this product with norm \(|y|+L|p|\). Choose \(L\) large and then \(d>0\) small; on \(|p|\le d\), \(F\) has Lipschitz constant at most \(1/8\), because the two bounds for the blocks are \(LCd^2\) and \(1/L+2Cd\). This does not require bounded \(y\). On a late half-line \([T,\infty)\), consider
\[
 V(t)=-\int_t^\infty[F(X(s)+V(s))-F(X(s))-E(s)]\,ds.
\]
Under \(\|V\|=\sup_{t\ge T} e^{(t-T)/4}(|V_y(t)|+L|V_p(t)|)\), the right side is a contraction of ratio at most \(1/2\). It preserves a sufficiently small fixed closed ball there, since \(|m'|\to0\) and the norm of the image of zero tends to zero with \(T\). It has a fixed point \(V=O(e^{-t/4})\). The curve \(X+V=(Y,Y')\) is an exact radial solution, \(Y''=g(Y)|Y'|^2\), and \(Y'\) has finite \(L^2(dt)\) norm because the mean derivative does. We have \(Z-Y=O(e^{-t/4})\) along with both cylindrical first derivatives.

If \(Y\) is constant, \(Z\) extends continuously, and the gradient in the disk is \(O(r^{-3/4})\). Hence \(\nabla z\in L^{2+\eta}\) for some \(\eta>0\). The full weak equation and the interior Poisson estimates give smoothness: a gradient exponent \(q\in(2,4)\) gives \(W^{2,q/2}\) and hence a gradient exponent \(2q/(4-q)\), reaching \(4\) or more in finitely many steps. Then \(W^{2,2}\) gives every finite gradient exponent, and standard interior estimates for the smooth nonlinearity finish.

## 3. The arclength dynamics and the bounded classification

For a nonconstant \(Y\), the speed \(v=|Y'|\) stays positive by smooth ODE uniqueness. The elementary bound \(|v'|\le C_\kappa v^2\) implies its arclength \(\ell\) tends to infinity as \(t\to\infty\). Let \(T=Y_\ell\), \(D=1+|Y|^2\), and
\[
 x=\operatorname{Re}(\bar YT),\qquad y=\operatorname{Im}(\bar YT),\qquad J=y/D.
\]
The arclength equations are
\[
 (\log v)_\ell=\operatorname{Re}(g_\kappa(Y)\bar T)
       =-2(x+\kappa y)/D,\quad
 T_\ell=g_\kappa(Y)-\operatorname{Re}(g_\kappa(Y)\bar T)T .
\]
Since \(D_\ell=2x\), \(\operatorname{Im}(\bar Y g_\kappa(Y))=-2\kappa|Y|^2/D\), and \(x^2+y^2=|Y|^2\), differentiation gives the exact identity
\[
 J_\ell=-\frac{2\kappa x^2}{D^2}\le0,\qquad |J|\le\frac12 .
 \tag{3}
\]
An arclength solution on which \(J\) is constant has \(x=0\), so \(|Y|\) is constant and nonzero (the speed in arclength is one). Writing its radius as \(R\), it has \(T=\pm iY/R\); comparison of the radial component of \(T_\ell=-Y/R^2\) with that of \(g_\kappa(Y)\) yields \(1/R^2=2/(1+R^2)\). Hence \(R=1\) and \(J=\pm1/2\).

For a bounded forward trajectory, compactness of \((Y,T)\) and smooth dependence of the arclength ODE give an arclength-shift limit trajectory with \(J\) equal to its limiting value everywhere. Thus \(\lim J=\pm1/2\). If the limit is \(+1/2\), monotonicity forces \(J=+1/2\) throughout, and the trajectory is precisely the unit circle with \(T=iY\). Its speed satisfies \(v_t=-\kappa v^2\), producing the stated log–log formula. If the limit is \(-1/2\), then \(R\to1\), \(x\to0\), \(y\to-1\), because \(|J|\le R/(1+R^2)\le1/2\) with unique radius of equality. Thus \((\log v)_\ell\to\kappa>0\), so \(\int^\infty d\ell/v<\infty\). This is incompatible with the trajectory being defined for all large \(t\). The bounded classification follows.

## 4. The escaping spiral and completeness of the alternative

If \(Y\) is unbounded, there are arclengths tending to infinity with \(R=|Y|\to\infty\), and hence \(J\to0\) by monotonicity and \(|J|\le R/(1+R^2)\). Any subsequence of late arclengths on which \(R\) were bounded would yield an arclength-shift limit with constant \(J=0\), impossible by §3. (Convergence on compact arclength intervals follows from smooth dependence of the arclength system; \(Y_\ell=T\) has unit speed and \(T_\ell\) is bounded.) Therefore \(R\to\infty\) and \(J>0\) along the tail.

Choose continuous arguments \(\theta=\arg Y\) and \(\alpha=\arg T-\theta\), the latter in \((0,\pi)\) since \(J>0\). The equations read
\[
 R_\ell=\cos\alpha,\qquad
 \theta_\ell=\sin\alpha/R,\qquad
 R\alpha_\ell=\frac{R^2-1}{1+R^2}\sin\alpha
               -\frac{2\kappa R^2}{1+R^2}\cos\alpha .
 \tag{4}
\]
On the clock \(d\sigma=d\ell/R\), one has \(\sigma\to\infty\) because \(R\le R_0+\ell\). The right side of the \(\alpha_\sigma\) equation converges uniformly on \([0,\pi]\) to \(\sin\alpha-2\kappa\cos\alpha\). It has only one zero \(\alpha_*=\arctan(2\kappa)\) there and has sign pointing away from that zero. For each small fixed \(\varepsilon>0\), at sufficiently late \(\sigma\) the derivative is uniformly negative on \([0,\alpha_*-\varepsilon]\) and positive on \([\alpha_*+\varepsilon,\pi]\). An excursion into either region then cannot return across its inner endpoint and would reach \(0\) or \(\pi\) in finite additional \(\sigma\), a contradiction. Hence \(\alpha\to\alpha_*\).

In particular \(R\) eventually strictly increases, and using \(s=\log R\) gives
\[
 \alpha_s=\frac{R^2-1}{1+R^2}\tan\alpha
           -\frac{2\kappa R^2}{1+R^2}.
 \tag{5}
\]
There is exactly one tail solution of (5) tending to \(\alpha_*\), and
\(\alpha(s)-\alpha_*=O(e^{-2s})\). To construct it, put \(q=\alpha-\alpha_*\), \(a=1+4\kappa^2\), and write \(q'=a q+f(s,q)\). Taylor expansion gives \(|f(s,q)|\le C_\kappa(e^{-2s}+e^{-2s}|q|+q^2)\) and \(|\partial_q f(s,q)|\le C_\kappa(e^{-2s}+|q|)\) near \(q=0\). The operator
\[
 q(s)\ \longmapsto\ -\int_s^\infty e^{-a(u-s)} f(u,q(u))\,du
\]
is a contraction on a suitable fixed-radius ball for \(\sup_{s\ge s_0}e^{2s}|q(s)|\) if \(s_0\) is sufficiently large. Any two solutions tending to \(\alpha_*\) must coincide on the tail, since their difference has derivative equal to itself times a coefficient tending to \(a>0\), by the mean-value theorem. This proves the asserted decay for every escaping orbit and gives the required angle to construct one.

Equations (4)–(5) and the speed equation give
\[
 \frac{d\theta}{d\log R}=2\kappa+O(R^{-2}),\qquad
 \frac{d\log v}{d\log R}
   =-\frac{2R^2}{1+R^2}(1+\kappa\tan\alpha)
   =-(2+4\kappa^2)+O(R^{-2}).
\]
It follows that \(\theta=2\kappa\log R+\gamma_0+O(R^{-2})\), \(v=v_0 R^{-(p-1)}(1+O(R^{-2}))\) for \(v_0>0\), and
\[
 \frac{dt}{dR}=(v\cos\alpha)^{-1},
 \qquad t=\frac{R^p}{p v_0\cos\alpha_*}+O(R^{p-2}).
\]
Inverting these relations yields (2).

Conversely, start with the fixed-point angle in (5), integrate for \(\theta\) and \(v>0\) with arbitrary phase and speed constants, and define \(t(R)\) by the displayed derivative. With arclength \(d\ell=dR/\cos\alpha\), \(Y=R e^{i\theta}\) and \(T=e^{i(\theta+\alpha)}\) satisfy (4), the vector arclength equation in §3, and the speed equation. Thus \(Y''=g_\kappa(Y)|Y'|^2\) exactly. The time tends to infinity, and the energy is finite since \(\int v^2dt=\int v\,d\ell\), whose tail is bounded by a constant times \(\int^\infty R^{-(p-1)}dR\). By the logarithmic cutoff argument this radial solution is weak across the puncture. This proves both existence and completeness of the growing alternative.

## 5. What changes in the system as printed

The [existing printed-system note](mazya-printed-frehse-system-isolated-singularities.md) already gives the exact cube-root logarithmic radial example, classifies all finite-energy radial solutions, and proves smoothness of *all* locally bounded weak solutions for the printed equation (without assuming isolated smoothness). These are antecedents here, not new conclusions. The printed degree-zero profile has infinite energy; that correction also appears in the earlier note.

The additional consequence of §2 for the printed system is the *nonradial unbounded* classification. Indeed, for \(\kappa=0\) the same exponentially close exact radial trajectory \(Y\) exists. The quantity \(J\) in (3) is then constant, and the speed equation gives \(v(1+|Y|^2)=c>0\) for any nonconstant \(Y\). If \(J\ne0\), boundedness of \(Y\) would give a positive speed lower bound and contradict its finite \(L^2(dt)\) norm. If \(J=0\), \(Y\) is parallel to \(T\), so \(T_\ell=0\), and \(Y(t)=e^{i\gamma}s(t)\) with \(s+s^3/3=ct+b\). Thus every solution of the printed equation smooth away from an isolated point and of finite energy is either smoothly removable or has this one exact cube-root model with the \(O(r^{1/4})\) uniform error and cylindrical derivative error in (1). Only the nonradial extension is asserted here beyond the antecedent.
