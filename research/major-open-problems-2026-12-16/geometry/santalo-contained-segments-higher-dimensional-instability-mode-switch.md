# Santaló's segment functional in higher dimensions: the first unstable harmonic changes at seven

*Research draft. Independently checked; no external peer review.*

Let \(B\subset\mathbb R^d\) be the unit ball, \(d\ge3\), and normalize the surface area of the convex body \(K\) to \(|S^{d-1}|\). Define
\[
 M_\ell(K)=\int_{S^{d-1}} |K\cap(K-\ell u)|\,d\sigma(u).
\]
This is the oriented contained-segment measure from [Santaló 1967, planar §1.3](https://dugifonsespecials.udg.edu/bitstream/handle/10256.2/8234/SANTAL%C3%93%20047.pdf?isAllowed=y&sequence=1#page=5), in the natural surface-area normalization of his [1986 all-dimensional chord-functional paper](https://dugifonsespecials.udg.edu/bitstream/handle/10256.2/10182/SANTAL%C3%93%20205.pdf?isAllowed=y&sequence=1#page=1). This is a companion to [the planar short-length and sharp disk transition](santalo-contained-short-segments-disk-and-sharp-local-transition.md), not a purported answer for every global fixed length.

For \(0<\ell<2\), let \(c=1-\ell^2/2\), put \(x=(1+c)/2\), and define
\[
 J_d(x)=\int_0^1 v^{(d-3)/2}\sqrt{\frac{1-x}{1-xv}}\,dv,\qquad
 A_d(c)=\frac{xJ_d(x)}{d-1}.
\]
The following two numbers are well-defined unique roots:
\[
 \begin{split}
 c_2&\in(-1,-1/d):&
 (d+1)A_d(c_2)&=\frac{(1-c_2)(-dc_2-1)}{d-1},\\
 c_3&\in(-1,0):&
 2A_d(c_3)&=\frac{-c_3(1-c_3^2)}{d-1}.
 \end{split}                                                         \tag{1}
\]
Put \(c_*=\max(c_2,c_3)\). Then:
* For \(c>c_*\), the ball is a strict local maximum modulo translations, in the Hausdorff topology of all convex bodies of the prescribed surface area. For \(c<c_*\) it is a saddle.
* At \(c=c_*\), the first vanishing nonrigid mode is **degree 2 for \(3\le d\le6\)** and **degree 3 for \(d\ge7\)**. All other nonrigid modes are strictly negative there. The endpoint of nonlinear stability is not asserted here (it is resolved in the separate planar theorem).
* For every fixed \(d\), the ball is the unique global maximizer for all sufficiently small \(\ell\ge0\), up to translations. The global optimizer at intermediate lengths is not identified.

## 1. Shape Hessian with uniform error

Write \(K\) as the radial graph \(a=1+f\), and \(\delta=\|f\|_\infty+\operatorname{Lip}(f)\). Let \(g_\ell(R)\) be the volume of \(RB\cap(RB-\ell e_1)\). The polar rectangle identity underlying [Figalli–Fusco–Maggi–Millot–Morini, Eq. (5.19)](https://arxiv.org/pdf/1403.0516#page=28) gives
\[
 M_\ell(K)=\int_{S^{d-1}}g_\ell(1+f)\,d\sigma-\tfrac12 S_\ell(f),
 \qquad S_\ell(f)\ge0.                                                \tag{2}
\]
For clarity, approximate the distance shell by the radial kernel \(k_\eta(r)=r^{-(d-1)}\chi_\eta(r-\ell)\) with nonnegative unit-mass approximate identity \(\chi_\eta\). In polar coordinates \(r u,s v\), twice the integral of the symmetric radial integrand over \([0,a(u)]\times[0,a(v)]\) is the sum of its integrals over \([0,a(u)]^2,[0,a(v)]^2\) minus the integral with both radial variables between \(a(u),a(v)\). The latter is the nonnegative shell \(S\). Its limit in (2) exists by convergence of the other terms, using continuity of translations of indicators.

Write \(\alpha=2\arcsin(\ell/2)\), \(S=|S^{d-2}|\), and
\[
 T_\ell=\frac{\sin^{d-3}\alpha}{\ell^{d-2}},\qquad b_\ell=2S T_\ell .
\]
For fixed \(u\) write \(v=\cos\theta\,u+\sin\theta\,w\) with \(w\in S^{d-2}\subset u^\perp\). In the difference interval of both radial variables, put \(r=1+f(u)+t(f(v)-f(u))\), \(s=1+f(u)+t'(f(v)-f(u))\), \(t,t'\in[0,1]\). The two radial Jacobians give \((f(v)-f(u))^2\), and the angular measure has weight \(\sin^{d-2}\theta\). With \(H=|ru-sv|\), its shell \(|H-\ell|\le\eta\) is confined to a fixed small \(\theta\)-interval about \(\alpha\). On that interval \(H H'=rs\sin\theta+O_{d,\ell}(\delta)\) a.e.; hence \(H\) is increasing and bi-Lipschitz. The new radial and angular weight is
\[
 \frac{r^{d-1}s^{d-1}\sin^{d-2}\theta}{H^{d-1}|H'|}
                           =T_\ell+O_{d,\ell}(\delta+\eta).
\]
If \(v_0=\cos\alpha\,u+\sin\alpha\,w\), the shell points satisfy
\(|\theta-\alpha|\le C_{d,\ell}(|f(u)|+|f(v_0)|+\eta)\) by the lower Lipschitz bound and evaluation at \(\alpha\). Replacing \(f(v)\) with \(f(v_0)\) in the squared difference incurs \(O_{d,\ell}(\delta\|f\|_2^2)+o_\eta(1)\) after integration: use the Lipschitz bound, and the fact that averaging \(v_0\) over \(u,w\) gives uniform sphere measure. Thus
\[
 S_\ell(f)=b_\ell\sum_{j\ge0}(1-P_j(c))\|f_j\|_2^2
                           +O_{d,\ell}(\delta\|f\|_2^2),
\]
where \(f_j\) is the degree \(j\) harmonic, and \(P_j\) is the normalized zonal polynomial, \(P_j(1)=1\). The spectral identity is the usual spherical-mean formula: averaging over \(v_0\) at inner product \(c\) acts by \(P_j(c)\) on degree \(j\).

Write \(\lambda_j=j(j+d-2)\). The surface-area constraint via the radial Jacobian gives
\[
 \int f=-\frac{d-2}{2}\int f^2-\frac1{2(d-1)}\int|\nabla f|^2
                                  +O_d(\delta\|f\|_{H^1}^2).
\]
The coefficient of \(\|f_j\|_2^2\) in the expansion of (2) is therefore
\(\frac12(g_\ell''(1)-(d-2)g_\ell'(1)-\lambda_jg_\ell'(1)/(d-1)-b_\ell(1-P_j(c)))\).
The \(j=1\) coefficient is zero, as one also sees by inserting an exact small translation of the unit ball. Hence, after dividing the coefficients by \(b_\ell/2>0\), the Hessian is
\[
 W_j(c)=P_j(c)-c-\big(\lambda_j-(d-1)\big)A_d(c).                      \tag{3}
\]
Indeed \(A_d(c)=g_\ell'(1)/(b_\ell(d-1))\). To check its displayed formula, set \(s=\ell/2=\sqrt{1-x}\). The two-cap representation
\(g_\ell(R)=2\kappa_{d-1}\int_s^R (R^2-z^2)^{(d-1)/2}\,dz\)
gives
\[
 A_d(c)=\frac{2s}{d-1}
      \int_s^1\left(\frac{1-z^2}{1-s^2}\right)^{(d-3)/2} dz
        =\frac{xJ_d(x)}{d-1}.
\]

## 2. First losing mode and exclusion of all others

From the preceding integral, \(A_d(c)\) is increasing for \(-1<c\le1/3\): for each \(v\), \(x\sqrt{(1-x)/(1-xv)}\) increases for \(0<x\le2/3\). Integrating by parts in \(z\) also gives the bounds
\[
 \frac{1+c}{(d-1)\big(d-1+(1+c)/(1-c)\big)}
       \ \le\ A_d(c)\ \le\ \frac{1+c}{(d-1)^2}.                        \tag{4}
\]
For example, the unnormalized integral of \((1-z^2)^{(d-3)/2}\) equals \((1-s^2)^{(d-1)/2}/((d-1)s)\) minus \((d-1)^{-1}\int_s^1 (1-z^2)^{(d-1)/2}/z^2\,dz\). Bound the latter by \((1-s^2)/((d-1)s^2)\) times the original integral.

The elementary low polynomials give
\(P_2(c)-c=(1-c)(-dc-1)/(d-1)\) and
\(P_3(c)-c=-(d+2)c(1-c^2)/(d-1)\). Consequently \(W_2\) is positive before its unique root \(c_2\) and negative after it, by strict monotonicity on \((-1,-1/d)\). For \(W_3\) the sign from (1) is that of \((1-2x)(2-2x)-J_d(x)\) for \(c<0\). On \(x\in[0,1/2]\), \(|J_d'(x)|\le 2\int_0^1 v^{(d-3)/2}(1-v)\,dv\le1\), whereas the polynomial decreases with derivative at most \(-2\). At \(x=0\) the polynomial is larger, while at \(x=1/2\) it is smaller; this proves the second unique transition.

The two roots change order at dimension seven. At \(c=c_2\), the condition \(W_3(c_2)<0\) is equivalent by substitution and factoring to \(c_2<-2/(d+1)\). To locate \(c_2\) relative to \(c_0=-2/(d+1)\), put \(N=(d-1)/2\). At \(c_0\), the condition \(W_2(c_0)<0\) is equivalent to
\[
 \mathbb E\big[1-(1+aT)^{-1/2}\big]<\frac1{(N+1)^2},
 \qquad a=\frac{N}{N+2},\qquad T\sim\operatorname{Beta}(1,N).           \tag{5}
\]
In fact \(x=N/(2(N+1))\) there, and \(N J_d(x)=\mathbb E(1+aT)^{-1/2}\); (1) at \(c_0\) has right side \((d+3)/(d+1)^3\) after dividing by \(d+1\). For \(N\le5/2\), the first Taylor upper bound in (5), multiplied by \((N+1)^2\), is \(N(N+1)/(2(N+2))\le35/36<1\). For \(N\ge3\) the left side instead exceeds the right. At \(N=3\) the alternating fourth-order lower bound yields \(5109/5000>1\) in the same normalization. For \(N=7/2,4\) the second-order lower bound
\[
 \frac{N(N+1)}{2(N+2)}-\frac{3N^2(N+1)}{4(N+2)^3}
\]
is already \(>1\); for \(N\ge9/2\) its first term is at least \(99/52\) and its second is \(<3/4\). These estimates use \(\mathbb E T^k=k!/[(N+1)\cdots(N+k)]\). Thus \(c_2<c_0\) up to \(d=6\) and \(c_2>c_0\) from \(d=7\) on; the root ordering follows.

For completeness, every \(j\ge4\) has \(W_j(c)<0\) for \(c\ge c_*\). The elementary representation
\[
 P_j(c)=\mathbb E(c+i\sqrt{1-c^2}\,V)^j
\]
uses the first coordinate \(V\) of a uniform \(S^{d-2}\) in \(\mathbb R^{d-1}\); to see it, average the harmonic powers \(\langle\,\cdot\,,e+iw\rangle^j\) over \(w\perp e\). Since the modulus is at most one,
\[
 |P_j(c)|\le Q_d(c):=c^4+\frac{2c^2(1-c^2)}{d-1}
                        +\frac{3(1-c^2)^2}{(d-1)(d+1)} .
\]
Also \(\lambda_j-(d-1)\ge3(d+3)\). For \(c\ge0\), factoring \(Q_d(c)-c\) gives
\(Q_d(c)-c\le(1-c)(-c+32/[9(d^2-1)])\). If its right side is positive, \(c<4/9\); on that range (4) gives \(3(d+3)A_d(c)\ge3(d+3)/[(d-1)(d+8/5)]>32/[9(d^2-1)]\). If \(d\ge7\) and \(c_*\le c\le0\), then \(|c|\le2/(d+1)\). The lower bound (4) at \(c_0\) gives
\[
 3(d+3)A_d(c)\ \ge\ \frac{3(d+3)^2}{(d+1)(d-1)(d+4)}
   \ >\ \frac2{d+1}+\frac{16}{(d+1)^4}
               +\frac8{(d+1)^2(d-1)}+\frac3{(d+1)(d-1)}
   \ \ge\ |c|+Q_d(c).
\]
The strict middle comparison follows upon multiplying by \((d+1)(d-1)\), using \((d+3)^2/(d+4)=d+2+1/(d+4)\). Finally for \(3\le d\le6\), set \(c_L=-11/(5(d+1))\). The upper bound in (4) gives \(W_2(c_L)>0\) in all four cases, so the remaining range \(c_*\le c\le0\) lies in \([c_L,0]\). Here \(A_d(c)\ge A_d(c_L)\), and \(Q_d(c)\le Q_d(c_L)\) because \(Q_d\) increases with \(c^2\) (use its expectation of \([c^2+(1-c^2)V^2]^2\)). Substitution of \(c_L\) in (4) bounds \(3(d+3)A_d(c_L)\) below by \(1.75,1.15,0.85,0.67\), respectively, while \(|c_L|+Q_d(c_L)\) is respectively below \(1.05,0.72,0.54,0.43\). All finite comparisons here are rational.

## 3. From the Hessian to the extrema

The error in (3) is \(O_{d,\ell}(\delta\|f\|_{H^1}^2)\). Centering at the centroid bounds the first harmonics by \(O_d(\|f\|_2^2)\) in \(L^2\); the constant mode satisfies \(\|f_0\|_2^2=O_d(\delta\|f\|_{H^1}^2)\) by the area constraint. For \(c>c_*\), all higher modes are strictly negative, and the negative weights grow like \(\lambda_j A_d(c)\) because \(|P_j(c)|\le1\). This proves strict local maximality for sufficiently small Lipschitz radial norm. Hausdorff-near convex bodies after centroid translation have small Lipschitz radial norm: if they lie between \((1-e)B\) and \((1+e)B\), their supporting normals at \(a(u)u\) have tangential components \(O(\sqrt e)\) by the inner-ball bound, and the gauge subgradient description bounds the angular derivative of their radii in the same way. For \(c<c_*\) a positive mode gives an increase, and a sufficiently high mode gives a decrease, using small smooth single-mode radial perturbations scaled to fix surface area.

To obtain the short global range, the upper bound in (2) alone gives a strict local maximum **uniformly** as \(\ell\downarrow0\). On radii near one the first and second radius derivatives of \(g_\ell\) converge uniformly to those of \(\kappa_d R^d\), by the two-cap formula (subtract the integral from zero to \(s\) from the ball volume). The upper-bound quadratic form thus tends to
\(\tfrac12d\kappa_d\int(f^2-|\nabla f|^2/(d-1))\), strictly negative on degrees \(\ge2\) with the same coercivity and small lower-mode errors. If competitors existed at arbitrarily small \(\ell\), then \(M_\ell(K)\le |S^{d-1}||K|\) would give \(|K|\ge g_\ell(1)\to |B|\). These bodies are precompact modulo translations: positive volume bounds the product of their John semiaxes below, and fixed surface area bounds the product of the largest \(d-1\) above because \(S(K)\ge2|\operatorname{proj}_{E}K|\ge2\kappa_{d-1}\prod_{i=1}^{d-1}a_i\), for \(E\) spanned by the largest John semiaxes. Thus the smallest semiaxis is bounded below and the largest above. Every limit of competitors is a ball by the equality case of isoperimetry. The uniform strict local bound excludes this sequence. The length-zero case is classical isoperimetry.

