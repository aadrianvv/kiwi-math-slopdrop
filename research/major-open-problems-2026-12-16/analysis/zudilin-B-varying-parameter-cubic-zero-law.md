# Simple exceptional zeros and the varying-parameter bulk law for Zudilin's B-polynomials

Research draft, December 18, 2026. The two new statements here are simplicity at the exceptional real parameters and an explicit cubic-scale empirical zero law. This treats \(B_n^\alpha\), not the distinct alternating \(A_n,\widetilde A_n\) forms.

[Zudilin's 2015 preprint, §4](https://arxiv.org/abs/1504.07696) conjectures nonpositive real zeros in \(x=t^3\) for every real parameter. The [OPSFA13 problems report, §7, p. 11](https://www.emis.de/journals/SIGMA/2016/071/sigma16-071.pdf#page=11) also reports a numerically observed distribution on the negative axis. The all-real root location and the strict interlacing off the exceptional set were already proved by [Aurantium-47, 22 October 2026, earliest public proof commit](https://github.com/Aurantium-47/zudilin-b-polynomial-real-rootedness/commit/bdf93b3006ba8aa5b97290163de169a6376dc31a), whose [proof and README](https://github.com/Aurantium-47/zudilin-b-polynomial-real-rootedness) specifically allow repeated roots at exceptional integer parameters and exclude the limiting distribution. We use their moving-endpoint bound and interlacing, not claim these as new. [Long–Dai–Li–Wang (2020), p. 2](https://userweb.ucs.louisiana.edu/~xxw6637/papers/SAPM2020.pdf#page=2) identify this family with continuous dual Hahn polynomials and obtain microscopic asymptotics through that identification. Their bulk zero law keeps the three dual Hahn parameters fixed and varies the spectral argument; in the displayed second identification with \(B_n^\alpha\), the spectral value is \(-\alpha^2/4\) and all three parameters are functions of the variable \(t\). It therefore does not give the bulk law below. We found no exact prior on that law or on exceptional simplicity in the checked sources.

## 1. Definitions and the known interlacing input

Let \(\omega=e^{2\pi i/3}\); write
\[
 B_n^\alpha(t)=\frac1{n!}\sum_{k=0}^n
 \frac{(\omega t)_k(\omega^2 t)_k(\alpha+t)_{n-k}
                      (\alpha-t+k)_{n-k}}{k!(n-k)!}.
\]
Here \((a)_j\) denotes the rising factorial. Define \(p_n^\alpha(x)=(n!)^2 B_n^\alpha(t)\) for \(x=t^3\). Zudilin's recurrence becomes
\[
 \begin{split}
 p_0^\alpha(x)&=1,\qquad p_1^\alpha(x)=\alpha^2,\\
 p_{j+1}^\alpha(x)&=d_jp_j^\alpha(x)+j\big(x-(j-1+\alpha)^3\big)p_{j-1}^\alpha(x),\\
 d_j&=2j^2+(3\alpha-1)j+\alpha^2\qquad(j\ge1).
 \end{split} \tag{1}
\]
The coefficients are polynomials in \(\alpha\). The degree is at most \(\lfloor n/2\rfloor\); it is exactly this degree, except for \(p_1^0=0\). To see positivity of the leading coefficient even for negative \(\alpha\), write \(E_m=[x^m]p_{2m}^\alpha\), \(O_m=[x^m]p_{2m+1}^\alpha\). Then \(E_0=1\), \(E_m=(2m-1)E_{m-1}\), and \(O_m=d_{2m}E_m+2mO_{m-1}\) with \(O_0=\alpha^2\). Equivalently
\[
 \frac{O_m}{E_m}=(2m+1)(\alpha+m)^2+c_m,\qquad
 c_0=0,\quad c_m=3m^2+\frac{2m}{2m-1}c_{m-1}>0\ (m\ge1).
\]
Thus every nonzero polynomial has positive leading coefficient.

For \(u\ge0\) put \(P_n(u)=p_n^\alpha(-u)\) and define
\[
 U_n=(1-n-\alpha)_+^3.
\]
If \(U_n>0\), test the original sum at the negative real \(t=\alpha+n-1\). Every term with \(k<n\) vanishes, since \((1-n+k)_{n-k}=0\); the surviving term gives
\[
 P_n(U_n)=|(\omega(\alpha+n-1))_n|^2>0. \tag{2}
\]
If \(U_n=0\), the same finite sum at \(t=0\) gives \(P_n(0)=(\alpha)_n^2\).

For \(\alpha\notin\{0,-1,-2,\ldots\}\), the cited moving-endpoint theorem gives simple roots strictly above \(U_n\) for \(P_n\). Its interlacing orientation is that \(P_{2m-1}\) has one root between consecutive roots of \(P_{2m}\) with those of \(P_{2m}\) at both extremes, and the \(m\) roots of \(P_{2m+1}\) alternate with those of \(P_{2m}\), starting with \(P_{2m+1}\). For clarity, at consecutive roots \(u_i\) of \(P_j\) this is the induction with \(P_{j-1}(u_i)\) of sign \((-1)^{i-1}\) and \(P_{j+1}(u_i)\) of sign \((-1)^i\) by (1) and \(u_i>U_j\). The complementing signs are the positive value at the left endpoint \(U_{j+1}\le U_j\) and the sign at infinity from the positive leading \(x\)-coefficient, when degree increases.

## 2. The exceptional parameter values

Let \(\alpha=-k\), \(k\) a nonnegative integer. Every \(p_n^\alpha\) other than \(p_1^0\) has all roots nonpositive by continuity from nearby noninteger parameters; its degree was shown independent of the limiting parameter. Its coefficients are all nonnegative, likewise by continuity. The formula \(p_n^\alpha(0)=(\alpha)_n^2\) shows that zero occurs precisely for \(n\ge k+1\), disregarding \(p_1^0\).

For \(k\ge1\), the strict endpoint proof still applies through \(n=k\). At step \(j=k\), use the same signs at the roots of \(P_k\) and the zero at the left endpoint \(U_{k+1}=0\): the roots between consecutive preceding roots and the extra rightmost root in the degree-growth case, together with zero, account for the degree. If \(k=1\) this simply says \(p_2^{-1}\) is linear with a root at zero. Thus \(p_{k+1}^{-k}\) has a simple zero and its nonzero roots are disjoint from those of \(p_k^{-k}\). Write \(q_j=p_j^{-k}/x\) for \(j\ge k+1\). At the next step \(d_{k+1}=1\), so
\[
 q_{k+2}=q_{k+1}+(k+1)p_k^{-k}.
\]
In particular \(q_{k+2}(0)>0\) and \(q_{k+1},q_{k+2}\) share no nonzero root. For \(k=0\), start instead at \(q_2=1,q_3=6\).

Let \(L_j=[x]p_j^{-k}\). A first later zero of \(L_j\), after the two positive base values above, would force
\[
  L_{j+1}=-j(j-1-k)^3 L_{j-1}<0
\]
by (1), a contradiction to nonnegative coefficients. Thus the eventual zero root always remains simple. The divided recurrence after the initial two \(q\)'s forbids any common negative root of two consecutive \(q\)'s: the multiplier \(j(x-(j-1-k)^3)\) is nonzero at a negative \(x\), so a common root would propagate back to the initial pair. The weak interlacing obtained by continuity assures a root of the next polynomial between every two consecutive roots of the preceding one, including coincident roots in the limit. Thus a repeated negative root would be shared with the next polynomial, which we just ruled out. This proves simplicity of all roots of every nonzero \(B_n^\alpha\).

## 3. The cubic-scale zero law, including varying parameters

Let \(\alpha_n\) be any real sequence with \(\alpha_n/n\to a\in\mathbb R\). Normalize the \(\lfloor n/2\rfloor\) roots \(x\) of \(B_n^{\alpha_n}\) by \(u=-x/n^3\), counting roots with multiplicities. Their empirical probability distributions converge weakly to the distribution on \([0,\infty)\) with CDF
\[
 F_a(u)=\frac2\pi\int_{\min\{1,\max\{0,-a-u^{1/3}\}\}}^1
 \arccos\!\left(\operatorname{clip}_{[-1,1]}
        \frac{2s^2+3as+a^2}{2\sqrt{s[u+(s+a)^3]}}\right)\,ds,\qquad u>0. \tag{3}
\]
Values at endpoints of the interval where the integrand is undefined do not affect it. Set \(F_a(u)=0\) for \(u\le0\). In particular for every fixed \(\alpha\),
\[
 F_0(u)=\frac2\pi\int_0^1\arctan\sqrt{\frac{u}{s^3}}\,ds. \tag{4}
\]

**Proof.** By continuity of the roots of fixed-degree polynomials, for each \(n\) we may perturb \(\alpha_n\) off the nonpositive integers by an arbitrarily small amount chosen so that every scaled root moves by less than \(1/n\). The degree and positive leading coefficient above justify this root continuity. Thus we can use strict interlacing throughout this proof. Fix a positive \(u\) avoiding the countable set of roots of the normalized principal-minor polynomials for this sequence and the countable set of zero coupling locations; such \(u\)'s are dense. Write \(X=n^3u\) and suppress the fixed parameter \(\alpha_n\) in the prefix sequence \(p_j\).

The cubic-scale root count is the number of sign changes in \(p_0(-X),\ldots,p_n(-X)\). Indeed the sign of \(p_j(-X)\) is \((-1)^{k_j}\), where \(k_j\) counts its roots of magnitude less than \(X\), and the strict alternation recalled above gives \(k_{j+1}-k_j\in\{0,1\}\). These sign changes telescope to \(k_n\).

Let \(L\) be the last \(j\in[1,n-1]\) for which \(X+(j-1+\alpha_n)^3<0\), or zero if there is none. For \(1\le j\le L\) we have \(X<U_j\), so \(p_j(-X)>0\). From node \(j=L\) onward construct a real symmetric tridiagonal matrix on indices \(L,\ldots,n-1\) with first diagonal \(p_{L+1}(-X)/p_L(-X)\), the other diagonals \(d_j\), and couplings between nodes \(j-1,j\) of size \(\sqrt{j(X+(j-1+\alpha_n)^3)}\) for \(j>L\). These couplings are real by the definition of \(L\). By (1) its leading principal minors are \(p_{L+j}(-X)/p_L(-X)\) at order \(j\). The standard \(LDL^{\mathsf T}\) inertia test shows that its negative eigenvalue count equals the sign-change count, hence equals \(k_n\), because the first \(L\) signs had all been positive. Replacing the exceptional first diagonal by \(d_L\) changes this count by at most one by the rank-one inequality. When \(L=0\), the exceptional diagonal already equals \(\alpha_n^2\).

Divide the resulting matrix by \(n^2\). For indices \(j/n=s\) its diagonal and off-diagonal coefficients converge uniformly along the real tail to \(D(s)=2s^2+3as+a^2\) and \(B(s)=\sqrt{s[u+(s+a)^3]}\). The left cutoff \(L/n\) tends to \(s_0=\min(1,\max(0,-a-u^{1/3}))\). If needed extend the square-root expression by replacing its radicand with its positive part slightly below \(s_0\), which preserves the uniform convergence along the tail. The empirical eigenvalue measures with weight \(1/n\) per eigenvalue tend to the law of \(D(s)+2B(s)\cos\theta\) under \(ds\,d\theta/\pi\) on \([s_0,1]\times[0,\pi]\). To see this, for each fixed power \(k\) expand its normalized trace into nearest-neighbor closed walks of \(k\) steps (including holds). The \(O(k)\) boundary indices contribute \(o(1)\); elsewhere each local product differs uniformly by \(o(1)\) from its constant-coefficient value at \(s=j/n\). The sum over closed step choices is the constant Fourier coefficient of \((D(s)+2B(s)\cos\theta)^k\), and its Riemann sum is the stated moment. A common row-sum bound gives compact spectral support, so this implies weak convergence of the finite measures. If \(s_0=1\) the tail has \(o(n)\) terms, giving the same zero limit.

For \(s>s_0\) and \(s>0\), \(B(s)>0\), so this finite measure has no atom at zero. Its negative mass is the integral in (3) without the factor 2, since the negative-angle fraction is \(\arccos(\operatorname{clip}(D/(2B)))/\pi\). The normalization by \(\lfloor n/2\rfloor\), rather than \(n\), gives that factor 2. Thus convergence holds at the positive test points. The formula is continuous in \(u>0\) by dominated convergence, and tends to 1 as \(u\to\infty\). To see continuity at 0, outside the limiting cutoff the limiting \(s+a\) is positive and so is \(D(s)=(s+a)(2s+a)\); the identity
\[
 D(s)^2-4s(s+a)^3=a^2(s+a)^2
\]
shows that the limiting clipped ratio is 1. The discarded endpoints have measure zero, so \(F_a(u)\to0\) as \(u\downarrow0\). Monotonicity follows from the root-count limits, and continuity and the dense test points give weak convergence. At \(a=0\), the formula reduces to (4) since \(\arccos(s^{3/2}/\sqrt{u+s^3})=\arctan\sqrt{u/s^3}\).
