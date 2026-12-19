# Okada’s planar translated-boundary favorite sites

## 1. Statement and priority

Let \(S\) be simple symmetric nearest-neighbor walk on \(\mathbb Z^2\), \(S_0=0\). Write \(R_N=\{S_0,\dots,S_N\}\) and \(L_N(x)=\sum_{j=0}^N\mathbf 1_{\{S_j=x\}}\). For a nonempty finite \(H\subset\mathbb Z^2\setminus\{0\}\), put
\[
 \partial_H R_N=\{x\in R_N:(x+H)\cap R_N=\varnothing\},\qquad
 p_H=\mathbb P_0(T_0^+<T_H),\qquad \beta_H=(-\log p_H)^{-1},
\]
where \(T_F=\inf\{j\ge0:S_j\in F\}\) and \(T_F^+=\inf\{j\ge1:S_j\in F\}\).

**Theorem.** If the component of \(0\) in \(\mathbb Z^2\setminus H\) is unbounded, \(0<p_H<1\), and almost surely
\[
 \lim_{N\to\infty}\frac{\max_{x\in\partial_H R_N} L_N(x)}{\log N}=\beta_H,\qquad
 \lim_{N\to\infty}\frac{\log\#\{x\in\partial_H R_N:L_N(x)\ge\delta\beta_H\log N\}}{\log N}=1-\delta
 \quad (0<\delta<1).
 \tag{1}
\]
The assertions hold simultaneously for all these \(H,\delta\). If the component of \(0\) is bounded, \(\partial_H R_N\) is instead empty for all sufficiently large \(N\) almost surely.

This answers the nonempty-obstacle case of [Okada, *Topics and problems on favorite sites of random walks* (2016), §2, Open problem 1, PDF pp. 5–6](https://arxiv.org/pdf/1606.03787#page=5): extend Theorems 2.4 and 2.5 from \(d\ge3\) to \(d=2\), for the class \(\mathcal H(M)\) specified on PDF p. 3. Its path-avoidance condition makes the complement connected. The result above also permits other finite complementary components as long as \(0\) lies in the unbounded one. The empty set, if admitted formally in the displayed definition of \(\mathcal H(M)\), has \(p_H=1\) and an undefined finite coefficient/thick-point threshold in the stated formulas; it is the ordinary range, not a finite-coefficient boundary problem.

The single-neighbor case and the localized excursion-window scheme are due to [Okada, *Frequently visited sites of the inner boundary of simple random walk range* (2016), §4, especially Lemma 4.7 and the proof of Lemma 4.3](https://arxiv.org/pdf/1409.8368#page=13). The open problem lists the one-obstacle and two-moving-obstacle survival estimates required by that scheme. Fixed-set potential and hitting estimates are available in [Uchiyama, *Asymptotic behaviour of a random walk killed on a finite set*, Proposition 1, §§2–3](https://arxiv.org/pdf/1608.06348#page=4); we give elementary finite-set bounds in the needed normalization. The additional ingredient is a two-copy barrier with the **same numerator** as the one-hole asymptotic and a sharpened uniform denominator, which makes the centered second moment summable. Targeted searches by source title, variable \(H\), translated boundary and taboo-set terminology did not identify a preceding full log-law for general fixed \(H\).

## 2. Potential bounds, including the moving pair

Let \(a(0)=0\) be the planar potential kernel, with \((P-I)a=\mathbf 1_{\{0\}}\) and
\[
 a(x)=b\log|x|+\kappa+O(|x|^{-2}),\qquad b=2/\pi .
 \tag{2}
\]
See [Lawler, *Topics in loop measures and the loop-erased walk*, §2.2, displayed potential-kernel asymptotic (8)](https://www.math.uchicago.edu/~lawler/twosidelerw.pdf#page=9) for this simple-walk normalization. For nonempty finite \(F\), choose \(f_0\in F\) and define
\[
 u_F(x)=a(x-f_0)-\mathbb E_x a(S_{T_F}-f_0).
\]
It vanishes on \(F\), is harmonic off \(F\), and equals \(b\log|x|+O_F(1)\) at infinity. It is nonnegative: stop on \(F\) or on exiting a large ball, whose exterior rim values are positive. The same identity along a finite avoiding path to that rim proves strict positivity in the unbounded component of \(F^c\). On any finite component the function is zero by harmonicity and the boundary value.

We need the uniform expansion
\[
 u_F(x)=b\log|x|+\kappa_F+O_F(|x|^{-1})\quad (|x|\to\infty).
 \tag{3}
\]
Here is a short derivation, supplying the error without a harmonic-measure limit assertion. Set \(e_F(y)=(P-I)u_F(y)\) for \(y\in F\), and let \(\sigma_R\) be exit from \(\{|x|<R\}\). For fixed starting point \(x\), optional stopping of the potential kernel gives
\[
 G_{B_R}(x,y)=\mathbb E_x a(S_{\sigma_R}-y)-a(x-y)=b\log R+O_{x,y}(1).
\]
Summing the discrete drift of \(u_F\) up to \(\sigma_R\), its expected increase is both \(b\log R+O_{x,F}(1)\) and \(\sum_{y\in F}e_F(y)G_{B_R}(x,y)\). Hence \(\sum_{y\in F}e_F(y)=1\). These identities are justified by \(\mathbb E_x\sigma_R\le(R+1)^2\) for \(x\in B_R\), from the bounded stopping of \(|S_j|^2-j\); all functions involved are bounded until exit from a fixed ball. Now \(u_F-\sum_{y\in F}e_F(y)a(\cdot-y)\) is bounded and harmonic on the whole recurrent lattice, so it is constant (stop on hitting any fixed vertex and use bounded convergence). Expanding the fixed translates in (2) yields (3). It also shows the normalization is translation-covariant, alternatively immediate from the definition with the translated anchor.

For fixed \(x\notin F\) and \(t\to\infty\),
\[
 \mathbb P_x(T_F>t)=\frac{\pi u_F(x)}{\log t}
    +O_{F,x}\!\left(\frac{\log\log t}{(\log t)^2}\right).
 \tag{4}
\]
Indeed \(u_F(x)=\mathbb E_x[u_F(S_{\sigma_R});\,\sigma_R<T_F]\), and on the rim \(u_F=b\log R+O_F(1)\). Compare the time event with the exit event from radii \(R_-=\sqrt t/\log t\) and \(R_+=\sqrt t\log t\). For the upper bound add \(\mathbb P_x(\sigma_{R_-}>t)\), and for the lower subtract \(\mathbb P_x(\sigma_{R_+}\le t)\). Both errors are \(O(e^{-c(\log t)^2})\): the first uses the uniform mean exit bound and iteration in intervals \(2(R_-+1)^2\), the second uses the exponential maximal inequality for the bounded coordinate increments. This proves (4) including the case \(u_F(x)=0\). A strict first-step version holds at \(x\in F\) with \(u_F(x)\) replaced by \(Pu_F(x)\), by conditioning on the first step.

Now put \(U_n=\lceil e^{n^2}\rceil\), \(t_n=\lfloor U_n/2\rfloor\), and \(\mathfrak a=\pi u_H(0)>0\). The moving pair bound is
\[
 \sup_{0<|z|\le n\sqrt{U_{n-1}}}
 \mathbb P_0(T_{H\cup(H+z)}>t_n)
 \ \le\ \frac{\mathfrak a}{(n+1)^2}
       \bigl(1+O_H(\log n/n^2)\bigr).
 \tag{5}
\]
If \(0\in H+z\), the probability vanishes. Otherwise set \(J_z=H\cup(H+z)\) and
\[
 V_z(x)=u_H(x)+u_H(x-z),\qquad m_z=\min_{y\in J_z}V_z(y).
\]
Then \(V_z-m_z\ge0\) on \(J_z\), and it is harmonic off \(J_z\). For all sufficiently large \(|z|\), (3) and translation covariance give
\[
 m_z=b\log|z|+\kappa_H+O_H(|z|^{-1}),\qquad
 V_z(0)-m_z=u_H(0)+O_H(|z|^{-1}).
 \tag{6}
\]
Indeed on each obstacle one summand vanishes and the other is evaluated at \(\pm z+h\), \(h\) in a fixed finite set. Put \(R=\sqrt{t_n}/\log t_n\). The entire allowed range has \(|z|/R=o(1)\) uniformly, and \(J_z\subset B_R\) for large \(n\). On the exit rim, (3) uniformly gives
\[
 V_z(x)-m_z \ \ge\ b(2\log R-\log|z|)-C_H.
 \tag{7}
\]
Optional stopping on exiting \(B_R\) or hitting \(J_z\) bounds the exit probability by (6) divided by (7). Truncation in time adds at most \(O(e^{-c n^4})\) by the same uniform exit estimate as in (4).

If \(e^{n^2/4}\le |z|\le n\sqrt{U_{n-1}}\), the numerator in (6) differs from \(u_H(0)\) by an exponentially small amount, while (7) is at least \(\pi^{-1}((n+1)^2-O_H(\log n))\). This yields (5) in this range. If \(K\le |z|<e^{n^2/4}\), take the fixed \(K=K(H)\) large enough for the numerator to be at most \(9u_H(0)/8\). The denominator is at least \(\pi^{-1}(3n^2/2-O_H(\log n))\), leaving fixed slack in (5).

For the remaining finite set \(0<|z|<K\) with \(0\notin J_z\), we have \(u_{J_z}(0)<u_H(0)\). Indeed the bounded difference \(u_H-u_{J_z}\), harmonic off \(J_z\), is \(\mathbb E_x[u_H(S_{T_{J_z}})]\) there. Take \(h\in H\) maximizing \(z\cdot h\); \(h+z\) lies beyond this supporting level, and an outward coordinate ray with positive dot product with \(z\) connects it to infinity outside \(H\). Thus \(h+z\) belongs to the same unbounded component of \(H^c\) as \(0\). A finite path along that component has positive probability; its first point of \(J_z\) lies outside \(H\) in that component, where \(u_H>0\). This proves strict positivity of the difference. Apply (4) for each of the finitely many fixed \(J_z\), giving the remaining uniform slack and completing (5).

## 3. The lower bound: admissible returns and a centered pair estimate

Let \(F=H\cup\{0\}\), \(\mathfrak b=\pi(Pu_F)(0)>0\). Positivity follows by taking a simple infinite path from \(0\) in the unbounded locally finite component of \(H^c\); its second vertex lies in the unbounded component of \(F^c\), by the remaining path. Also \(p_H>0\) by traversing the first edge of such a path and back, and \(p_H<1\) by following a finite simple path to \(H\) before returning. Fix \(0<\gamma<\beta_H\), and choose an integer \(D\) with
\[
 p=\mathbb P_0(T_0^+\le D,\ T_0^+<T_H)>0,\qquad h=1+\gamma\log p>0
\]
using \(p\uparrow p_H\) as \(D\to\infty\). Write \(k=\lceil\gamma n^2\rceil\), \(M=U_{n-1}\), \(w=\lfloor M/n^{14}\rfloor\), and \(I=[\lceil M/2\rceil,M-Dk]\cap\mathbb Z\).

For \(\ell\in I\), call its \(k\) successive returns to \(S_\ell\) **good** if each inter-return duration is at most \(D\) and avoids \(S_\ell+H\); denote this event by \(E_\ell\) and the \(k\)-th return time by \(\tau_\ell\). On \(E_\ell\), \(\tau_\ell\le\ell+Dk\). The event is measurable at that time, or in the deterministic increment window \((\ell,\ell+Dk]\); \(\mathbb P(E_\ell\mid\mathcal F_\ell)=p^k\). Let \(A_\ell\) require all of:
1. \(S_\ell\) is a first discovery and its translate \(S_\ell+H\) was not hit before \(\ell\);
2. \(E_\ell\);
3. \(S_\ell+H\) is not hit after \(\tau_\ell\) up to \(U_n\).

Reversing the increments in the first part (which changes their signs and order) makes its probability \(\mathbb P_0(T_F^+>\ell)\), independently of the increments after \(\ell\). At the good stopping time the fresh walk starts at \(S_\ell\). By (4) for the time intervals \(\ell\in I\) and \(U_n-\tau_\ell\in[U_n-M,U_n]\), uniformly in \(\ell\),
\[
 \mathbb P(A_\ell)=d_n(1+O_H(\log n/n^2)),\qquad
 d_n=\frac{p^k\mathfrak a\mathfrak b}{n^2(n-1)^2}.
 \tag{8}
\]
Use \(Q_n=\sum_{\ell\in I}\mathbf 1_{A_\ell}\), so \(\mathbb E Q_n\asymp_H M p^k/n^4=\exp(h n^2-O(n+\log n))\).

For the second moment, first take \(\ell<\ell'\) with \(\ell'-\ell>2w\). Let \(B_\ell\) be the event defined as \(A_\ell\) but with the third requirement only up to \(\ell+w\), and \(C_{\ell'}\) require only \(E_{\ell'}\) and no hit of \(S_{\ell'}+F\) during \([\ell'-w,\ell'-1]\). For large \(n\), \(Dk<w\). The two events depend only on disjoint deterministic increment sets (translation invariance of the events is used for the latter). Window reversal, the stopped walk at \(\tau_\ell\), and (4) give
\[
 \mathbb P(B_\ell)\le\frac{p^k\mathfrak a\mathfrak b}{(n-1)^4}(1+O(\log n/n^2)),\qquad
 \mathbb P(C_{\ell'})\le\frac{p^k\mathfrak b}{(n-1)^2}(1+O(\log n/n^2)).
 \tag{9}
\]
For \(B_\ell\) the last horizon is between \(w-Dk\) and \(w\); both have logarithm \((n-1)^2-O(\log n)\). Let \(z=S_\ell-S_{\ell'}\). If \(A_\ell,A_{\ell'}\) both occur, \(z\ne0\) by first discovery. At \(\tau_{\ell'}\) all of \(B_\ell,C_{\ell'}\) and this displacement are known on the good event, and at least \(U_n-M\ge t_n\) further steps have to avoid both translated holes. Apply (5) when \(|z|\le n\sqrt M\), then drop the displacement restriction and use independence in (9). This gives
\[
 \mathbb P(A_\ell\cap A_{\ell'},\,0<|z|\le n\sqrt M)
 \le \frac{p^{2k}\mathfrak a^2\mathfrak b^2}
               {(n-1)^6(n+1)^2}\,(1+O(\log n/n^2)).
 \tag{10}
\]
In this use of the strong Markov property one can stop at the \(k\)-th return capped at \(\ell'+Dk\), and include the good-return indicator at that bounded stopping time. The coefficient of \(d_n^2\) in (10), before the error, is \(n^4/(n^2-1)^2=1+O(n^{-2})\). This cancellation is why a plain single-obstacle upper bound is not sufficient.

For \(|z|>n\sqrt M\) drop everything except the two good-return events. Conditional on \(\mathcal F_{\ell'}\) the later good event costs \(p^k\). At \(\tau_\ell\) on the first good event \(S_{\tau_\ell}=S_\ell\), so the remaining displacement until \(\ell'\) is a fresh walk of at most \(M\) steps, with uniform tail at \(n\sqrt M\) bounded by \(Ce^{-cn^2}\). Thus this part costs at most \(C p^{2k}e^{-cn^2}\) for each long-gap pair. Combining with (8)–(10) bounds the covariance from above by \(C d_n^2\log n/n^2\) uniformly on the long gaps.

For the other pairs, gaps at most \(Dk\) (and the diagonal) contribute at most \(C M(1+Dk)d_n\), bounding by a single event. Gaps \(Dk<\ell'-\ell\le 2w\) contribute at most \(C M w p^{2k}\), since both good-return windows are disjoint, and the other requirements can be dropped. Relative to \((\mathbb E Q_n)^2\), these bounds are exponentially small and \(O(n^{-6})\), respectively. Consequently
\[
  \operatorname{Var}Q_n/(\mathbb E Q_n)^2=O(\log n/n^2).
 \tag{11}
\]
Chebyshev and Borel–Cantelli give \(Q_n\ge \frac12\mathbb E Q_n=\exp(h n^2-o(n^2))\) eventually almost surely, where here the exponential equality is in logarithmic scale.

For **every** \(U_{n-1}\le N\le U_n\), each of the \(Q_n\) first-discovery sites is distinct, has already acquired \(k+1\) visits by \(U_{n-1}\), and still lies in \(\partial_H R_N\). This is an interpolation by surviving witnesses, not by an alleged monotonicity of the boundary. It gives the first lower bound in (1) by \(\gamma\uparrow\beta_H\). For the second, take \(\gamma>\delta\beta_H\) and then let \(\gamma\downarrow\delta\beta_H\), \(D\to\infty\), obtaining lower logarithmic exponent \(1-\delta\) from \(h\). Only countably many choices of parameters are needed.

## 4. Matching upper bounds and bounded components

For each deterministic candidate discovery time \(\ell\), condition on \(\mathcal F_\ell\). For \(S_\ell\) to be a boundary site with at least \(m\) cumulative visits at some later horizon and with \(\ell\) as discovery time, it must make \(m-1\) returns after \(\ell\) before hitting \(S_\ell+H\). The probability of this future event is \(p_H^{m-1}\), even ignoring the condition that the site was new and that its hole is safe in the past. Thus the expected number of candidates discovered by \(2^{j+1}\) and admitting \(m\) visits in this sense is at most \((2^{j+1}+1)p_H^{m-1}\). For all \(N\in[2^j,2^{j+1}]\) this count simultaneously dominates the number of boundary sites of local time at least \(m\). Taking \(m=\lceil(\beta_H+\varepsilon)j\log2\rceil\) and summing yields the almost-sure upper maximum. Taking \(m=\lceil\delta\beta_H j\log2\rceil\), applying Markov at \(2^{j(1-\delta+\varepsilon)}\), and summing yields the upper logarithmic count exponent. Use countable \(\varepsilon\) and rational \(\delta\) and threshold monotonicity in \(\delta\) to get all real \(0<\delta<1\); countably many finite \(H\) can be treated on the same event.

Finally if the component \(C\) of \(0\) in \(H^c\) is bounded, any \(x\in\partial_H R_N\) forces the entire nearest-neighbor path through time \(N\) into \(x+C\): it visits \(x\), is connected, and avoids \(x+H\). In particular \(\operatorname{diam}R_N\le\operatorname{diam}C\). The planar simple walk has unbounded range almost surely, proving eventual emptiness.