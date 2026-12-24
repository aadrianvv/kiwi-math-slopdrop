# The optimal uniform power for short random-walk bridges on expanders

Let \(G\) be a connected finite simple graph on \(n\ge2\) vertices, and let \(R_\ell\) count distinct vertices visited by a walk through time \(\ell\). Use either the \(1/2\)-lazy walk at any integer \(\ell\ge1\), or ordinary simple random walk at positive even \(\ell\). Conditional on \(X_\ell=X_0=r\), the following hold.

1. For maximum degree at most \(\Delta\) and upper spectral gap at least \(\gamma>0\) for the chosen walk, at **every** starting vertex and length,
\[
 \mathbb E_r[R_\ell\mid X_\ell=r]\ \ge\ c_{\Delta,\gamma}\min\{\sqrt{\ell},n\}.
\]
In fact the small-support tail is at most \(\exp(C_\Delta s-c_{\Delta,\gamma}\ell/s)\) for integers \(1\le s\le n/(2\Delta)\). No lower spectral-gap assumption is necessary for even nonlazy bridges.
2. For every \(\varepsilon>0\) there is a family of finite simple **4-regular expanders** with absolute spectral gap bounded below uniformly along the family and distinguished roots \(r\), such that for every large graph in the family and \(1\le\ell\le c\log n\) of the stated parity,
\[
 \mathbb E_r[R_\ell\mid X_\ell=r]\ \le\ C_\varepsilon\ell^{1/2+\varepsilon}.
\]
The gap can depend on \(\varepsilon\). In particular \(1/2\) is the largest exponent valid for *all* bounded-degree expander families, with constants allowed to depend on each family's degree and gap. This neither asserts an upper bound of exact order \(\sqrt{\ell}\) nor rules out a larger exponent when a particular lower gap is prescribed.
3. After pointwise mixing, the linear estimate does hold: with absolute spectral gap at least \(\gamma\) for the chosen walk, \(\mathbb E_r[R_\ell\mid X_\ell=r]\ge c_{\Delta,\gamma}\min\{\ell,n\}\) for \(\ell\ge C_{\Delta,\gamma}\log n\).

The two short-bridge bounds give a sharp uniform power answer to the expander problem in [Sauerwald–Sun–Vagnozzi (2023), §6, p. 19](https://drops.dagstuhl.de/storage/00lipics/lipics-vol261-icalp2023/LIPIcs.ICALP.2023.103/LIPIcs.ICALP.2023.103.pdf#page=19): the bounded-degree lower exponent improves, but not to their suggested linear support. Their question uses a specified root and does not exclude short, pre-mixing bridges. The high-girth result they cite is a separate positive regime: below the girth the bridge lifts to the regular tree, whose range is linear by [Benjamini–Izkovsky–Kesten, Theorem 3 and final example](https://arxiv.org/pdf/math/0605050#page=7). The method in §1 is the expander refinement of [McKenzie–Rasmussen–Srivastava (2021), §3, Lemma 3.3 and Theorem 3.1](https://arxiv.org/pdf/2007.12819#page=11): the improvement here uses the aggregate flux to **all** neighboring vertices at once. The general bounded-degree bounds and their sharpness are treated in the separate [bridge-support phase theorem](sauerwald-sun-vagnozzi-closed-walk-support-sharp-phase.md).

## 1. Universal square-root lower bound

Write \(P\) for the transition matrix, \(d_v\) for the degree at \(v\), and \(A=\operatorname{diag}(\sqrt{d_v})P\operatorname{diag}(\sqrt{d_v})^{-1}\). This symmetric nonnegative matrix has operator norm one, and \(A u=u\) for \(u=(\sqrt{d_v})_v\). Write \(A_S\) for restriction to both indices in \(S\), and \(\lambda_S\) for its largest eigenvalue. Let \(S\) be connected, contain the actual starting vertex \(r\), and satisfy \(t=|S|\le n/(2\Delta)\). Its stationary mass is at most \(\Delta t/n\le1/2\). For any unit vector supported on \(S\), its squared projection on \(u/\|u\|_2\) is at most that mass; applying the upper spectral gap on the orthogonal complement gives \(\lambda_S\le1-\gamma/2\).

Let \(h\) be a nonnegative unit Perron vector for \(A_S\), extended by zero. Set \(T=S\cup N(S)\) and \(b=1_{T\setminus S}Ah\). The set \(T\) is connected and has at most \((\Delta+1)t\) vertices. By symmetry and stationarity,
\[
 \langle b,u\rangle=(1-\lambda_S)\langle h,u\rangle\ge\gamma/2.
\]
Indeed \(Ah=\lambda_Sh+b\), and \(\langle h,u\rangle\ge\|h\|_1\ge1\). Since \(\sum_{v\in T\setminus S}d_v\le\Delta^2t\), Cauchy–Schwarz gives \(\|b\|_2^2\ge\gamma^2/(4\Delta^2t)\). The Rayleigh quotient on \(h+b\), using \(\langle Ah,b\rangle=\|b\|_2^2\), the entrywise nonnegativity of \(A\) and \(b\), and \(\|b\|_2\le1\), yields
\[
 \lambda_T-\lambda_S
 \ \ge\ \frac{(2-\lambda_S)\|b\|_2^2}{1+\|b\|_2^2}
 \ \ge\ \frac{\gamma^2}{8\Delta^2t}.                                     \tag{1}
\]

The normalized positive Perron vector \(g\) for \(A_T\) is at least \(|T|^{-1/2}\) at a maximizer. Propagate this bound along a path in \(T\) to \(r\): for neighboring \(v,w\), \(\lambda_Tg(v)\ge A_{vw}g(w)\ge g(w)/(2\Delta)\), and \(\lambda_T\le1\). Thus \(g(r)^2\ge\exp(-C_\Delta t)\). In the lazy case \(A\) and each principal submatrix are positive semidefinite. In the nonlazy case all eigenvalue contributions to an even diagonal power are nonnegative. Diagonal similarity preserves powers on the diagonal, so
\[
 P^\ell(r,r)\ge (A_T^\ell)_{rr}\ge e^{-C_\Delta t}\lambda_T^\ell,
 \qquad
 \mathbb P_r(X_\ell=r,\ X_j\in S\text{ for every }j\le\ell)
       =(A_S^\ell)_{rr}\le\lambda_S^\ell .
\]
For the last inequality, a symmetric nonnegative matrix has spectral radius equal to its largest eigenvalue. Dividing and using (1) with \(\lambda_T\le1\), the probability that a bridge stays in this \(S\) is at most \(e^{C_\Delta t-c_{\Delta,\gamma}\ell/t}\); if \(\lambda_S=0\) its numerator is zero. There are at most \(\Delta^{2t-2}\) connected vertex sets of size \(t\) containing \(r\): select a deterministic spanning tree and encode its vertex set by the walk traversing each edge twice. Every realized range is connected. Sum over \(t\le s\) and absorb the geometric counting into \(C_\Delta s\) to get the claimed tail. Taking \(s=\lfloor a\min(\sqrt{\ell},n)\rfloor\) for a sufficiently small \(a=a(\Delta,\gamma)>0\) makes that probability at most \(1/2\) whenever \(s\ge1\). The bounded remaining cases use \(R_\ell\ge1\).

## 2. A fixed-size core with a localized stationary transform

Fix a large integer \(p\). Make four rails in columns \(j=1,\ldots,p\), with a \(4\)-cycle on each column and matching edges from one column to the next. Attach the four left ports to the roots of four infinite ternary trees. Attach the four right ports to the four degree-3 vertices \(a_i\) of \(K_5\) minus two disjoint edges; the fifth vertex \(r\) is the start. Each \(a_i\) sees its rail, two other \(a_i\)'s, and \(r\). The resulting infinite graph is simple and 4-regular.

We construct a positive square-summable eigenvector \(f\) for its nonlazy walk \(P_0\). Put \(\lambda=(1+\cos\theta)/2\) and let \(z\) be the smaller positive root of \(4\lambda=z^{-1}+3z\), continuous with \(z(0)=1/3\). Assign common values \(F_j\) on each column, \(F_{p+1}=1\) on the \(a_i\)'s, \(f(r)=1/\lambda\), and \(F_0z^k\) at tree depth \(k\). The necessary equations are
\[
 F_{j-1}+F_{j+1}=2\cos\theta\,F_j,\qquad
 F_p=4\lambda-2-1/\lambda,\qquad F_0=zF_1 .
\]
The first two are solved by \(F_j=\cos((p+1-j)\theta)+B(\theta)\sin((p+1-j)\theta)\), where \(B(\theta)=(\cos\theta-1/\lambda)/\sin\theta=O(\theta)\) and \(B(\theta)<0\) for small positive \(\theta\). Equivalently these values are \(\sqrt{1+B^2}\cos((p+1-j)\theta+\phi(\theta))\) with \(\phi=-\arctan B\). The first zero \(\theta_0\) of \(F_0\) is positive and at most \(\pi/(2(p+1))\), since the displayed phase is continuous and exceeds \(\pi/2\) at that angle. All \(F_j\) with \(j\ge1\) are positive on \([0,\theta_0]\); their nonnegative phases lie strictly below \(\pi/2\). At zero \(F_0-zF_1=2/3>0\), whereas at \(\theta_0\) it is negative. At a crossing \(\theta_*\in(0,\theta_0)\), all equations hold, including the tree-root equation \(4\lambda F_0=F_1+3zF_0\). For large \(p\), \(1/3<z<1/\sqrt3\), so \(\sum_v f(v)^2<\infty\).

The Doob transition \(Q_0(x,y)=P_0(x,y)f(y)/(\lambda f(x))\) is stochastic and reversible for \(\pi(v)=f(v)^2/\sum_w f(w)^2\). In the lazy case the corresponding transform is \(Q=(I+\lambda Q_0)/(1+\lambda)\), a positive semidefinite operator on \(\ell^2(\pi)\); in the nonlazy case put \(Q=Q_0\). Transformation leaves bridge path probabilities unchanged because the weight ratio along a length-\(\ell\) bridge is a constant. For the stated times \(Q^\ell(r,r)\ge\pi(r)>0\) by the constant eigenfunction and the nonnegativity of the remaining spectral contribution. Consequently
\[
 \mathbb P_r(X_j=v\mid X_\ell=r)
   =\frac{Q^j(r,v)Q^{\ell-j}(v,r)}{Q^\ell(r,r)}
   \ \le\ \frac{\pi(v)}{\pi(r)^2}.
\]
Here reversibility bounds the first transition by \(\pi(v)/\pi(r)\). Since \(p\) is fixed, summing over times bounds the chance of visiting a particular vertex at depth \(k\) by \(\min\{1,C_p(\ell+1)z^{2k}\}\). Summing over the \(4\cdot3^k\) vertices at each depth, split at \(k=\lfloor\log(\ell+1)/\log(1/z^2)\rfloor\). The first portion sums to \(O_p((\ell+1)^\zeta)\); the second is a geometric series with ratio \(3z^2<1\) and the same bound. The core contributes only \(4p+5\), and
\[
 \zeta=\frac{\log3}{\log(1/z^2)}\ \longrightarrow\ \frac12
 \quad\text{as }p\to\infty.
\]
Fix \(p\) sufficiently large that \(\zeta\le1/2+\varepsilon\).

## 3. Uniformly expanding finite completions

Truncate the four trees at depth \(D\) and add a cubic expander on the \(4\cdot3^D\) leaves. Such simple cubic graphs with uniform absolute gap exist on those even orders by [Friedman's random regular graph theorem](https://arxiv.org/abs/cs/0405020). Each leaf has its parent plus the three overlay edges, so the resulting simple connected graph is exactly 4-regular, of size \(n\asymp_p 3^D\). Up to length \(\ell\le D\), no path starting at \(r\) can even reach depth \(D\): at the first purported arrival at a leaf it must have used a core-to-tree edge and \(D\) tree descents, with no possible use of the overlay beforehand. The finite and infinite path distributions through that length are identical, also conditional on return. Since \(D\asymp\log n\), the upper bound follows from §2.

For expansion, let \(I,L\) be the numbers of internal tree vertices and leaves on one side \(U\) of a nontrivial cut. Among the \(3I\) child edges of its internal vertices at most \(I+L\) stay in \(U\), since each child has just one parent. Hence \(2I\le L+|\partial U|\), and likewise in the complement. The smaller of the two leaf counts is \(O(|\partial U|)\) by the leaf expansion. The core has only \(4p+5\) vertices and \(|\partial U|\ge1\), so \(\min(|U|,|U^c|)\le C_p|\partial U|\). Cheeger's inequality gives the uniform upper spectral gap.

For the other end use \(E_+(g)=\sum_{vw\in E}(g(v)+g(w))^2\). The absolute gap of the leaf overlay bounds the squared norm on its leaves by \(C E_+(g)\). Average \(g(v)^2\le2g(w)^2+2(g(v)+g(w))^2\) over the three children \(w\) of internal \(v\) and sum over internal vertices. Each child occurs at most once, so the internal squared norm is at most \(2/3\) times the sum of the internal and leaf squared norms, plus \(C E_+(g)\). Absorb the internal term. On the fixed core, alternate signs in a telescoping sum along a path to a tree root to bound the remaining squared norm by \(C_p E_+(g)\) plus \(C_p\) times the tree norm. Thus \(\|g\|_2^2\le C_p E_+(g)\). Since \(E_+(g)=4\langle g,(I+P_0)g\rangle\) for simple random walk on this finite graph with counting inner product, this gives a uniform gap from \(-1\) as well.

## 4. Post-mixing comparison

If \(P\) has absolute spectral gap at least \(\gamma\), the same diagonal similarity as above gives
\[
 |P^k(x,y)-\pi_G(y)|\le \sqrt{\pi_G(y)/\pi_G(x)}\,(1-\gamma)^k ,
 \qquad \pi_G(v)=d_v/\sum_w d_w .
\]
The ratio of any two stationary masses is between \(1/\Delta\) and \(\Delta\). If \(\ell\ge C_{\Delta,\gamma}\log n\), the bridge prefix of length \(m=\lfloor\ell/2\rfloor\) therefore has likelihood bounded below by a positive constant relative to its unconditioned law: the ratio is \(P^{\ell-m}(X_m,r)/P^\ell(r,r)\), with both entries comparable to \(\pi_G(r)\). For the open prefix, with local times \(L_v\), Cauchy–Schwarz gives \(R_m\ge(m+1)^2/\sum_v L_v^2\). Also
\[
 \mathbb E\sum_v L_v^2
  \le C_\Delta\bigl((m+1)/\gamma+(m+1)^2/n\bigr)
\]
by summing the above return bound over each pair of times, conditioned on the earlier location. Jensen gives \(\mathbb E R_m\ge c_{\Delta,\gamma}\min\{m+1,n\}\), and the likelihood transfers it to the bridge. This post-mixing observation does not require the short-bridge lower bound.
