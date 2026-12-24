# A Perron-root tilt excludes small-diameter and high-degree minimizers

Research manuscript, 17 December 2026. Independent proof audit passed; literature priority remains provisional. A logarithmic lower bound for [Galvin–McMillon–Nir–Redlich, Problem 4.2](https://arxiv.org/html/2510.18770v1#S4), including their specific strongly Leontovich graph. No optimal threshold claim. Uses the same Perron-broadcast framework as Csikvári–Lin's asymptotic minimum exponential rate, but a different, nonstationary root measure and a quantitative tree statistic.

Let \(H\) be finite connected undirected, allowing loops, with symmetric adjacency \(A\), positive Perron vector \(\phi\) of norm 1 and Perron root \(\rho>0\). Suppose there is a real eigenvector \(U\) of \(A\), of eigenvalue \(\lambda\in(0,\rho)\), such that
\[
 b=\sum_i \phi_iU_i\log\phi_i\ne0.
\]
Then with \(\theta=\lambda/\rho\) there are constants \(c_0,c_1>0\), depending only on \(H\), such that for any \(n\)-vertex tree \(T\) rooted at \(r\),
\[
 \operatorname{hom}(T,H) \ge c_0\,\rho^{\,n-1}
       \exp\left(c_1\sum_{v\ne r}\theta^{d_T(r,v)-1}\right).       \tag{1}
\]
In particular there is \(C_H<\infty\) such that any tree with maximum degree \(\ge C_H\), or diameter at most \(1+(\log(n-1)-\log C_H)/|\log\theta|\), has at least as many \(H\)-colorings as the path. Quantify \(n\ge2\) for the logarithmic expression. The class of sources that can beat the path consequently has bounded maximum degree and at least logarithmic diameter.

## 1. Proof

Let \(Q_{ij}=A_{ij}\phi_j/(\rho\phi_i)\) and \(\pi_i=\phi_i^2\). The chain is reversible with stationary law \(\pi\), and \(\psi_i=U_i/\phi_i\) is a \(Q\)-eigenfunction of eigenvalue \(\theta\) with \(\pi\)-mean zero. For tree-indexed broadcasting with root law \(\pi\), direct multiplication of the transition probabilities gives
\[
 \rho^{-(n-1)}\operatorname{hom}(T,H)
   =\mathbb E_\pi\exp\left(\sum_v(\deg_T v-2)\log\phi(X_v)\right).
\]
Indeed each directed tree edge contributes one factor \(\phi\) at its child and one inverse factor at its parent; multiplying by \(\phi(X_r)^2\) at the root makes the exponent of \(\phi(X_v)\) equal to \(2-\deg_T v\) at every vertex, canceled by the displayed exponential. Configurations which violate adjacency contribute zero to both sides.

Choose a nonzero \(\epsilon\) with \(\epsilon b>0\) small enough that \(\nu_i=\pi_i(1+\epsilon\psi_i)>0\) for every state. Change just the root law to \(\nu\). Taking the logarithm and applying Jensen yields
\[
 \log\frac{\operatorname{hom}(T,H)}{\rho^{n-1}}
 \ge -D(\nu\|\pi)+\sum_v(\deg_T v-2)\mathbb E_\nu[\log\phi(X_v)].
\]
Reversibility and the eigenfunction give \(\mathbb E_\nu[\log\phi(X_v)]=\mu+\epsilon b\theta^\ell\) at distance \(\ell\), where \(\mu=\sum_i\pi_i\log\phi_i\). Writing \(a_\ell\) for the number of vertices at level \(\ell\), the nonroot level degree sum is \(a_\ell+a_{\ell+1}\) and the root degree is \(a_1\). Consequently
\[
 \begin{split}
 \sum_v(\deg_T v-2)\mathbb E_\nu[\log\phi(X_v)]
 &=-2\mu+\epsilon b\left[(a_1-2)+
                  \sum_{\ell\ge1}(a_{\ell+1}-a_\ell)\theta^\ell\right]\\
 &= -2\mu-2\epsilon b+\epsilon b(1-\theta)
                     \sum_{\ell\ge1}a_\ell\theta^{\ell-1}.
 \end{split}
\]
Thus (1) holds with \(c_0=\exp(-D(\nu\|\pi)-2\mu-2\epsilon b)\), \(c_1=\epsilon b(1-\theta)>0\). The weighted level sum is at least \(\deg(r)\), and also at least \((n-1)\theta^{\operatorname{diam}(T)-1}\). The path upper bound \(\operatorname{hom}(P_n,H)=\mathbf1^\top A^{n-1}\mathbf1\le |V(H)|\rho^{n-1}\) is the Euclidean operator norm bound for the symmetric adjacency. Choose \(C_H\) so \(c_0 e^{c_1 C_H}\ge|V(H)|\).

## 2. Exact application to the authors' looped example

In the strongly Leontovich graph \(H=\widehat{T}(400,3,800)\) of the cited paper, four quotient levels have sizes \((1,400,1200,960000)\), and the row transfer has offdiagonal forward counts \(400,3,800\), backward counts 1, and a single loop at level zero. Its characteristic polynomial is \(p(z)=z^4-z^3-1203z^2+803z+320000\). An eigenvector with root value 1 for a positive root \(z\) has next coordinates
\[
 v_1(z)=(z-1)/400,\qquad v_2(z)=zv_1(z)/(z^2-800),
 \qquad v_3(z)=v_2(z)/z.
\]
By direct rational evaluation, \(p(28.393)<0<p(28.394)\) and \(p(20.428)>0>p(20.429)\). The root \(\rho\) in the first interval is Perron because its displayed vector has all coordinates positive and the graph is connected. Let \(\lambda\) be a root in the second interval, with the displayed (sign-changing) eigenvector on all vertices. For checking \(b\ne0\) use the Perron vector with root value 1; rescaling \(\phi\) to norm 1 cannot change whether the overlap is zero, since \(\sum_i\phi_iU_i=0\).

The root term vanishes. At level 1, \(0.068<\phi_1<0.069\) and \(0<U_1<0.049\), so its negative term has magnitude less than \(400(0.069)(0.049)\cdot3<4.06\) (as \(e^3>1/0.068\)). Level 2 contributes positively since \(0<\phi_2<1\) and \(U_2<0\). At level 3, \(0.0109<\phi_3<0.0113\) and \(U_3<-0.00012\), hence its positive term exceeds \(960000(0.0109)(0.00012)\cdot4>5.02\) (as \(e^4<81<1/0.0113\)). These rational vector bounds follow by substitution of interval endpoints in the displayed formulas (separately bounding numerators and denominators). Thus \(b>0\) and (1) applies, with \(\theta\) about \(0.7195\). A bipartite double cover, if desired as a simple loopless target, multiplies all tree counts by two and inherits the conclusion directly.

Scope: the original Problem 4.2 asks for the **largest** \(d_H(n)\); this supplies only a lower bound, even for this specific \(H\). Targets with no such positive eigenvalue/projection are not covered. No exact earlier logarithmic-diameter or uniform high-degree criterion was located in the original comparison; priority remains provisional.
