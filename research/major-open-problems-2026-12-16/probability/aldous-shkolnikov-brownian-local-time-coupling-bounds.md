# Convex lower bound and sublinear upper bound for coupled Brownian local times

Research draft, 18 December 2026. Proposed proof for independent review, not externally refereed.

[Aldous–Shkolnikov, EJP 18 (2013), paper 47, printed p. 17, Problem 7.1](https://projecteuclid.org/journals/electronic-journal-of-probability/volume-18/issue-none/Fluctuations-of-martingales-and-winning-probabilities-of-game-contestants/10.1214/EJP.v18-2422.pdf#page=17) ask how small \(\operatorname{Var}(\sum_{i=1}^kL_i)/\operatorname{Var}(L_1)\) can be, where the \(B_i\) are standard Brownian motions relative to the **same filtration**, \(T_i\) is their respective first hit of \(-1\), and \(L_i\) is local time at \(0\) up to \(T_i\). They mention Pitman's example of a negative covariance for two coordinates. We give a universal convex-order lower bound, an exact quadratic deficit, and a co-adapted sublinear upper bound. These are partial bounds, not identification of the minimum or its large-\(k\) order. Targeted searches found no prior result for these bounds.

Use the symmetric semimartingale local-time normalization and write \(D_i=L_i/2\) and \(D=\sum_iD_i\). With \(E\) an exponential of mean one,
\[
               (k-1)+E\ \le_{\rm cx}\ D
                 \qquad\text{for every such coupling}.             \tag{1}
\]
In particular, writing \(V_k\) for the infimum of the ratio in Problem 7.1, we have
\[
   1\le V_k\le \min\{k,\;3(2\pi)^{-1/3}k^{2/3}\},\qquad V_2\le 10/7.
 \tag{2}
\]
The convention for scaling \(L_i\) does not affect the ratios.

## 1. The Brownian active mass and the convex lower bound

For \(t\ge0\), put \(D_i(t)=L_{t\wedge T_i}^0(B_i)/2\) and \(W_i(t)=1+\min(B_i(t\wedge T_i),0)\). Tanaka's formula gives
\[
 W_i(t)=1+M_i(t)-D_i(t),\qquad
 M_i(t)=\int_0^{t\wedge T_i}\mathbf1_{\{B_i(s)<0\}}\,dB_i(s).
\]
Here \(0\le W_i\le1\), and \(dD_i\) is supported on \(W_i=1\). For each coordinate \(D_i(\infty)\) is exponential of mean one: for \(\lambda>0\), the bounded process \(e^{-\lambda D_i(t)}[1-\lambda W_i(t)/(1+\lambda)]\) is a martingale, since the finite-variation term vanishes on \(W_i=1\). Its terminal expectation is \((1+\lambda)^{-1}\). This also shows \(M_i\) is uniformly bounded in \(L^2\) from its displayed pathwise formula and \(0\le D_i(t)\le D_i(\infty)\). Thus \(D=D(\infty)\) has mean \(k\), its variance is the ratio in the problem, and
\[
 W(t):=\sum_i W_i(t)=k+M(t)-D(t),\quad M=\sum_iM_i,\quad
 dD(t)\text{ is supported on }W(t)\ge1,\quad W(\infty)=0.
 \tag{3}
\]
Here \(D(t)=\sum_iD_i(t)\), and \(D_i(\infty)\) above denotes the scalar terminal count. All stopping times \(T_i\) are finite almost surely and \(M\) is square integrable uniformly in time.

For an arbitrary stop-loss test \(\phi(x)=(x-z)_+\), first smooth convexly with a compactly supported convolution kernel (which converges uniformly), and put \(g(x)=E\phi(x+E)\). Consider
\[
 F(d,w)=
 \begin{cases}
     (1-w)\phi(d)+w g(d), &0\le w\le1,\\
     g(d+w-1), &w\ge1 .
 \end{cases}
\]
The first \(w\)-derivatives match at \(1\), since integration by parts in the exponential gives \(g'(x)=g(x)-\phi(x)\), and \(F\) is convex in \(w\). The \(d\)-derivatives also match. For \(w\ge1\) it depends only on \(d+w\); hence the drift contribution \((F_d-F_w)\,dD\) vanishes by (3). The remaining drift in Itô's formula for \(F(D(t),W(t))\) is \(\tfrac12 F_{ww}\,d\langle M\rangle_t\ge0\). The formula across \(w=1\) introduces no local-time term, because \(F_w\) is continuous; equivalently smooth the matching pieces, using zero occupation at that level for the \(d\langle M\rangle\) measure. The martingale integral has mean zero, since \(F_w\) is bounded by the Lipschitz constant of \(\phi\). As \(t\to\infty\), dominated convergence is justified by \(W\le k\) and \(D(t)\le D(\infty)\). We obtain
\[
 E\phi(D(\infty))\ \ge\ F(0,k)=E\phi(k-1+E).
\]
Remove the smoothing, and equality of means gives (1).

The same calculation for \(\phi(x)=x^2\) gives an exact strengthening for each coupling:
\[
          \operatorname{Var}(D)
              =1+E\int_0^\infty \mathbf1_{\{W(t)>1\}}\,
                                        d\langle M\rangle_t .      \tag{4}
\]
Indeed \(F(d,w)=d^2+2(d+1)w\) below \(1\) and \(F(d,w)=(d+w)^2+1\) above \(1\). Use localization for the square test: stopped values of \(F\) are dominated by \(C(1+k+D(\infty))^2\), which is integrable, and the nonnegative bracket term passes by monotone convergence. This proves (4) without a regularity assumption on the joint covariance.

## 2. A predictable coupling with sublinear variance

Fix a deterministic \(T>0\) and a mesh on \([0,T]\). Use a common standard Brownian driver in \(\mathbb R^{\max(k,2)}\). On each mesh interval choose unit integrand vectors for the \(B_i\) from the information at its left endpoint. For the set then alive and negative, if its size is \(m\ge2\), choose \(m\) planar unit vectors with zero sum, for example the directions of a regular \(m\)-gon (opposite directions when \(m=2\)). If the set has one or zero elements its total chosen vector has norm one or zero respectively. Other unit vectors can be arbitrary. After \(T\), choose mutually orthogonal vectors for the \(k\) coordinates. Define the un-killed processes by stochastic integration; Lévy's characterization makes each a standard Brownian motion relative to the common driver's augmented filtration. Killing is used only in the local-time objective and in choosing later integrands. Thus this is a co-adapted construction, not a noncausal coupling of the terminal exponentials.

Let \(J_i(t)=\mathbf1_{\{T_i>t,\ -1<B_i(t)<0\}}\), and let \(s\) be the left mesh point at \(t\le T\). The squared norm of the summed integrand for \(M\), with \(J_i(t)\) replaced by \(J_i(s)\), is at most one. Replacing these proxy indicators by their actual values costs at most
\[
                  (k+1)\sum_i |J_i(t)-J_i(s)|
\]
in that squared norm, because the actual vector has norm at most \(k\) and the proxy at most one. Although the coupling changes with the mesh, the law of every single indicator pair in this comparison is the law of the same pair for one standard Brownian motion with killing. For that fixed marginal, \(J_i(s)\to J_i(t)\) almost surely at every deterministic \(t>0\), outside the null events \(B_i(t)=0,T_i\ge t\) and \(T_i=t\). Dominated convergence in \(t\) on \([0,T]\) shows that for fixed \(k,T\) the expected bracket before \(T\) is at most \(T+o(1)\) as mesh tends to zero. This avoids solving an SDE for an instantaneous discontinuous correlation rule.

After \(T\) the expected additional bracket is \(k\int_T^\infty P(-1<B(t)<0,T_{-1}>t)\,dt\). By reflection, the killed transition density on \((-1,0)\), from \(0\), is \(p_t(x)-p_t(x+2)\), where \(p_t\) is the centered Gaussian density of variance \(t\). For \(-1<x<0\),
\[
 0\le p_t(x)-p_t(x+2)\le \frac{2(x+1)}{\sqrt{2\pi}\,t^{3/2}},
\]
using \((x+2)^2-x^2=4(x+1)\) and the mean value bound for the exponential on the nonnegative half-line. The tail bracket is at most \(\sqrt{2/\pi}\,k/\sqrt T\). Since \(D(\infty)-k=M(\infty)\), the variance is the expected bracket. Let the mesh tend to zero in the upper bound for the infimum, and take \(T=(k/\sqrt{2\pi})^{2/3}\) to get the sublinear term in (2). Independent Brownian motions separately give \(V_k\le k\).

## 3. One explicit two-coordinate construction

Write \(s=(B_1+B_2)/2\), \(d=(B_1-B_2)/2\). First reflect (\(ds=0\)) from the origin until \(|d|=1/7\); the two coordinates are never simultaneously negative in this stage. Then run synchronously (\(dd=0\)) until \(s=-2/7\); no coordinate can be killed before this. Finally reflect again (\(ds=0\)) until one coordinate is killed, after which there is no further cross term. These predictable switches in a common one-dimensional driver give standard Brownian marginals.

In the synchronous stage both coordinates are negative exactly for \(s<-1/7\). The mean occupation there for a Brownian center from \(0\) killed at \(-2/7\) is \((1/7)^2\) (integrate its Green density \(2(s+2/7)\) on \((-2/7,-1/7)\)). The final reflecting stage has \(d\) a Brownian motion in \((-5/7,5/7)\) started at \(1/7\) or \(-1/7\) and killed at the endpoints. Both coordinates are negative exactly for \(|d|<2/7\). Its expected occupation of \((-2/7,2/7)\) is \(15/49\), by the elementary interval Green function, or by solving the mean-time equation \(\tfrac12 f''=-\mathbf1_{\{|d|<2/7\}}\) with zero endpoint values and even symmetry. The signed cross bracket is therefore \(1/49-15/49=-2/7\). The two marginal variances are one, giving total ratio \(2-4/7=10/7\). This explicit bound is not claimed optimal.