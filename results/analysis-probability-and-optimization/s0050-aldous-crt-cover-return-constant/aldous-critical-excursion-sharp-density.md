# The sharp density of the critical-tree excursion variable

**Status.** Proof checked independently internally; not externally refereed. This is a companion to the sharp excursion-tail and CRT-constant proof. It answers the density question in [Aldous, *Random walk covering of some special trees* (1991), Conjecture 10 and equation (14)](https://www.stat.berkeley.edu/~aldous/Papers/me51.pdf#page=10), in the entire nontrivial critical finite-variance class. Aldous conjectured a density coefficient of six; the exact coefficient is four. His equation (14) and remarks are prior, as is the finite-variance tail equivalent from the preceding companion. The new step is a stopped-kernel estimate that upgrades the tail to the pointwise density without any higher offspring moment or a regular-variation assumption on the density. A targeted search of the literal conjecture and the critical-tree walk literature did not find an earlier exact density equivalent.

Let \(Q\) be the nonconstant offspring law with \(\mathbb E Q=1\), \(0<\sigma^2=\operatorname{Var}Q<\infty\), pgf \(\phi\), and atom \(p_0=\mathbb P(Q=0)\). On its unconditioned finite Galton–Watson tree, let \(R\) be Aldous's number of crossings from the added fictitious root into the old root before cover. Write \(B=\Gamma(R)\), with unit gamma rate, and \(F(x)=\mathbb P(B>x)\). The preceding proof gives
\[
                        xF(x)\longrightarrow A:=4/\sigma^2.     \tag{1}
\]
Then the continuous density \(f\) of \(B\) satisfies
\[
                        x^2 f(x)\longrightarrow A.              \tag{2}
\]

## 1. The exact positive kernel and its stopping identity

The companion's exact recursion says \(B\) has the law of \(H(M)\) with \(M=\max_{i\le Q} B_i\), \(B_i\) independent copies, and \(H(y)\) having law \(\Gamma(1+\operatorname{Pois}(y))\). The gamma mixture density is
\[
 h(y,x)=e^{-y-x}\sum_{\ell\ge0}\frac{(yx)^\ell}{(\ell!)^2},
       \qquad x,y\ge0 .
\]
It is symmetric. It is also the probability that independent Poisson variables of means \(y\) and \(x\) agree, so \(0\le h\le1\). In particular \(f(x)=\mathbb E h(M,x)\) is a bounded continuous version of the density, with \(f\le1\). The law of \(M\) has atom \(p_0\) at zero, and its cdf at \(y>0\) is \(\phi(1-F(y))\), so its remaining mass has density \(a(y)f(y)\) with \(a(y)=\phi'(1-F(y))\). Symmetry gives the positive-kernel form of Aldous's (14):
\[
 f(x)=p_0 e^{-x}+\mathbb E_x[a(Z_1)f(Z_1)],\qquad
                    0\le a(y)\le1,                              \tag{3}
\]
where the Markov chain \(Z\) has one-step law \(Z_1\mid Z_0=y\) given by \(H(y)\). By finite variance and (1),
\[
 1-a(y)\le\sigma^2 F(y)=O(1/y).
                                                                    \tag{4}
\]
Indeed \(\phi'(1)-\phi'(1-F(y))\) is bounded by \(F(y)\phi''(1)\).

For \(t>0\) put \(p_t(x,y)=t^{-1} h(x/t,y/t)\). These are Markov kernels with exact composition \(p_s p_t=p_{s+t}\). Their Laplace transforms in \(y\) are
\[
           \int_0^\infty p_t(x,y)e^{-\lambda y}\,dy
                 =(1+t\lambda)^{-1}
                    \exp\!\left(-x\lambda/(1+t\lambda)\right).
\]
Composition follows by substitution in this expression and uniqueness of the Laplace transform. Thus \(Z_m\) has density \(p_m(x,\cdot)\) given \(Z_0=x\) for integer \(m\ge1\). We will use \(p_m\le1/m\), and the exact scaling \(x p_m(x,xv)=p_{m/x}(1,v)\).

For a bounded integer stopping time \(S\), (3) iterates to
\[
 f(x)=\mathbb E_x\left[f(Z_S)\prod_{j=1}^{S}a(Z_j)
            +p_0\sum_{j=0}^{S-1}e^{-Z_j}\prod_{i=1}^{j}a(Z_i)\right].
                                                                    \tag{5}
\]
Empty products are one. This follows directly from the bounded-time martingale formed by the weighted terminal term plus the cumulative source. No infinite-time optional stopping is used.

## 2. A uniform density bound by stopping at a proportional interval

Write \(I_x=[x/2,2x]\), \(J_x=[x/4,4x]\), and \(\tau=\inf\{j\ge1: Z_j\notin I_x\}\). Fix \(0<\epsilon<1/4\), put \(m=\lfloor\epsilon x\rfloor\), and assume \(x\ge2/\epsilon\) so \(m\ge\epsilon x/2\). The stopped identity will use \(S=\tau\wedge m\). The conditional increment has mean one and conditional variance \(2Z_j+1\), since \(H(Z_j)\) is a sum of \(\operatorname{Pois}(Z_j)\) mean-one exponentials plus one additional independent exponential. Hence \(Z_j-x-j\) is a martingale with second moment \(2jx+j^2\), and Doob's inequality gives the uniform estimate
\[
                   \mathbb P_x(\tau\le m)\le C_0\epsilon.         \tag{6}
\]
Indeed an exit before \(m\) displaces the centered martingale by at least \(x/4\). An exit step from \(I_x\) to outside \(J_x\) has probability at most \(C e^{-c x}\) from any state in \(I_x\). To see this, for \(y\in I_x\) and \(s\in(-\infty,1)\),
\[
 \mathbb E(e^{s(Z_{j+1}-y)}\mid Z_j=y)
                 =(1-s)^{-1}\exp(ys^2/(1-s)).
\]
A transition outside \(J_x\) requires either \(Z_{j+1}-y<-x/4\) or \(Z_{j+1}-y>2x\). Use a fixed negative or positive \(s\), respectively, small enough that the linear deviation term dominates the quadratic \(ys^2/(1-s)\le2xs^2/(1-s)\). A union bound over the \(m\) possible exit steps yields
\[
                  \mathbb P_x(\tau\le m,\ Z_\tau\notin J_x)
                                     \le Cx e^{-c x}.             \tag{7}
\]
All constants here are absolute and independent of \(\epsilon\).

Let \(M_*(x)=x^2 f(x)\). The source in (5) is at most \(m e^{-x/2}\), since \(Z_j\in I_x\) for \(j<S\). The no-exit terminal contribution, without its weights and no-exit restriction except \(Z_m\in I_x\), is at most
\[
             \int_{I_x}p_m(x,y)f(y)\,dy
                 \le m^{-1}F(x/2)\le C_\epsilon x^{-2} .
\]
The last step uses (1), with constants depending on the offspring law and fixed \(\epsilon\). On exit inside \(J_x\), use \(x^2 f(Z_\tau)\le16\,\sup_{y\in J_x}M_*(y)\) and (6). The far overshoot is controlled by \(f\le1\) and (7). Thus
\[
                M_*(x)\le C_\epsilon+
                    \theta \sup_{x/4\le y\le4x} M_*(y),
             \qquad \theta=16C_0\epsilon .                        \tag{8}
\]
Enlarge \(C_\epsilon\) to cover \(0<x<2/\epsilon\), where \(M_*(x)\le x^2\). Fix this \(\epsilon\) small enough that \(16\theta<1\), and iterate (8). After \(k\) steps the remainder is at most \(\theta^k\sup_{y\le4^k x}M_*(y)\le(16\theta)^k x^2\), whereas the accumulated constants are bounded by \(C_\epsilon/(1-\theta)\). Letting \(k\to\infty\) proves
\[
                     \sup_{x>0} x^2 f(x)<\infty .                \tag{9}
\]
Once (9) is established its constant is fixed; a new \(\epsilon\) in the following argument can be arbitrarily small.

## 3. Recovering the exact coefficient from the tail

Again use (5) at \(S=\tau\wedge m\), now for any sufficiently small fixed \(\epsilon>0\) and then \(x\to\infty\). On \(\tau>m\), all \(Z_j\) used in the product are in \(I_x\); (4) gives
\[
     0\le1-\prod_{j=1}^m a(Z_j)
            \le\sum_{j=1}^m (1-a(Z_j))\le C\epsilon .
\]
By (9), replacing that product by one costs at most \(C\epsilon x^{-2}\). Replacing the no-exit indicator by \(1_{\{Z_m\in I_x\}}\) also costs \(C\epsilon x^{-2}\), by (6) and (9). The terminal contribution from exit within \(J_x\) costs \(C\epsilon x^{-2}\) by the same bounds and the one outside \(J_x\) is \(O(xe^{-cx})\) by (7). The source is exponentially small. Therefore
\[
 x^2 f(x)=x^2\int_{I_x}p_m(x,y)f(y)\,dy+O(\epsilon)+o_x(1)
         =\int_{1/2}^{2}p_{m/x}(1,v)\,x^2 f(xv)\,dv
                           +O(\epsilon)+o_x(1).                  \tag{10}
\]
The constant in \(O(\epsilon)\) depends only on the offspring law, not on this new \(\epsilon\).

By (1), for every \(0<b<c<\infty\),
\[
       \int_b^c x^2 f(xv)\,dv=x(F(xb)-F(xc))
                              \longrightarrow A(1/b-1/c).
\]
Thus these locally finite measures converge on compact positive intervals to \(A v^{-2}\,dv\); for a continuous test use step-function approximation and the same bounded interval masses. The integrand kernel in (10) converges uniformly on \([1/2,2]\) to \(p_\epsilon(1,v)\) because \(m/x\to\epsilon>0\). It follows that
\[
 \limsup_{x\to\infty}
 \left|x^2f(x)-A\int_{1/2}^{2}p_\epsilon(1,v)v^{-2}\,dv\right|
                              \le C\epsilon.
\]
Finally, \(p_\epsilon(1,\cdot)\) tends weakly to \(\delta_1\), by the displayed Laplace transform (or mean \(1+\epsilon\) and variance \(2\epsilon+\epsilon^2\)). The integral converges to one, because its test is bounded and continuous in a neighborhood of the point 1. Letting \(\epsilon\downarrow0\) proves (2). Together with the previously proved tail, this gives the full corrected sharp asymptotic in the original density problem.
