# Uniform near-critical speed secants on Galton–Watson trees

**Theorem.** Let \(N\) be a supercritical offspring variable of mean \(m>1\) with \({\mathbb E}N^4<\infty\). Leaves are allowed and the tree is conditioned on survival for the walk's speed. Write \(f_2={\mathbb E}[N(N-1)]>0\), and \(v(\lambda)\) for the speed per step of the walk with weight \(\lambda\) towards the parent and weight one to each child. There are \(\epsilon_0>0\) and \(C<\infty\) depending on the offspring law such that, for \(m-\epsilon_0<\lambda_1<\lambda_2<m\),
\[
 \left|\frac{v(\lambda_2)-v(\lambda_1)}{\lambda_2-\lambda_1}
       +\frac{m-1}{2 f_2}\right|\le C(m-\lambda_1).
 \tag{1}
\]
Thus the speed is strictly decreasing throughout a whole left neighborhood of the critical bias for every such law. Where an interior derivative exists, it converges from the left to the endpoint coefficient in (1). This is a uniform **two-bias** result, not just an asymptotic of \(v(\lambda)/(m-\lambda)\).

**Prior and scope.** [Lyons–Pemantle–Peres, *Unsolved Problems Concerning Random Walks on Trees* (1997), Question 2.1](https://rdlyons.pages.iu.edu/pdf/opentree7.pdf#page=3) asks for monotonicity throughout the bias range for leafless offspring. This theorem is a separate near-critical partial result, valid even with leaves; it does not prove global monotonicity for arbitrary progeny. The [Ben Arous–Hu–Olla–Zeitouni Einstein relation (2013), arXiv:1106.4387, Theorem 1.2 and Proposition 3.1](https://arxiv.org/pdf/1106.4387#page=3) gives a critical-point secant limit (and an escape-probability linear response) in their setting; [Bowditch–Tokushige (2020), Theorem 1.1](https://arxiv.org/abs/1906.07913) gives interior differentiability in specified ballistic CLT regimes. Neither statement is the uniform two-bias estimate. [Mandarapu–Kunkunuru, arXiv:2609.29894v3, §2](https://arxiv.org/pdf/2609.29894#page=3) explicitly distinguishes the Einstein relation from critical-neighborhood monotonicity. Targeted searches found no exact predecessor for the uniform left secants. The coefficient consistent with the earlier Einstein relation is credited, not claimed new by itself. Here speed is discrete time, as in [Aïdékon, Thm. 1.1](https://arxiv.org/pdf/1111.4313#page=2). This is a proposed proof, not externally refereed.

## 1. Escape moments at a single bias

Use unconditioned Galton–Watson expectation for the escape random variable \(\beta^\lambda\), set to zero on extinction. Coupled on the same tree, it is nonincreasing in \(\lambda\); the escape recursion with independent children gives
\[
 \beta^\lambda=S^\lambda/(\lambda+S^\lambda),\qquad
 S^\lambda=\sum_{i=1}^N\beta_i^\lambda .
 \tag{2}
\]
The finite-depth recursion starts from escape value one and decreases to this probability; it gives the same-tree monotonicity. We only use biases in a sufficiently small fixed left neighborhood of \(m\), with \(\lambda\ge\lambda_0>\sqrt m>1\) and with \(\lambda>\lambda_c\) as in Aïdékon's theorem. Write \(B={\mathbb E}\beta^\lambda>0\) by transience on survival, and \(\delta=m-\lambda\). Taking expectations in (2) gives
\[
 \delta B={\mathbb E}\frac{(S^\lambda)^2}{\lambda+S^\lambda}
 \ \ge\ \frac{m^2 B^2}{\lambda+mB}.
 \tag{3}
\]
The inequality is Jensen for the convex function \(s^2/(\lambda+s)\); it works for unbounded offspring. Hence \(B=O(\delta)\).

Uniformly over this collar, \({\mathbb E}(\beta^\lambda)^r=O(B^r)\) for integer \(1\le r\le4\), and \({\mathbb E}(S^\lambda)^r=O(B^r)\) as well. Induct on \(r\), expanding the conditional \(r\)-th moment of the independent-child sum. The single-child terms contribute \(m{\mathbb E}(\beta^\lambda)^r\); every other term is \(O(B^r)\) by the lower moments and \({\mathbb E}N^r<\infty\). Then \(\beta^\lambda\le S^\lambda/\lambda\) and \(m/\lambda^r<1\) uniformly for \(r\ge2\) close to \(m\) absorb the single-child term.

Set \(b_*=(m-1)/f_2\). In fact
\[
 B=b_*\delta+O(\delta^2).
 \tag{4}
\]
To see this, \( {\mathbb E}S^2=m{\mathbb E}\beta^2+f_2 B^2\) and
\({\mathbb E}\beta^2=\lambda^{-2}{\mathbb E}S^2+O(B^3)\), the latter by expanding \((1+S/\lambda)^{-2}\) to zeroth order. Thus \({\mathbb E}S^2=f_2\lambda^2 B^2/(\lambda^2-m)+O(B^3)\). Equation (3) gives \(\delta B=\lambda^{-1}{\mathbb E}S^2+O(B^3)\). Divide by \(B>0\), use \(B=O(\delta)\) and \(\lambda/(\lambda^2-m)=(m-1)^{-1}+O(\delta)\), and obtain (4).

## 2. Uniform two-bias escape slope

Put \(\Delta=\lambda_2-\lambda_1>0\), \(\delta_j=m-\lambda_j\), and attach superscripts \(j=1,2\) for the coupled escape probabilities and sums at those biases. Define \(g=(\beta^1-\beta^2)/\Delta\ge0\), \(M={\mathbb E}g\), and \(G=\sum_{i=1}^N g_i\) for its subtree copies. All variables have finite moments at each fixed \(\Delta>0\). Subtracting (2) gives
\[
 \lambda_2 g=\beta^1(1-\beta^2)+(1-\beta^1)(1-\beta^2)G .
\]
Therefore for \(F=1-(1-\beta^1)(1-\beta^2)\),
\[
 {\mathbb E}[FG]=\delta_2 M+{\mathbb E}[\beta^1(1-\beta^2)].
 \tag{5}
\]
The same exact difference also gives \(g\le C S^1+G/\lambda_2\). Use
\((x+y)^2\le(1+\eta)y^2+C_\eta x^2\) with \(y=G/\lambda_2\) and fixed \(\eta>0\) small enough that \((1+\eta)m/\lambda_0^2<1\). Since \({\mathbb E}G^2=m{\mathbb E}g^2+f_2 M^2\), the resulting inequality absorbs the single-child term and shows
\[
 \|g\|_2+\|G\|_2=O(M+B_1).
 \tag{6}
\]
This does not presuppose a uniform bound on \(M\).

Write \(H={\mathbb E}[(\beta^1+\beta^2)g]\). We need the contribution of a child's own escape to (5), not just its independent siblings. Define \(J(\lambda,z)=z^2[1-(1+z/\lambda)^{-2}]\). For \(z\ge0\) in the collar, \(|\partial_z J|\le C z^2\) and \(|\partial_\lambda J|\le C z^3\). Thus, since \(S^1-S^2=\Delta G\),
\[
 \Delta^{-1}|{\mathbb E}J(\lambda_1,S^1)-{\mathbb E}J(\lambda_2,S^2)|
 \le C\,{\mathbb E}[(S^1)^2G+(S^1)^3]
 =O(B_1^2(M+B_1)).
\]
The last equality uses (6) and the fourth-moment bound of §1. At each bias, exactly
\[
 (\lambda^2-m){\mathbb E}\beta^2=f_2B^2-{\mathbb E}J(\lambda,S).
\]
Subtract these identities and divide by \(\Delta\): the additional coefficient-change term is \((\lambda_1+\lambda_2){\mathbb E}[(\beta^2)^2]\), of order \(B_1^2\), where the inner superscript \(2\) denotes the second bias. This proves
\[
 H=\frac{f_2}{m(m-1)}(B_1+B_2)M
          + O\big(\delta_1^2(M+1)\big).
 \tag{7}
\]

Now \(F=1-[(1+S^1/\lambda_1)(1+S^2/\lambda_2)]^{-1}
 =S^1/\lambda_1+S^2/\lambda_2+O((S^1)^2)\).
The error times \(G\) costs \(O(B_1^2(M+B_1))\) by the same bound as above. In the main term
\[
 {\mathbb E}[S^jG]=m{\mathbb E}[\beta^j g]+f_2 B_j M .
\]
Use \(\lambda_j^{-1}=m^{-1}+O(\delta_1)\) and (6) to replace these factors by \(m^{-1}\) at error \(O(\delta_1^2(M+1))\). By (7), this yields
\[
 {\mathbb E}[FG]
   =\frac{f_2}{m-1}(B_1+B_2)M+O(\delta_1^2(M+1))
   =(\delta_1+\delta_2)M+O(\delta_1^2(M+1))
\]
using (4). In (5) the term \({\mathbb E}[\beta^1\beta^2]\) is \(O(B_1^2)\). Subtraction therefore gives
\(\delta_1 M=B_1+O(\delta_1^2(M+1))\).
Divide by \(\delta_1\) and absorb the \(O(\delta_1)M\) term on a smaller collar. This first yields bounded \(M\), then yields the sharp uniform secant
\[
 \frac{B_1-B_2}{\Delta}=M=b_*+O(\delta_1).
 \tag{8}
\]

## 3. Transfer to speed with difference-controlled error

At a single bias put \(u=\lambda-1\) and let \(L_j=\sum_{i=0}^j\beta_i^\lambda\) for independent copies, including \(\beta_0^\lambda\). For \(j\ge0\) the Aïdékon conditional degree weight is
\[
 W_j={\mathbb E}\frac{\beta_0^\lambda}{u+L_j}
  =\frac{B}{u}-\frac{{\mathbb E}[(\beta^\lambda)^2]+jB^2}{u^2}
    +G_j,\qquad
 G_j={\mathbb E}\frac{\beta_0^\lambda L_j^2}{u^2(u+L_j)} .
\]
Set \(w_j=u W_j/B\), \(b=B/u\), \(l={\mathbb E}[(\beta^\lambda)^2]/(uB)\), and \(e_j=uG_j/B\). Then \(w_j=1-l-j b+e_j\).

We give the difference control, since an uncontrolled \(O(\delta^2)\) for the value would not suffice. Uniformly in \(j\), \(\|L_j\|_4\le C(j+1)B\), by the triangle inequality, and hence \(G_j=O((j+1)^2 B^3)\). To compare biases, the function \(z^2/[u^2(u+z)]\) has derivatives bounded by \(C z\) in \(z\) and \(C z^2\) in \(u\), for all \(z\ge0\) and the collar's \(u\). Couple all the copies. The change in \(u\) is \(\Delta\), the change in \(L_j\) is \(\Delta\sum_{i=0}^j g_i\), and the change in the numerator's \(\beta_0\) factor is \(\Delta g_0\). Cauchy–Schwarz and Hölder bound the resulting terms using \(\|L_j^1\|_4\le C(j+1)B_1\), \(\|\beta_0^2\|_4\le C B_2\) (bias index \(2\)), and \(\|\sum_{i=0}^j g_i\|_2\le C(j+1)\) by (6) and (8). For instance the two stochastic terms after division by \(\Delta\) are bounded by \({\mathbb E}[g_0(L_j^1)^2]\) and \({\mathbb E}[\beta_0^2 L_j^1\sum g_i]\), both \(O((j+1)^2 B_1^2)\). Thus \(|G_j^1-G_j^2|\le C\Delta(j+1)^2 B_1^2\). Divide normalized differences using \(B_2\le B_1\) and \(|B_1-B_2|=O(\Delta)\). We obtain
\[
 e_j^i=O((j+1)^2 B_i^2),\qquad
 |e_j^1-e_j^2|\le C\Delta(j+1)^2 B_1 .
 \tag{9}
\]
For \(l\), the same elementary quotient estimate uses \(|{\mathbb E}[(\beta^1)^2]-{\mathbb E}[(\beta^2)^2]|=\Delta H=O(\Delta B_1)\) to give \(l^i=O(B_i)\), \(|l^1-l^2|=O(\Delta)\). Also
\[
 (b^1-b^2)/\Delta=1/f_2+O(\delta_1)
\]
by (8) and \(u=m-1+O(\delta_1)\).

Aïdékon's effective degree is \(R={\mathbb E}[N w_N]/{\mathbb E}w_N\), so
\[
 R=m+\frac{-\operatorname{Var}(N)b+{\mathbb E}[(N-m)e_N]}
                   {1-l-m b+{\mathbb E}e_N}.
\]
The denominator is \(1+O(B)\) and its difference is \(O(\Delta)\). The error numerator involving \(e_N\) is \(O(B^2)\) and its difference \(O(\Delta B_1)\) by (9) and \({\mathbb E}N^3<\infty\). Subtracting the ratios gives
\[
 R^i=m+O(\delta_i),\qquad
 (R^2-R^1)/\Delta=\operatorname{Var}(N)/f_2+O(\delta_1).
\]
Finally \(v=(R-\lambda)/(R+\lambda)\). Its two-bias quotient is
\[
 \frac{2[\lambda_1(R^2-R^1)/\Delta-R^1]}
             {(R^1+\lambda_1)(R^2+\lambda_2)}
 =-\frac{1-\operatorname{Var}(N)/f_2}{2m}+O(\delta_1)
 =-\frac{m-1}{2f_2}+O(\delta_1).
\]
This is (1). The error constants throughout are uniform over the two biases in a sufficiently small law-dependent collar, including arbitrarily small spacing.
