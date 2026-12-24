# The local Crouzeix jump at a repeated normal eigenvalue is not the nilpotent capacity

## 1. Exact question and theorem

Write $\psi(A)=\sup_{|p|\le1\text{ on }W(A)}\|p(A)\|$ for the polynomial Crouzeix ratio. [Malman–Mashreghi–O'Loughlin–Ransford, *On the Crouzeix ratio for \(N\times N\) matrices*, arXiv:2409.14127v1 (21 September 2024)](https://arxiv.org/pdf/2409.14127#page=9), §4(2), suggests identifying the local $\limsup$ at $A_0=\operatorname{diag}(1,0,0)$ with the logarithmic capacity of the compactum $K$ obtained by inverting the complement of the half-stadium
$$
 \Omega=\mathbb D+[0,\infty)
        =\mathbb D\cup\{\operatorname{Re}z>0,\ |\operatorname{Im}z|<1\}.
$$
More precisely, $\widehat{\mathbb C}\setminus K$ is the image of $\Omega$ under $z\mapsto1/z$, including infinity. Their Proposition 2.3 had already proved a jump of at least $\pi/2$ along a small $2\times2$ nilpotent block, and Theorem 3.1 gives local upper bound $2$. The literal printed capacity has a factor-of-two issue: $c(K)\le1$ because $\Omega$ contains the unit disk. We prove that **even twice the printed capacity, the exact limit on their nilpotent path, is strictly too small**.

Let $\phi:\Omega\to\mathbb D$ be the normalized conformal map with $\phi(0)=0$ and
$$
 \phi(w)=a w+b w^2+c w^3+O(w^4),\qquad a>0.
$$
The coefficients are real because $\Omega$ is conjugation-symmetric. The exterior conformal map $1/\phi(1/z)$ has leading term $z/a$ at infinity, so $a=c(K)$. We prove
$$
 \boxed{\quad
  \frac{\pi}{2}<2c(K)=\lim_{\epsilon\downarrow0}
      \psi\!\left(\operatorname{diag}(1,\epsilon T_0)\right)
   <\limsup_{A\to A_0}\psi(A)<2,\qquad
  T_0=\begin{pmatrix}0&2\\0&0\end{pmatrix}.
 \quad} \tag{1}
$$
We also give an exact two-real-parameter conformal variational formula for the middle $\limsup$, including existence of an elliptic (not circular) maximizing blow-up. No closed numeric value is claimed. The [general numerical-range inequality with sharp constant two](https://arxiv.org/abs/2608.03841), proved in 2026, is a distinct result and gives no equality or strictness assertion for this local blow-up. Targeted searches on the four authors, exact opening, half-stadium capacity, and subsequent Crouzeix work found no correction or solution of the local claim. We use [Crouzeix, *Bounds for analytical functions of matrices*, IEOT 48 (2004), Corollary 2.4 and Theorem 2.5](https://doi.org/10.1007/s00020-002-1188-6) only for the classical 2-by-2 relative formula and strict nondisk bound in §4.

## 2. The nilpotent path and the sign of \(b\)

For $R>1$ let $U_R=\operatorname{int}\operatorname{conv}(\overline{\mathbb D}\cup\{R\})$ and $a_R$ be the normalized Riemann derivative at zero. The domains increase to $\Omega$: every neighborhood strictly inside $\mathbb D$ or its finite rightward translate eventually belongs to $U_R$ (mix a small disk in $\mathbb D$ with $R$ using weight $s/R$ for the translate by $s$). By Schwarz lemma and normal families, $a_R\downarrow a$. Strict domain monotonicity applied to $\mathbb D\subsetneq\Omega\subsetneq\{|\operatorname{Im} z|<1\}$ gives $\pi/4<a<1$, using $\tanh(\pi z/4)$ for the strip.

For $f:U_R\to\overline{\mathbb D}$ holomorphic and $x=|f(0)|$, Schwarz–Pick gives $|f'(0)|\le a_R(1-x^2)$. The norm of $f(T_0)$ is $(\sqrt{4x^2+y^2}+y)/2$ with $y=2|f'(0)|$. This is at most $2a_R$ because $2a_R>1$ and $y\le2a_R(1-x^2)\le2a_R-x^2/(2a_R)$. The Riemann map, with $f(0)=0$, attains the bound. Thus at $R=1/\epsilon$ the full three-by-three ratio is exactly $2a_R$: the scalar coordinate contributes at most $1$, and the scaled numerical range is $\overline U_R$. For the lower bound one can dilate the argument of the Riemann map by $r<1$, obtaining a holomorphic function bounded by one on $\overline U_R$ and defined in a neighborhood. Polynomial approximation on this convex compactum and $r\uparrow1$ give the asserted lower bound. The same inward-dilation argument applies whenever we use an $H^\infty$ function below: uniform approximation on the numerical range gives convergence of the values and of any derivatives at the interior eigenvalues. Scalar boundary eigenvalues require only the value.

We have $b<0$, by a direct infinitesimal Schwarz–Pick argument. The right translation maps of $\Omega$ are conjugated to holomorphic self-maps $F_h(z)=\phi(\phi^{-1}(z)+h)$ of $\mathbb D$, for $h\ge0$, with generator $G(z)=\phi'(\phi^{-1}(z))$, $G(0)=a$ and $G'(0)=2b/a$. Since $F_h(0)$ is real, Schwarz–Pick at $0,z$ gives
$$
 \left|\frac{F_h(z)-F_h(0)}{1-F_h(0)F_h(z)}\right|\le |z|.
$$
Expanding at $h=0+$ yields $\operatorname{Re}[(G(z)-a+a z^2)/z]\le0$. This holomorphic expression extends at zero with real value $2b/a$. If that value were zero, the maximum principle would give $G(z)=a(1-z^2)$. Its translation flow is the disk automorphism $z\mapsto (z+\tanh(ah))/(1+z\tanh(ah))$, by the ODE and uniqueness, contradicting $\Omega+h\subsetneq\Omega$ for $h>0$. Hence $b<0$.

## 3. A strictly better elliptic perturbation

For $0<t<1$ let $E_t=W(T_t)$ for $T_t=\begin{pmatrix}0&2\\2t&0\end{pmatrix}$. This is the closed ellipse with horizontal and vertical semiaxes $1+t,1-t$ (also follows immediately from the real and imaginary parts of the Rayleigh quotient). The eigenvalues are $\pm2\sqrt t$, and $\|T_t\|=2$. Set $V_t=\mathring E_t+[0,\infty)$. For $z\in V_t$ both roots $w_1,w_2$ of
$$
 w+t/w=z \tag{2}
$$
belong to $\Omega$. Indeed, the image of $|w|=1$ is $\partial E_t$, and for $z\in\mathring E_t$ both roots have modulus less than one by connectedness and checking $z=0$. For $z\in V_t\setminus\mathring E_t$ one has $\Re z>0$, $|\Im z|<1-t$, and the larger root $w$ in modulus has $|w|\ge1$. The latter also follows by writing the image of a circle of radius $r\in[\sqrt t,1)$ as a strictly smaller ellipse of semiaxes $r+t/r,r-t/r$. For the larger root, $\Re z=(1+t/|w|^2)\Re w$ and $\Im z=(1-t/|w|^2)\Im w$. Thus $\Re w>0$ and $|\Im w|<1$; the other root has modulus $\le t$.

Define the holomorphic function with removable singularity at zero
$$
 h(w)=\frac{a^2}{\phi(w)}-\frac{a}{w}-a^2\phi(w)^3,
 \qquad h(0)=-b,\qquad h'(0)=b^2/a-c,
$$
and on $V_t$ put
$$
 Z_t(z)=\phi(w_1)+\phi(w_2)+t\bigl(h(w_1)+h(w_2)-h(0)\bigr).
$$
Symmetry in the roots gives a globally well-defined holomorphic function; the two branch points are removable by local boundedness. Uniformly on $V_t$ as $t\downarrow0$,
$$
 |Z_t(z)|\le 1+O(t^2). \tag{3}
$$
To see this, if the larger root $w$ satisfies $|w|\ge1/2$, then the other root is $t/w$ and uniform Taylor expansion at zero gives
$$
 Z_t(z)=\phi(w)+ta^2\bigl(\phi(w)^{-1}-\phi(w)^3\bigr)+O(t^2).
$$
Here $\eta\le|\phi(w)|<1$ for a fixed $\eta>0$, by continuity of $\phi^{-1}$ at zero. The function $\zeta+ta^2(\zeta^{-1}-\zeta^3)$ is strictly below one in modulus on $|\zeta|=\eta$ for small $t$; on $|\zeta|=1$ its squared modulus is at most $1+4a^4t^2$, since the correction after division by $\zeta$ is purely imaginary. Apply the maximum principle on the annulus. If the larger root instead has modulus at most $1/2$, its $\phi$-value is uniformly below one and the smaller root has modulus at most $\sqrt t$, so the remaining terms are uniformly $O(\sqrt t)$ and (3) holds there as well.

Fix $C_0$ so $f_t=Z_t/(1+C_0t^2)$ maps $V_t$ into the closed unit disk. Put $s=\sqrt t$. At the foci the roots in (2) coincide, and Taylor expansion gives
$$
 f_t(\pm2s)=\pm2as+b s^2\pm (2b^2/a)s^3+O(s^4).
$$
The two values are real. A real disk automorphism sends them to $\pm u_t$, where
$$
 u_t=\tanh\left(\frac{\operatorname{arctanh}f_t(2s)
                       -\operatorname{arctanh}f_t(-2s)}2\right)
     =2as+(2b^2/a)s^3+O(s^5).
$$
For the error, all expansions before taking the difference have analytic parity in $\pm s$ (the common denominator $1+C_0s^4$ is even), and the cubic from $\operatorname{arctanh}$ cancels the cubic from $\tanh$. For the resulting bounded holomorphic $g_t$, interpolation on the two distinct eigenvalues gives $g_t(T_t)=u_t T_t/(2s)$. Therefore
$$
 \|g_t(T_t)\|=2a+(2b^2/a)t+O(t^2)>2a
$$
for every sufficiently small fixed $t>0$. The scaled numerical range of $\operatorname{diag}(1,\epsilon T_t)$ lies in $\overline V_t$ because it is the convex hull of $E_t$ and $1/\epsilon$, with $0\in E_t$. Inward dilation of $g_t$ and polynomial approximation as in §2 transfer this strict lower bound to these matrices, uniformly for $\epsilon>0$. This proves the strict middle inequality in (1) and refutes the capacity guess independently of its literal factor of two.

## 4. All possible local blow-ups and the strict upper bound

For a nonnormal $2\times2$ matrix $T$ with trace zero and norm $2$, let $V(T)=\operatorname{int}W(T)+[0,\infty)$, and $\psi_{V(T)}(T)$ be the norm supremum over holomorphic functions bounded by one on $V(T)$. The eigenvalues of such $T$ lie inside $W(T)$ (the elliptical range theorem). The exact formula is
$$
 \limsup_{A\to A_0}\psi(A)
 =\max_{\substack{T\text{ nonnormal}\\\operatorname{tr}T=0,\ \|T\|=2}}
      \psi_{V(T)}(T). \tag{4}
$$
The lower bound is the same direct sum $\operatorname{diag}(1,\epsilon T)$ and inward dilation just used. For the upper bound take $A_n\to A_0$. The Riesz projections near eigenvalues $1$ and $0$ converge to the two orthogonal coordinate projections of $A_0$. Choose isometries from the original one- and two-dimensional coordinate spaces onto the two invariant subspaces of $A_n$, converging to the original inclusions. (For example polar-normalize the restricted Riesz projections.) Concatenation gives an invertible similarity $S_n\to I$ to blocks $\mu_n\to1$ and $L_n\to0$. Since the block bases were individually isometric, $W(A_n)\supset\operatorname{conv}(\{\mu_n\}\cup W(L_n))$ although $S_n$ need not be unitary.

Write $d_n=\operatorname{tr}L_n/2$, $r_n=\|L_n-d_n I\|/2$, and for $r_n>0$ write $T_n=\overline{\omega_n}(L_n-d_n I)/r_n$ with $\omega_n=(\mu_n-d_n)/|\mu_n-d_n|$. The scaled domain contains $K_n=\operatorname{conv}(W(T_n)\cup\{|\mu_n-d_n|/r_n\})$, with the positive endpoint tending to infinity. Scalar blocks $r_n=0$ contribute at most $1$. Pass to $T_n\to T$ on the compact trace-zero norm-two set. If $T$ is normal its eigenvalues are distinct, and the eigenbasis of $T_n$ can be chosen asymptotically orthonormal by convergence of the Riesz projections. Hence the scaled-block norm is at most $1+o(1)$ for any admissible polynomial in that case.

If $T$ is nonnormal, each compact subset of $V(T)$ is eventually inside $\operatorname{int}K_n$. In fact $W(T_n)\to W(T)$ in Hausdorff distance, so any small closed ball strictly inside $W(T)$ persists after slightly shrinking; to translate it by $s\ge0$ mix with the positive endpoint using weight $s r_n/|\mu_n-d_n|$, then cover the compact set by finitely many resulting balls. For near-optimal polynomials for $A_n$, the rescaled polynomials on $K_n$ have a subsequence converging locally uniformly on $V(T)$ to a holomorphic $f$ of modulus at most one, by Montel. Their evaluations at $T_n$ converge to $f(T)$ via contours around the eigenvalues strictly inside $V(T)$. The scalar block contributes at most $1$, and the similarity loss tends to one. This proves the upper bound in (4).

The objective on this normalized set is upper semicontinuous if defined to be $1$ at normal $T$: the same compact-ball and Montel argument works for $V(T_n)$ near nonnormal $T$, and the asymptotically orthonormal eigenbasis proof works near normal $T$. It thus attains its maximum. Every nonnormal $T$ with nondisk numerical range has $\psi_{V(T)}(T)\le\psi(T)<2$ by Crouzeix's two-by-two theorem (in its formula (2.7) the alternating exponent sum is strictly positive). The disk case is unitarily equivalent to $T_0$, with value $2a<2$ by Schwarz–Pick as in §2. The maximizer is nonnormal and not circular by §3, and (1) follows.

For an explicit two-parameter form of (4) write $T=e^{i\theta}T_t$, $t\in[0,1]$: the two singular values are $2,2t$, and the trace and determinant then fix its Schur form up to unitary similarity. For $0<t<1$, let $\rho$ be the pseudohyperbolic distance of the foci $\pm2\sqrt t\,e^{i\theta}$ after mapping $V(T)$ conformally to the disk, and set $u=\rho/(1+\sqrt{1-\rho^2})$. Its ratio is $\max(1,u/\sqrt t)$: choose a disk automorphism making the two images $\pm u$ and apply Crouzeix's Corollary 2.4, where the denominator factor becomes $1/u$. The endpoints $t=0,1$ have respectively the values $2a,1$. Thus the maximum is over a compact ellipse-parameter family and attained away from both endpoints.
