# Inverse-dimension error at every fixed excess

This is a replacement for the compression estimates in the proportional-index notes. It proves the following bounds simultaneously, without distinguishing a single null direction. For every fixed $r\ge1$ and every compact interval $K\subset(0,1)$,
$$
 \boxed{
 \begin{aligned}
  0\le\Lambda^{(r)}(a)-\Lambda_D^{(r)}(a)&\le C_{K,r}/D
                         &&(D\ge r,\ a\in K),\\
  |M^{(r)}_{N,k}-\Lambda^{(r)}(k/N)|&\le C_{K,r}/N
                         &&(k/N\in K).
 \end{aligned}}
 \tag{1}
$$
All implicit constants below may depend on $K,r$. There is no assertion of uniformity for growing $r$. This gives an $O_{K,r}(1/\varepsilon)$ dimension bound at additive accuracy $\varepsilon$ for the limiting functional, not a polynomial-time optimization procedure or an exact optimizer classification.

## 1. Inputs

For a positive semidefinite matrix $G$ of size $m$ put
$$
 B(G)=\max_{\epsilon_i=\pm1}\epsilon^TG\epsilon,\qquad
 W_a(G)=\mathbb E_{J\sim{\rm Bern}(a)}\sqrt{\det G_{JJ}},\qquad
 F_a(G)=e^{a(m-B(G))/2}W_a(G).
$$
The empty determinant is one. Use $\Lambda_D^{(r)}$ for the largest $F_a$ on such matrices of size at most $D$ and nullity at least $r$, allowing all scales, and $\Lambda^{(r)}=\sup_D\Lambda_D^{(r)}$. For $N>r$, $1\le k\le N-r$, $M^{(r)}_{N,k}$ is the fixed-size maximum of the average principal $k$-volume with $B(G)=N$ in size $N$ at nullity at least $r$, equivalently the normalized intrinsic-volume problem of the variational note in ambient dimension $N-r$.

The only inputs from the earlier arguments are the following:
- $\Lambda^{(r)}(a)$ is bounded below on $K$ by a positive constant using the size-$r$ zero matrix. We have $F_a(G)\le1$ and $\|G-I\|_{\rm F}\ll1$ on each fixed positive superlevel, by (6) of the variational note. Indeed $W_a(G)^2\le\det((1-a)I+aG)$ and $B(G)\ge\operatorname{tr}G$.
- For $r\le D\le N/2$, $a=k/N\in K$,
$$
 \Lambda_D^{(r)}(a)-O(1/N)\le M^{(r)}_{N,k}
                     \le\Lambda^{(r)}(a)+O(1/N)
 \tag{2}
$$
by [the variational note, §§1–4](PROOF.md), [fixed-excess benchmark adjustments](EXCESS-TRANSFER.md) and [the second-difference argument](SECOND-DIFFERENCES.md). This does not use any compression result. Thus it suffices to prove the first assertion of (1).

We use an adaptive partition and strict determinant compensation. A hierarchy of partial compressions will bound the error attached to each individual kernel direction. A sign law with anisotropic longitudinal variances and a second-order off-diagonal estimate permits small kernel tails to use shorter replacement blocks.

## 2. The sign law

Let $1\le h\le r$. Let $V$ be a $q\times h$ matrix with orthonormal columns $v_\alpha$, $1\le\alpha\le h$. Write $w_i^T$ for its rows, $h_i=|w_i|$. Assume
$$
 \|v_\alpha\|_\infty\le\kappa_\alpha,\qquad
 0<\kappa_\alpha\le\kappa_*:=\max_{\alpha\le h}\kappa_\alpha
$$
with $\kappa_*$ sufficiently small depending on $r$. Thus $h_i\le\sqrt r\,\kappa_*$ and $\sum_i h_i^2=h$. Set $P=I-VV^T$ and $D_b=\operatorname{diag}(1-b_i^2)$. Given $\mu=Vx$ with $\|\mu\|_\infty\le1/4$, there is a law on signs satisfying
$$
 \mathbb E\xi=\mu,\qquad
 \operatorname{Var}(v_\alpha^T\xi)\ll_r\kappa_\alpha^2,\qquad
 \|\operatorname{off}(\operatorname{Cov}(\xi)-P D_\mu P)\|_{\rm F}
                      \ll_r\kappa_*^2 .
 \tag{3}
$$
The diagonal of the covariance is exactly $D_\mu$; $\operatorname{off}$ discards it.

### 2.1. Exact prescribed means under a narrow tilt

We first construct a sign law with any prescribed mean $b$, $\|b\|_\infty\le1/2$, the same longitudinal variances and covariance approximated off the diagonal to order $O_r(\kappa_*^2)$ in Frobenius norm by
$$
     D_b-T(D_b),\qquad T(D)=DV(V^TDV)^{-1}V^TD.
 \tag{4}
$$
Start with independent signs with means $\nu_i$, $\|\nu\|_\infty\le3/4$. Put $X=\xi-\nu$, $Y=V^T X$, $D=D_\nu$, $Q=V^TDV$ and $H_\kappa=\operatorname{diag}(\kappa_\alpha)$. The spectrum of $Q$ lies in $[7/16,1]$.

Choose a nonnegative even Schwartz function $g$ on $\mathbb R^h$ of integral one with smooth Fourier transform supported in a sufficiently small ball about zero depending only on $r$. For example square the inverse transform of a real even smooth nonzero bump of sufficiently small support and normalize. Use inversion with kernel $e^{iz\cdot y}$. Tilt the independent law by $g(H_\kappa^{-1}Y)$, writing tildes for expectations under the normalized law. The Fourier integrals, apart from a common factor $\det H_\kappa/(2\pi)^h$, have weight $\widehat g(H_\kappa z)$. Throughout its support $|\alpha_i|=|w_i^T z|\le\sum_\alpha\kappa_\alpha |z_\alpha|$ is smaller than a fixed small constant.

For $|S|\le2$ set
$$
 \psi_i=\mathbb E e^{i\alpha_i X_i},\quad
 \chi_i=\mathbb E X_i e^{i\alpha_i X_i},\qquad
 \Psi_S=\prod_{i\notin S}\psi_i .
$$
We have, on that support,
$$
 \begin{split}
 |\Psi_S|&\le e^{-c|z|^2},\\
 |\operatorname{Re}\Psi_S-e^{-z^TQz/2}|
       &\ll_r e^{-c|z|^2}\kappa_*^2(|z|^2+|z|^4+|z|^6),\\
 |\operatorname{Im}\Psi_S|&\ll_r e^{-c|z|^2}\kappa_* |z|^3,\\
 \operatorname{Re}\chi_i&=O(h_i^2 |z|^2),\qquad
 \operatorname{Im}\chi_i=D_{ii}\alpha_i+O(h_i^3 |z|^3).
 \end{split}
 \tag{5}
$$
Indeed $|\psi_i|^2=1-D_{ii}\sin^2\alpha_i$ and $\sum\alpha_i^2=|z|^2$, with omitted mass $O_r(\kappa_*^2|z|^2)$. In $\sum\log\psi_i$ the quadratic term is real and the cubic imaginary; use $\sum|\alpha_i|^3\ll_r\kappa_*|z|^3$ and $\sum\alpha_i^4\ll_r\kappa_*^2|z|^4$ for the remainder. Compare the real exponentials by interpolation, and use $|1-\cos u|\le u^2/2$ and $|\sin u|\le |u|$ for the phase. The last estimates follow by expanding sine and cosine. Also $|\chi_i|\le h_i|z|$ by subtracting one.

The normalizing integral after removal of the common factor is
$$
 \int \widehat g(H_\kappa z)\Psi_\varnothing(z)\,dz
                  =\int e^{-z^TQz/2}\,dz+O_r(\kappa_*^2)\asymp_r 1.
$$
Here $\widehat g(H_\kappa z)=1+O_r(\kappa_*^2|z|^2)$ globally by evenness and bounded second derivatives. Using instead the Schwartz function $y_\alpha^2g(y)$, whose transform remains bounded with the same support, gives $\widetilde{\mathbb E}Y_\alpha^2\ll_r\kappa_\alpha^2$. For insertions of one or two distinct centered signs replace the corresponding factors by $\chi_i$. Taking real parts in the integrals gives
$$
 |\widetilde{\mathbb E}X_i|\ll_r\kappa_* h_i,\qquad
 \widetilde{\mathbb E}X_i X_j
       =-D_{ii}D_{jj}w_i^T Q^{-1}w_j+O_r(\kappa_*^2 h_i h_j)
                         \quad(i\ne j).
$$
Specifically the leading single term is imaginary. The real part of $\chi_i\chi_j$ differs from $-D_{ii}D_{jj}\alpha_i\alpha_j$ by $O_r(\kappa_*^2 h_i h_j|z|^4)$, its imaginary part is $O_r(\kappa_* h_i h_j|z|^3)$, and (5) supplies the remaining integrable errors. The leading normalized integral is the Gaussian second moment with covariance $Q^{-1}$. Subtracting the product of the two means preserves the stated errors. Their Frobenius norm is $O_r(\kappa_*^2)$ since $\sum h_i^2=h$.

Write $e(\nu)=\widetilde{\mathbb E}\xi-\nu$. The tilted law depends continuously on $\nu$ by positivity of its normalizing integral. The map $\nu\mapsto b-e(\nu)$ takes the compact box $|\nu_i-b_i|\le C_r\kappa_* h_i$ into itself for a large enough fixed $C_r$, and this box lies in $\|\nu\|_\infty\le3/4$. Brouwer's theorem gives a fixed point with tilted mean exactly $b$. The operator norm difference $\|D_\nu-D_b\|_{\rm op}\ll_r\kappa_*^2$ changes $T(D)$ in Frobenius norm by $O_r(\kappa_*^2)$ by bounded rank and uniform inverse bounds. Finally, each directional **variance** is bounded by the corresponding second moment about the input center $v_\alpha^T\nu$, hence by $C_r\kappa_\alpha^2$ even for unequal widths. This proves (4) with the stated accuracy.

### 2.2. Repair on the transverse space

Now put $D=D_\mu$, $Q=V^TDV$, and $Z=PDVQ^{-1/2}$. Given a uniform sign vector $\eta$ in dimension $h$, use (4) conditionally with $b=\mu+Z\eta$. Every row of $Z$ has norm $O_r(h_i)$ since $PDV=DV-VQ$. Thus the means are admissible and average to $\mu$. Their longitudinal components are fixed since $V^TZ=0$. In operator norm, $D_b-D$ is $O_r(\kappa_*)$, with average $O_r(\kappa_*^2)$ since $\mathbb E_\eta D_b=D-\operatorname{diag}(ZZ^T)$. Therefore $\mathbb E_\eta T(D_b)=T(D)+O_{{\rm F},r}(\kappa_*^2)$: expand $(V^TD_bV)^{-1}$ around $Q^{-1}$ to first order with quadratic remainder, and use the operator bounds and bounded rank of all products. The diagonal term in (4) is irrelevant off the diagonal. The covariance of the conditional means is $ZZ^T$ and
$$
                  D-T(D)+ZZ^T=PDP
$$
by direct expansion. This proves (3).

## 3. A linear-size adaptive partition

Choose an integer $M$ sufficiently large, $a\in K$, and a matrix $G$ with nullity at least $r$ and
$$
                    F_a(G)\ge \Lambda^{(r)}(a)-1/M.
 \tag{6}
$$
In particular $\|G-I\|_{\rm F}\ll1$. Start with all coordinates in the tail of an orthonormal $r$-frame in $\ker G$. For its current tail submatrix $T$ diagonalize $S=T^TT$ by rotating the frame on the right. Let $\rho_1\ge\cdots\ge\rho_r$ be the tail column norms, the square roots of the eigenvalues. For $\rho_\alpha>1/M$ define the unit column $v_\alpha=T_{:,\alpha}/\rho_\alpha$ and
$$
       m_\alpha=\lfloor M\rho_\alpha^{1/4}\rfloor,\qquad
       \kappa_\alpha=c_r (M\rho_\alpha^{1/4})^{-1/2},
 \tag{7}
$$
where $c_r>0$ is a sufficiently small fixed constant. If $|(v_\alpha)_i|>\kappa_\alpha$ for some such column and row, move row $i$ to the head and repeat. Otherwise stop.

The number of moves is $O_r(M)$. Indeed consider the potential $\operatorname{tr}(S+M^{-2}I)^{1/8}$, initially bounded in terms of $r$. When a row $w^T$ is removed it decreases by at least
$$
          \tfrac18\sum_\alpha w_\alpha^2(\rho_\alpha^2+M^{-2})^{-7/8}
                   \gtrsim_r 1/M.
$$
For the first inequality, in the old eigenbasis the trace of a concave function of a symmetric matrix is at most the sum of this function on its diagonal entries, by Jensen in the new eigenbasis. Apply the scalar tangent inequality. For the second use the single triggering coordinate, $w_\alpha^2>\rho_\alpha^2\kappa_\alpha^2$ and $\rho_\alpha>1/M$.

At termination let $s$ be the number of retained columns ($\rho_\alpha>1/M$); write
$$
                G=\begin{pmatrix}A&C\\ C^T&H\end{pmatrix},\quad
                m=l+q,
$$
where $l$ is the head and $q$ the tail size. In sizes zero use empty determinants one, empty traces zero, and no sign law. Put $\rho_{r+1}=0$. We first compress using any prefix $1,\ldots,h$, $0\le h\le s$. A comparison for **every prefix**, not just the largest one, will control the error in short directions.

## 4. Compression along a prefix

For the chosen prefix put $V=(v_1,\ldots,v_h)$, $P=I_q-VV^T$, $E=V^THV$, $Y=CV$, and
$$
 R_h=H-I_q-V(E-I_h)V^T,\qquad L_h=\operatorname{tr}R_h,\qquad
 \kappa_*=\max_{\alpha\le h}\kappa_\alpha
$$
with $\kappa_*=0$ if $h=0$. Then $V^TR_hV=0$, $\|R_h\|_{\rm F}\ll1$. Let $w_i^T$ denote the rows of $V$ from now on, put $d_i=(R_h)_{ii}$, and define
$$
 \begin{split}
 \Delta_0&=\sum_i d_i w_i w_i^T,\quad \delta_0=\operatorname{tr}\Delta_0,\\
 \Delta&=V^T\operatorname{diag}(P R_h P)V
    +\sum_i d_i\left[2|w_i|^2w_i w_i^T-
                     \sum_j(w_i^T w_j)^2 w_jw_j^T\right].
 \end{split}
 \tag{8}
$$
The operator $\operatorname{diag}$ on a matrix keeps its diagonal only. We have, with $e_\alpha$ the coordinate unit vectors,
$$
 \|\Delta-\Delta_0\|_{\rm op}\ll\kappa_*^2\|R_h\|_{\rm F},\qquad
 |\Delta e_\alpha|\ll\kappa_\alpha\|R_h\|_{\rm F}.
 \tag{9}
$$
In fact $(PR_hP)_{ii}=d_i-2w_i^T(V^TR_h)_{:,i}$. The sum of the resulting error in operator norm is at most $2\sum_i |w_i|^3|(V^TR_h)_{:,i}|\ll\kappa_*^2\|R_h\|_{\rm F}$ by Cauchy–Schwarz. The square bracket has norm $O_r(\kappa_*^2|w_i|^2)$ since $\sum_j(w_i^Tw_j)^2=|w_i|^2$, so its weighted sum costs $O_r(\kappa_*^3\|R_h\|_{\rm F})$. Also $|\Delta_0 e_\alpha|\le\kappa_\alpha \|R_h\|_{\rm F}$. Use $\kappa_*^2\ll\kappa_\alpha$ by (7).

Set $S_0=(I_h+\Delta)^{-1/2}$. Let $U$ have columns the normalized indicators of disjoint blocks of sizes $m_\alpha$, in a total of $b=\sum_{\alpha\le h}m_\alpha$ coordinates. Define
$$
 G_h'=\begin{pmatrix}
 A&YS_0 U^T\\
 US_0Y^T&I_b+U(S_0 E S_0-I_h)U^T
 \end{pmatrix}.
 \tag{10}
$$
It is positive semidefinite by compression, congruence and adjoining identity; $G_0'=A$.

### 4.1. Radius and nullity

Given new signs $\tau$ in the tail put $t=U^T\tau$, $x=S_0 t$. Then $\|Vx\|_\infty\le1/4$. Indeed $\|Vt\|_\infty\le\sum_\alpha \kappa_\alpha\sqrt{m_\alpha}\le r c_r$, and $|(S_0-I)t|\ll\sum_\alpha\kappa_\alpha\sqrt{m_\alpha}\|R_h\|_{\rm F}\ll1$ by (9) and the bounded operator norm of the divided difference of $(1+t)^{-1/2}$ near zero. The rows of $V$ have norm $O_r(\kappa_*)=o(1)$.

Use (3) on the old tail with mean $Vx$, keeping any head signs fixed. The expected mixed term agrees exactly. The identity contribution is $q$, while the retained quadratic block gives $x^T(E-I_h)x$ with an error at most a constant times
$$
               U_h=\sum_{\alpha,\beta\le h}
                   \kappa_\alpha\kappa_\beta
                         |(E-I_h)_{\alpha\beta}|
 \tag{11}
$$
by Cauchy–Schwarz for the longitudinal variances. The mean term for $R_h$ is zero, and its covariance term is
$$
 \operatorname{tr}(R_h P D_{Vx}P)
      +\sum_i d_i(D_{Vx}-P D_{Vx}P)_{ii}
                   +O(\kappa_*^2\|R_h\|_{\rm F})
  =L_h+\delta_0-x^T\Delta x+O(\kappa_*^2\|R_h\|_{\rm F}).
$$
To check the equality, $(D-PDP)_{ii}=2|w_i|^2D_{ii}-\sum_j(w_i^Tw_j)^2D_{jj}$ for diagonal $D$. By $S_0(I+\Delta)S_0=I$, the quadratic terms combine to $t^T(S_0 E S_0-I)t$. Thus
$$
 B(G_h')\le B(G)-q+b-L_h-\delta_0+
             O(U_h+\kappa_*^2\|R_h\|_{\rm F}).
 \tag{12}
$$
When $h=0$ simply average independent tail signs, yielding the same inequality.

We also have
$$
                      F_a(G_h')\le \Lambda^{(r)}(a)+C\rho_{h+1}.
 \tag{13}
$$
If $\rho_{h+1}>1/2$ this follows from $F_a\le1$. Otherwise each retained frame column gives a kernel vector in (10), keeping its head and sending the old tail $Vu$ to $US_0^{-1}u$. These $h$ kernel vectors are independent. The other $r-h$ frame columns have mutually orthogonal heads, orthogonal to all retained heads, since the original tail parts were orthogonal. Their normalized heads form an orthonormal system perpendicular to the displayed kernel vectors, with energy $O(\rho_{h+1}^2)$ on all unit combinations. Indeed the corresponding old tail has norm at most $\rho_{h+1}/\sqrt{1-\rho_{h+1}^2}$, and the original kernel equation equates head and tail energy. By min-max at least $r$ eigenvalues are $O(\rho_{h+1}^2)$.

Dropping those eigenvalues to zero costs $O(\rho_{h+1})$ in the score. To check this for a single drop $\lambda$ from a matrix $D$ of size $n$ to $D'\preceq D$, monotonicity of principal determinants, Jensen and the expected determinant identity give
$$
 (W_a(D)-W_a(D'))^2
  \le\det((1-a)I+aD)-\det((1-a)I+aD')
  \le C\lambda e^{a(\operatorname{tr}D-n)}.
$$
Expand the changed factor and bound the remaining factors by exponentials. Since $B(D')\le B(D)$ and $B(D)\ge\operatorname{tr}D$, the loss in $F_a$ is at most $C\sqrt\lambda$. This proves (13) and gives an actual correction to nullity at least $r$ for the final prefix.

### 4.2. Conditional determinants and strict compensation

Draw a Bernoulli head set $J$ tilted by $\sqrt{\det A_{JJ}}/W_a(A)$, calling its law $\sigma$. Singular head sets contribute zero together with all their extensions, by positive semidefiniteness. Put
$$
  T_J=C_{J,:}^T A_{JJ}^{-1} C_{J,:},\qquad
  Q_J=V^T(H-T_J)V,\qquad D_J=(1-a)I_h+aQ_J,\qquad
  f_J=\det D_J,
$$
with $T_\varnothing=0$. We have $0\preceq T_J\preceq H$ and uniformly $c\le f_J\le C$. Denote by $\nu$ the law $\sigma$ tilted further by $\sqrt{f_J}/\mathbb E_\sigma\sqrt{f_J}$, so its density relative to $\sigma$ is bounded above and below. If $h<s$ write $\eta_J=v_{h+1}^T T_J v_{h+1}$; otherwise take $\eta_J=0$.

We claim
$$
 W_a(G)\le
    W_a(A)\mathbb E_\sigma\sqrt{f_J}\,
       \exp\!\left(\frac{aL_h}{2}-
           c\left[\|R_h\|_{\rm F}^2+\mathbb E_\sigma\eta_J\right]\right).
 \tag{14}
$$
Conditionally on $J$, the original expected determinant divided by $\det A_{JJ}$ is precisely $\det((1-a)I_q+a(H-T_J))$ by taking the head Schur complement and expanding in principal minors. In the range of $V$ and its orthogonal complement the first diagonal block is $D_J$. The complementary diagonal block has log determinant at most $a L_h-a\operatorname{tr}(P T_J P)\le aL_h-a\eta_J$. Fischer's determinant inequality gives the first upper bound $f_J e^{aL_h-a\eta_J}$.

For the second upper bound set $B_0=(1-a)I_q+aH$, $E_0=(1-a)I_h+aE$. We have
$$
               \det B_0\le\det E_0\,e^{aL_h-c\|R_h\|_{\rm F}^2}.
$$
In this splitting write the diagonal blocks of $R_h$ as $0,F$ and the lower mixed block as $Z$. The spectra of $B_0$ and its compressions lie in a fixed compact subset of $(0,\infty)$. The block $I+aF$ contributes log determinant at most $a\operatorname{tr}F-c\|F\|_{\rm F}^2$ by scalar strict concavity of log. The Schur factor relative to $\det E_0$ is
$$
 \det(I_h-a^2 E_0^{-1/2} Z^T(I+aF)^{-1} Z E_0^{-1/2})
                         \le e^{-c\|Z\|_{\rm F}^2}.
$$
This proves the last bound since $\operatorname{tr}F=L_h$ and $\|R_h\|_{\rm F}^2=\|F\|_{\rm F}^2+2\|Z\|_{\rm F}^2$. Further $B_0^{-1}\succeq V E_0^{-1}V^T$ by projecting onto the range of $B_0^{1/2}V$. Hence
$$
 \frac{\det(B_0-a T_J)}{\det B_0}
 =\det(I_q-a T_J^{1/2}B_0^{-1}T_J^{1/2})
 \le\det(I_h-a E_0^{-1/2}V^TT_J V E_0^{-1/2})
 = f_J/\det E_0,
$$
by positivity and $\det(I+AB)=\det(I+BA)$. This gives a second upper bound $f_J e^{aL_h-c\|R_h\|_{\rm F}^2}$. Take their geometric mean, then apply Jensen to go from expected determinants to expected volumes. Averaging the square root over $J$ gives (14), since $0\le\eta_J\le C$, $\mathbb E_\nu e^{-c\eta_J}\le 1-c'\mathbb E_\sigma\eta_J$ for some uniform $c'>0$.

### 4.3. New determinants

Define $\widetilde Q_J=S_0 Q_J S_0$. Given selected proportions $p_\alpha$ in the new blocks, the conditional determinant with head $J$, divided by $\det A_{JJ}$, is the multiaffine polynomial
$$
 \phi_J(p)=\det\big(I-\operatorname{diag}(p)+
          \operatorname{diag}(\sqrt p)\widetilde Q_J
                                  \operatorname{diag}(\sqrt p)\big).
$$
Indeed, after taking the head Schur complement rotate the retained indicators within their selected blocks to single axes of lengths $\sqrt{p_\alpha}$, adding an inert identity coordinate for empty blocks. Expansion on the diagonal $1-p_\alpha$ gives multiaffinity, with the nonnegative principal determinants of $\widetilde Q_J$ as corner values.

With $p_\alpha$ independent $\operatorname{Bin}(m_\alpha,a)/m_\alpha$, $\mathbb E\phi_J(p)=\phi_J(a\mathbf1)\ge (1-a)^h$. For each $\alpha$ the derivative of the polynomial in $p_\alpha$ is bounded on the cube by $C|(\widetilde Q_J-I)e_\alpha|$: at corners of the other coordinates it is a difference of two principal determinants, zero if that column is the corresponding identity column. Expanding along the column bounds the difference by the stated norm because entries and sizes are bounded. Multiaffinity extends the bound to the cube. Consequently for $X=\phi_J(p)/\phi_J(a\mathbf1)$,
$$
   2(1-\mathbb E\sqrt X)\le\operatorname{Var}X
             \ll\sum_{\alpha\le h}\kappa_\alpha^2
                              |(\widetilde Q_J-I)e_\alpha|^2 ,
 \tag{15}
$$
using the coordinatewise bounds, $m_\alpha^{-1}\ll_r\kappa_\alpha^2$ and Cauchy–Schwarz in bounded dimension.

The value at the mean has the uniform expansion
$$
 \sqrt{\frac{\phi_J(a\mathbf1)}{f_J}}
    =1-\frac a2\operatorname{tr}(\Delta Q_J D_J^{-1})
                                      +O(\|\Delta\|_{\rm op}^2).
$$
Indeed use $\phi_J(a\mathbf1)=\det(I+\Delta)^{-1}\det(D_J+(1-a)\Delta)$ and expand the logarithms with the spectrum of $D_J$ uniformly bounded away from zero. Set
$$
            B_\alpha^*=\mathbb E_\sigma |(Q_J-I)e_\alpha|^2.
$$
The deviation of the linear trace from $\operatorname{tr}\Delta$ has $\nu$-expected absolute value at most
$$
             C\|R_h\|_{\rm F}\sum_{\alpha\le h}
                             \kappa_\alpha\sqrt{B_\alpha^*}
$$
by (9), Cauchy–Schwarz and $Q_J D_J^{-1}-I=(1-a)D_J^{-1}(Q_J-I)$. Also $\|\widetilde Q_J-Q_J\|_{\rm op}\ll\|\Delta\|_{\rm op}$. Averaging (15) and the expansion, then taking the log, gives
$$
 \log\frac{W_a(G_h')}{W_a(A)\mathbb E_\sigma\sqrt{f_J}}
 \ge -\tfrac a2\operatorname{tr}\Delta-
 C\left(\|\Delta\|_{\rm op}^2+
   \|R_h\|_{\rm F}\sum_{\alpha\le h}\kappa_\alpha\sqrt{B_\alpha^*}
          +\sum_{\alpha\le h}\kappa_\alpha^2 B_\alpha^*\right).
 \tag{16}
$$
The squared linear term from the logarithm is absorbed in the displayed error, since all perturbations tend uniformly to zero.

## 5. The prefix argument

Combining (12), (14) and (16), the terms in $L_h$ cancel, and the first-order diagonal terms leave $\tfrac a2(\delta_0-\operatorname{tr}\Delta)$, bounded in absolute value by $C\kappa_*^2\|R_h\|_{\rm F}$ by (9). Complete squares to absorb this error and the mixed term of (16) into a small fraction of $\|R_h\|_{\rm F}^2$, using $(\sum\kappa_\alpha\sqrt{B_\alpha^*})^2\le r\sum\kappa_\alpha^2 B_\alpha^*$. Absorb $\|\Delta\|_{\rm op}^2\ll\kappa_*^2\|R_h\|_{\rm F}^2$ as well. This yields
$$
 \log\frac{F_a(G_h')}{F_a(G)}
  \ge c\left(\|R_h\|_{\rm F}^2+\mathbb E_\sigma\eta_J\right)-
       C\left(\kappa_*^4+U_h+
                          \sum_{\alpha\le h}\kappa_\alpha^2 B_\alpha^*\right).
 \tag{17}
$$
All bounds apply to every prefix of the **same** frame. In particular the head law $\sigma$ and $T_J$ do not change.

First bound the last parentheses by $O(\kappa_*^2)$ using bounded operator norms. From (6), (13), (17) and the positive benchmark, for $h<s$,
$$
 \|R_h\|_{\rm F}^2+\mathbb E_\sigma v_{h+1}^T T_J v_{h+1}
                 \ll \rho_{h+1}+\kappa_*^2+1/M.
$$
Take $h=\alpha-1$. Since $R_{\alpha-1}v_\alpha=(H-I)v_\alpha$ and the widths are nondecreasing, for every retained direction we obtain
$$
     |(H-I)v_\alpha|^2+\mathbb E_\sigma v_\alpha^T T_J v_\alpha
                              \ll \rho_\alpha^{3/4}.
 \tag{18}
$$
Here $\kappa_\alpha^2=c_r^2/(M\rho_\alpha^{1/4})\le c_r^2\rho_\alpha^{3/4}$.

Now take $h=s$. By (18) we have $B_\alpha^*\ll\rho_\alpha^{3/4}$, using $|T_J v_\alpha|^2\le\|T_J\|_{\rm op}v_\alpha^T T_J v_\alpha$. Further each term of (11) with $\alpha\le\beta$ satisfies
$$
 \kappa_\alpha\kappa_\beta |(E-I_s)_{\alpha\beta}|
  \le\kappa_\beta^2 |(H-I)v_\beta|
                 \ll M^{-1}\rho_\beta^{1/8}\le M^{-1}.
$$
Thus $U_s+\sum_{\alpha\le s}\kappa_\alpha^2 B_\alpha^*\ll1/M$, and $\kappa_*^4\ll M^{-3/2}$. Equation (17) shows that $F_a(G_s')\ge F_a(G)-O(1/M)$. As $\rho_{s+1}\le1/M$, the correction in §4.1 restores all $r$ kernel directions with at most another $O(1/M)$ loss.

The result has size at most $C_r M$ by §3 and $b\le rM$, independently of the original size. Apply the argument to (6) with $M=\lfloor D/C_r\rfloor$, enlarging the constants for bounded $D$. This proves the first assertion of (1), and (2) with $D=\lfloor N/2\rfloor$ proves the second. $\square$
