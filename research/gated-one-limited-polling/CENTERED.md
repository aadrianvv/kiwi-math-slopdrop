# Uniform acceleration by centering at the gated fixed point

This is an optional alternative to the scalar reconstruction in
[§5 of the polling proof](PROOF.md), in the main case
$\lambda_i>0$, $s>0$, $\rho+\lambda_2s<1$. The direct product
in (13) need not decay uniformly as $w$ approaches one. The
following centering gives geometric convergence in the number
of **substitutions** even there, with an explicit error bound
for propagating the §4 boundary approximation. The separate
first-return computation of the boundary law is unchanged.

Use the notation of the proof, with $\Theta(z)=F_2(z,0)$ and
$p=\Theta(1)$. Fix $|w|=1$. Since $\psi(z,w)$ is a PGF with
mean number of $z$ offspring $\rho_1<1$, its Lipschitz constant
in $z$ on the closed unit disc is at most $\rho_1$. Let
$z_*=z_*(w)$ be its unique fixed point there. Ordinary iteration
computes it geometrically. With $c=\lambda_2 b_1/(1-\rho_1)$,
$$
       |1-z_*|\le c|1-w|.
$$
Indeed bound $|1-\psi(z_*,w)|$ by
$\rho_1|1-z_*|+\lambda_2 b_1|1-w|$.
Write $a_*=a(z_*,w)$, $b_*=b(z_*,w)$ and
$\beta_{2*}=\beta_2(z_*,w)$. Then
$$
 |1-a_*|\le(1-D)|1-w|,\qquad
 |1-\beta_{2*}|\le\frac{\rho_2}{1-\rho_1}|1-w|.
$$
For the first bound, at the fixed point $a_*$ is the arrival
transform during $S_1+S_2+B_2$ at $(z_*,w)$, so the factor
is $(s+b_2)(\lambda_1c+\lambda_2)=1-D$.
Thus $|w-a_*|\ge D|1-w|$.

Define
$$
 L(w)=\frac{b_*(w-\beta_{2*})}{w-a_*}\quad(w\ne1),\qquad
 L(1)=1/p,\qquad L_0=\frac{1+\rho_2/(1-\rho_1)}{D}.
$$
Equation (12) at the fixed point gives
$P_*:=F_2(z_*,w)=L(w)\Theta(z_*)$, also true at $w=1$ since
$z_*(1)=1$. In particular $|L(w)|\le L_0$ and $L$ is continuous
at one by continuity of $F_2,\Theta,z_*$ and $\Theta(1)>0$.
This avoids dividing by a vanishing unknown boundary function.

## Centered sum

For any boundary approximation $f$, let $u(z)=a(z,w)/w$,
$d(z)=b(z,w)-u(z)$ and put
$$
 \begin{split}
  P_*^f&=L(w)f(z_*),\\
  J_f(z)&=(u(z)-u(z_*))P_*^f+
      d(z)f(\psi(z,w))-d(z_*)f(z_*),\\
  P_n^f(z,w)&=P_*^f+
    \sum_{k=0}^{n-1}\left(\prod_{j<k}u(z_j)\right) J_f(z_k),
 \end{split}
$$
where $z_0=z$ and $z_{k+1}=\psi(z_k,w)$.
Subtract (12) at $z_*$ from (12) at $z$. Telescoping gives
$$
 F_2(z,w)-P_n^\Theta(z,w)=
 \left(\prod_{j<n}u(z_j)\right)
   \big(F_2(z_n,w)-F_2(z_*,w)\big).
$$
The products have modulus at most one. Since
$|z_n-z_*|\le 2\rho_1^n$, the right side is bounded by
$2\bar X\rho_1^n$, uniformly for $|z|\le1, |w|=1$, with
$$
  \bar X=E X=
  \frac{\lambda_1s_1+\rho_1\lambda_1(s_2+b_2(1-p))}
       {1-\rho_1}
$$
by (5). This bound does not require finite $E Y$.

## Propagating finite boundary errors

Use $f(z)=p\,r_{m,T}v(z)/Z_{m,T}$ from §4.1 and write
$\varepsilon=\varepsilon_{m,T}$ in (11). Put
$$
 A_1=\lambda_1s_1+\rho_1\lambda_1(s_2+b_2),\quad
 B_1'=\lambda_1s_1+\rho_1\lambda_1 s_2,\quad
 C_W=\sup_{i\ge0} i/W_i,\quad
 H_W=W_0/(1-\gamma).
$$
Here $A_1,B_1'$ are Lipschitz bounds in $z$ for $a,b$ by (3),
and $C_W<\infty$ is bounded for example by
$\sum_{i\ge1}i R^{-i/2}$. By (9), $r W\le H_W$.
The error $e=f-\Theta$ satisfies
$$
 \sup |e|\le E_0:=2p\varepsilon,\qquad
 \operatorname{Lip}(e)\le E_1:=p C_W(1+H_W)\varepsilon.
$$
For the second bound subtract the normalized rows and use
$(r-r_{m,T})W\le\varepsilon$, $0\le Z-Z_{m,T}\le\varepsilon$,
both denominators at least one, and
$|z^i-v^i|\le i|z-v|$ on the unit disc.

Now $|P_*^f-P_*|\le L_0 E_0$, and
$$
 |J_f(z)-J_\Theta(z)|
 \le \big((A_1 L_0+A_1+B_1')E_0+2\rho_1 E_1\big)|z-z_*|.
$$
Indeed $\operatorname{Lip}(d)\le A_1+B_1'$, $|d|\le2$.
Summing gives the uniform error
$$
 \boxed{
 \sup_{|z|\le1,\ |w|=1}|F_2(z,w)-P_n^f(z,w)|
 \le 2\bar X\rho_1^n+L_0 E_0+
 \frac{2}{1-\rho_1}\big((A_1 L_0+A_1+B_1')E_0+2\rho_1 E_1\big).}
$$
On the circle, substituting $P_n^f,f$ in (14) costs at most
this bound plus $2 E_0$ for $F_1$. Extend both approximations
into $|w|<1$ by the ordinary Poisson integral in $w$: this
preserves the bounds because the Poisson kernel is positive of
mass one and the exact PGFs are harmonic there. The approximants
need not themselves be analytic in $w$. The resulting error order
on both closed bidiscs is
$$
           O\big(\rho_1^n+ R^{-m/2}+T^{-1/2}\big).
$$
This is an analytic truncation estimate with the fixed-point
values and integrals taken exactly; it is not a floating-point
or operation-count guarantee.

