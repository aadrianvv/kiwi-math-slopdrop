# An infinite interpolating Blaschke product with ideal \(H^1\) model trace

Dyakonov, [*Interpolating by Functions from Model Subspaces in \(H^1\)* (2018)](https://arxiv.org/pdf/1802.06433#page=5), p. 5, predicts that the trace space \(K_B^1|_{\{a_j\}}\) is never ideal when the interpolating Blaschke product \(B\) is infinite. Here a sequence space is ideal if coordinatewise reduction of the absolute values preserves membership. The prediction is false, even for a sequence accumulating at just one boundary point (but tangentially, unlike the Stolz-cone theorem).

**Theorem.** Let
\[
      \theta_j=2^{-j},\qquad h_j=2^{-10j-10},\qquad
      a_j=(1-h_j)e^{i\theta_j}\quad(j\ge1),
\]
and \(B\) be the Blaschke product with these zeros. Then \(B\) is interpolating, and its entire trace space is
\[
             K_B^1|_{\{a_j\}}=
             \left\{w:\sum_j h_j\bigl(1+\log(1/h_j)\bigr)\,|w_j|<\infty\right\}.
\tag{1}
\]
This is an ideal sequence space. It is not asserted that every tangential zero sequence has this property.

## Separation and the local mass of Cauchy kernels

For \(i<j\), \(|\theta_i-\theta_j|\ge 2^{-i-1}\). With pseudohyperbolic separation \(\rho(a_i,a_j)\), the identity
\[
          1-\rho(a_i,a_j)^2
             =\frac{(1-|a_i|^2)(1-|a_j|^2)}{|1-\overline{a_i}a_j|^2}
\]
therefore gives \(1-\rho(a_i,a_j)^2\le16\pi^2 h_i h_j\,2^{2i}\le 2^{-9(i+j)-12}\). Here the denominator is at least \(\pi^{-2}|\theta_i-\theta_j|^2\) since \(|a_i|,|a_j|\ge1/2\). The symmetric bound yields uniform positive product separation \(\inf_j\prod_{i\ne j}\rho(a_i,a_j)>0\) (sum \(-\log\rho\) using the displayed small upper bound). By Carleson's criterion \(B\) interpolates, and \(|B'(a_j)|\asymp1/h_j\).

Write \(\kappa_j(e^{it})=(1-\overline{a_j}e^{it})^{-1}\) and let \(I_i\) be the arc \(|t-\theta_i|<r_i\), \(r_i=2^{-2i-4}\). These arcs are pairwise disjoint and avoid the point \(1\). On \(I_i\) with \(i\ne j\) we have \(|t-\theta_j|\gtrsim 2^{-\min(i,j)}\), by subtracting \(r_i\) from the separation above. Thus
\[
 \sup_j\sum_{i\ne j}\int_{I_i}|\kappa_j(e^{it})|\,dt
        \ \lesssim\ \sup_j
               \left(\sum_{i<j}2^{i}r_i+
                     2^{j}\sum_{i>j}r_i\right)<\infty .
\tag{2}
\]
On the other hand,
\[
     \int_{I_j}|\kappa_j(e^{it})|\,dt
            \asymp \int_0^{r_j}\frac{ds}{h_j+s}
            \asymp 1+\log(1/h_j),
\tag{3}
\]
because \(r_j/h_j=2^{8j+6}\). The full-circle kernel integral is comparable to the same weight; an upper bound follows by integrating \((h_j+|s|)^{-1}\) for \(|s|\le\pi\).

## Identifying the whole trace

Set \(c_j=w_j/B'(a_j)\). If \(f\in K_B^1\) realizes the trace, then \(c\in\ell^1\) by the \(H^1\) Carleson embedding and the separation bound. The residue formula for its canonical partner \(g=\overline z\,B\,\overline f\) gives
\[
                          g(z)=\sum_j\frac{\overline c_j}{1-\overline{a_j}z}.
\tag{4}
\]
Indeed conjugating its Cauchy formula gives \(\overline{g(z)}=(2\pi i)^{-1}\oint f(\zeta)/[B(\zeta)(1-\overline z\zeta)]\,d\zeta\). For finite Blaschke partial product \(B_N\) the \(j\)-th residue is \(c_j (B/B_N)(a_j)/(1-\overline z a_j)\). The finite products converge on circle arcs away from 1, the tails in the scalar coefficients have modulus at most one and tend to 1 for each fixed \(j\), and \(c\in\ell^1\). The resulting dominated limits prove (4), as in the distinct counterexample to Dyakonov's original sufficient trace conditions. The series (4) also gives the boundary values on each individual arc \(I_i\) by uniform local convergence off 1.

Since the \(I_i\) are disjoint, the triangle inequality and (2) now give
\[
 \sum_i |c_i|\int_{I_i}|\kappa_i|\,dt
     \le \int_{\bigcup_i I_i}|g|\,dt
          +\sum_j |c_j|\sum_{i\ne j}\int_{I_i}|\kappa_j|\,dt
     <\infty .
\]
By (3) this is the necessary weighted summability in (1).

Conversely if \(\sum_j |c_j|(1+\log(1/h_j))<\infty\), the analytic functions \(B(z)/(z-a_j)\), with canceled pole, belong to \(K_B^1\) and have \(H^1\) norms \(\asymp1+\log(1/h_j)\). This follows from \(|B|=1\) on the boundary and the full-circle estimate above; their canonical partners are exactly \(\kappa_j(z)=(1-\overline{a_j}z)^{-1}\). Consequently \(\sum_j c_j B(z)/(z-a_j)\) converges absolutely in \(H^1\) and belongs to the closed subspace \(K_B^1\). Evaluation at the zeros gives \(f(a_j)=B'(a_j)c_j=w_j\). This proves (1).

The ideality example is logically independent of the failure of the proposed two-condition test on a very sparse *radial* sequence. The feature used here is angular isolation: almost all of a kernel's logarithmic \(H^1\) mass can be seen in its own disjoint arc while the total contribution to the other testing arcs stays bounded.
