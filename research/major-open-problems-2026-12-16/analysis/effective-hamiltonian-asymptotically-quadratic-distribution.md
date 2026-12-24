# A lower-order radial power restores value-law recovery for asymptotically quadratic kinetics

Research draft, 17 December 2026. Independent proof check passed; external review and priority confirmation pending. Companion to [the pure-power value-law proof](effective-hamiltonian-nonquadratic-distribution.md).

**Theorem.** Fix \(a>0\), \(1\le s<2\), and a flat torus \(\mathbb T_\Gamma\), with normalized Haar measure. For every real smooth periodic \(V\), the effective Hamiltonian associated with
\[
 H(p,x)=|p|^2/2+a|p|^s/s+V(x)
\]
determines the value distribution of \(V\). For \(d\ge2\) its high-momentum data on the rays of a positive-measure angular subset of one generic great circle already suffice. The amplitude \(a\) can be arbitrarily small, but no conclusion is drawn at \(a=0\).

## 1. Real weighted coefficients and their angular continuation

Put \(\sigma=2-s\in(0,1]\), \(\epsilon=R^{-2}\), \(\delta=R^{-\sigma}\), and \(h_\delta(t)=t/2+(a/s)\delta t^{s/2}\). At \(p=RQ\) for a unit vector \(Q\), the cell equation, after dividing by \(R^2\) and scaling the test corrector by \(R\), has operator \(h_\delta(|Q+D\omega|^2)+\epsilon V\). First treat \(\epsilon,\delta\) as independent parameters. At fixed Diophantine \(Q\) as in the pure-power note, construct recursively
\[
 \begin{aligned}
 F_1&=V,\\
 F_j&=[\epsilon^j]h_\delta\!\left(
   \left|Q+\sum_{i<j}\epsilon^i Dh_i\right|^2\right)\quad(j\ge2),\\
 b_j(\delta,Q)&=\langle F_j\rangle,\qquad
 (1+a\delta)Q\cdot Dh_j=b_j-F_j,\qquad \langle h_j\rangle=0 .
 \end{aligned}
 \tag{1}
\]
Indeed \(2h_\delta'(1)=1+a\delta\). On a fixed small complex disk of \(\delta\) this factor is bounded away from zero. Each of the finitely many correctors in a finite-order test is analytic in \(\delta\) with uniform \(C^k\) bounds for every fixed \(k\) on any smaller disk, as follows inductively by the finite Taylor products and the Diophantine Fourier multiplier. For real \(\delta\) near zero the smooth test comparison (both bounds of (1) in the companion) gives, at the actual pair \(\epsilon,\delta\),
\[
 R^{-2}\alpha_V(RQ)-h_\delta(1)
   = \sum_{j=1}^N b_j(\delta,Q)\epsilon^j
        +O_{Q,V,N}(\epsilon^{N+1}).
 \tag{2}
\]
The remainder is uniform for small real \(\delta\): the gradients of the finite test are uniformly bounded and the real argument of \(h_\delta\) stays in a fixed neighborhood of \(1\). For any desired total weight \(P\), choose \(N\) with \(2(N+1)>P\). For \(j\) with \(2j\le P\), Taylor expand \(b_j\) through index \(L_j=\lfloor(P-2j)/\sigma\rfloor\) in \(\delta\). The \(j\)-th resulting error is \(O(R^{-2j-\sigma(L_j+1)})=o(R^{-P})\). Terms with \(2j>P\) can be discarded as well. Consequently the real data determine the **combined**, not necessarily individually separable, coefficients
\[
 C_w(Q)=\sum_{\substack{j\ge1,\ell\ge0\\2j+\sigma\ell=w}}
                       b_{j,\ell}(Q),\qquad
 b_{j,\ell}(Q)=[\delta^\ell]b_j(\delta,Q)
 \tag{3}
\]
at each weight \(w\). The admissible weights are locally finite, so coefficients are read by successive subtraction and rescaling along that ray.

For each complex momentum angle \(z\) with \(|z|<1\), use the pure-power note's \(K(z)=u+iv+z(u-iv)\) and \(Dh_j=\sqrt z\,G_j\), where \(u\) is real unit Diophantine and \(v\) a real orthogonal unit vector. The continuation of (1) simply replaces
\[
 \left|Q+\sum_{i<j}\epsilon^i Dh_i\right|^2
 \quad\text{by}\quad
 1+\sum_{i<j}\epsilon^i K(z)\cdot G_i+
     z\sum_{i,l<j}\epsilon^{i+l}G_i\cdot G_l ,
\]
and the nonzero Fourier coefficient of \(G_j\) is
\[
 -\frac{2k(F_j)_k}{(1+a\delta)\,(K(z)\cdot k)} .
\]
The convergence and boundary induction of the companion applies uniformly on smaller \(\delta\)-disks: the additional denominator is bounded away from zero, and each \(F_j\) uses only finitely many Taylor coefficients of \(h_\delta\) at \(1\), polynomial in \(\delta\). On compact angular disks, or in a nontangential cone at any Diophantine real angle, the same polynomial-in-\(|k|\) bound applies to \(1/(K(z)\cdot k)\). Thus the normally convergent differentiated Fourier series and its angular limits are uniform on each fixed smaller \(\delta\)-disk. Cauchy's integral formula in \(\delta\) implies the same angular conclusion for \(b_{j,\ell}(z)\). The finite sum \(C_w(z)\) in (3) is holomorphic in the disk with the real coefficients (3) as its nontangential limits at almost every angle. By Luzin–Privalov uniqueness, the data determine \(C_w(0)\) for every \(w\).

## 2. Extracting every moment, even at coincident weights

Below all angular expressions are evaluated at \(z=0\). Let \(B(\epsilon,\delta)=\sum_{j\ge1}b_j(\delta,0)\epsilon^j\). For \(y\) small let \(\Phi_\delta(y)\) be the analytic inverse branch defined by
\[
 h_\delta(\Phi_\delta(y))=h_\delta(1)+y,\qquad \Phi_\delta(0)=1 .
\]
It exists analytically jointly in \(y,\delta\) near zero. At \(z=0\) the gradient–gradient products vanish, while the linear term \(K(0)\cdot\sum_jG_j(0)\epsilon^j\) has zero spatial mean. The exact formal cell equation consequently gives
\[
 \left\langle\Phi_\delta\big(B(\epsilon,\delta)-\epsilon V\big)\right\rangle=1 .
 \tag{4}
\]
The formal series here require no analytic convergence in \(\epsilon\). Put \(\mu=\langle V\rangle\). Since \(\Phi_0(y)=1+2y\), (4) implies \(B(\epsilon,0)=\epsilon\mu\). At fixed \(y\), differentiating the defining inverse gives
\[
 \left.\partial_\delta\Phi_\delta(y)\right|_{\delta=0}
     =\frac{2a}{s}\big(1-(1+2y)^{s/2}\big).
\]
Differentiate (4) to obtain the key identity
\[
 \left.\partial_\delta B(\epsilon,\delta)\right|_{\delta=0}
   =\frac{a}{s}\left(\left\langle
        (1+2\epsilon(\mu-V))^{s/2}\right\rangle-1\right).
 \tag{5}
\]
Every \([\epsilon^j]\) coefficient for \(j\ge2\) is a nonzero constant times \(\langle(\mu-V)^j\rangle\).

To use (5), first \(C_2(0)=\mu\). For \(j\ge2\) inspect \(C_{2j+\sigma}(0)\). Since \(\sigma\le1<2\), all representations \(2j'+\sigma\ell'=2j+\sigma\) have \(j'\le j\); if \(j'=j\), then \(\ell'=1\). Every other representation has \(j'<j\), and its coefficient \(b_{j',\ell'}(0)\) can be calculated **from moments of degree at most \(j'\)**. In fact, comparing \([\epsilon^{j'}]\) in (4) gives \(b_{j'}(\delta,0)\) recursively in the lower \(b_i\) and moments up to \(j'\), since its own prefactor is \(\Phi_\delta'(0)\ne0\). This holds as a formal series in \(\delta\) as well. After subtracting these lower-degree terms from the known grouped coefficient, what remains is \(b_{j,1}(0)\), which gives the centered \(j\)-th moment by (5). Induction recovers all moments, hence the law by compact support. This argument handles rational and irrational \(\sigma\) uniformly.

In dimension one the positive high-energy branch \(p(c)\) is obtained by integrating the positive exact slope of the cell equation. At \(c=R^2/2+aR^s/s\), this gives \(p(c)/R=\langle\Phi_\delta(-\epsilon V)^{1/2}\rangle\). In its expansion the weight \(2j\) includes the term \([\epsilon^j]\langle(1-2\epsilon V)^{1/2}\rangle\) from \(\delta=0\). Any weight collision has smaller \(\epsilon\)-degree, and depends only on the already recovered lower moments. Hence all moments are recovered in dimension one too (also by the one-dimensional inverse theorem of Luo–Tran–Yu).

This is a different kinetic energy from the pure quadratic one in [Luo–Tran–Yu, Remark 1.1](https://arxiv.org/pdf/1505.05943#page=4). The lower-order term is indispensable to (5), and the argument does not obtain the full law at \(a=0\).