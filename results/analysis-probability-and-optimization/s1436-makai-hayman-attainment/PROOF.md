# An extremal simply connected domain for the planar bass-note inequality

17 December 2026. Proof draft, independent review requested. This answers the **attainment** question, not the value of the sharp constant or the shape of a minimizer.

For a nonempty open simply connected plane domain \(D\), let \(R(D)=\sup_{x\in D}\mathrm{dist}(x,D^c)\) and let
\[
 \lambda(D)=\inf_{0\ne u\in C_c^\infty(D)}
       \frac{\int_D |\nabla u|^2}{\int_D |u|^2}
\]
be the bottom of the Dirichlet spectrum of \(-\Delta\). This definition includes unbounded domains and does not assume that the bottom is an \(L^2\) eigenvalue. Set \(\Lambda_*=\inf_{R(D)=1}\lambda(D)\) in this class.

**Theorem.** There is a simply connected plane domain \(D_*\ni0\) of inradius one with \(\lambda(D_*)=\Lambda_*\). Moreover, for standard two-dimensional Brownian motion started at \(0\) and its first exit time \(\tau_{D_*}\),
\[
    \mathbb P_0(\tau_{D_*}>t)\ge e^{-\Lambda_*t/2}
    \quad\text{for every }t>0. \tag{1}
\]
In particular the sharp scale-invariant constant in the Makai–Hayman fundamental-frequency inequality is attained.

## 1. Survival and the bottom of the spectrum

Use standard Brownian motion, with generator \(\Delta/2\). Write \(p_D(t,x)=\mathbb P_x(\tau_D>t)\), and denote its symmetric killed heat kernel and semigroup by \(k_t^D\) and \(P_t^D\). Their row mass is \(p_D(t,x)\), and symmetry makes the same bound apply to column masses. Schur's test and the spectral theorem give
\[
    e^{-\lambda(D)t/2}=\|P_t^D\|_{2\to2}
         \le \sup_{x\in D}p_D(t,x). \tag{2}
\]
Thus a uniform all-starting-points bound \(p_D(t,x)\le C e^{-bt}\) forces \(\lambda(D)\ge2b\).

We will also use the converse upper exponent at each pole. For \(t>1\), kernel domination by free Brownian motion gives \(\|k_1^D(x,\cdot)\|_2\le C\), with universal \(C\), and the semigroup property implies
\(\|k_t^D(x,\cdot)\|_2\le C e^{-\lambda(D)(t-1)/2}\).
Given a fixed \(A>0\), integrate separately over the Euclidean disk \(B(x,At)\) by Cauchy–Schwarz and over its complement by the free Gaussian bound. In dimension two this gives
\[
  p_D(t,x)\le C'At\,e^{-\lambda(D)(t-1)/2} + e^{-A^2t/2}.
  \tag{3}
\]
Consequently if \(p_D(t,x)\ge e^{-bt}\) for every \(t>0\) at one point, then \(\lambda(D)\le2b\): if not, take \(A^2>2b\) and let \(t\to\infty\) in (3). This argument is valid without a discrete spectrum or eigenfunction.

For later use we record one standard boundary estimate. If \(\delta=\mathrm{dist}(x,D^c)>0\), and \(\sigma_r\) is first exit from the disk of radius \(r\) centered at \(x\), the planar Beurling estimate in a proper simply connected domain yields \(\mathbb P_x(\sigma_r<\tau_D)\le C\sqrt{\delta/r}\), with the bound truncated by \(1\) if needed. The complement of a simply connected finite-inradius domain is connected in the sphere and reaches infinity; the Beurling projection bound applies to this connected obstruction starting at distance \(\delta\). Equivalently one can apply the radial bound at radius \(r/2\) to avoid any simultaneous circle and boundary hit. Therefore for every \(\eta,r>0\),
\[
 p_D(\eta,x)\le C\sqrt{\delta/r}+\mathbb P_0(\sigma_r>\eta). \tag{4}
\]
On the second term \(\sigma_r\) is the free exit time from \(B(0,r)\). For fixed \(\eta\), the supremum of \(p_D(\eta,x)\) over such domains and \(x\) with \(\delta\le d\) tends to zero as \(d\downarrow0\): first choose small \(r\) and then small \(d\), using Brownian scaling. Also \(\Lambda_*>0\): for all domains of inradius one, choose large fixed \(r\) so the first term in (4) is at most \(1/4\), then large fixed \(\eta\) so the second is at most \(1/4\), and apply (2). The infimum is finite by the unit disk.

## 2. One pole passes every test on a finite list

Fix a domain \(D\) with \(\lambda(D)<2b\) and a nonempty finite set \(E\subset(0,\infty)\). Then there exists \(x\in D\) such that \(p_D(r,x)\ge e^{-br}\) for **all** \(r\in E\).

Otherwise, at each \(x\in D\) choose the first \(r(x)\) in a fixed ordering of \(E\) with \(p_D(r(x),x)<e^{-br(x)}\). The choice is Borel: for fixed \(r\), the survival event of a translated path is exactly that its compact segment of times \([0,r]\) have strictly positive minimum distance to \(D^c\). Extend \(r(x)\) outside \(D\) by any fixed element of \(E\). Starting from any \(x\in D\) define finite stopping times \(T_0=0\), \(T_{j+1}=T_j+r(B_{T_j})\); the added duration takes finitely many positive values and is measurable at \(T_j\), so these are stopping times by induction. By the strong Markov property
\[
 Z_j=e^{bT_j}\mathbf 1_{\{\tau_D>T_j\}}
\]
is a nonnegative supermartingale at the round times, with \(Z_0=1\). If the path survives until \(t\), the last \(T_j\le t\) is a successful round time, and \(T_j\ge t-\max E\). The maximal inequality for \(Z_j\), first on a finite horizon and then by monotone convergence, gives \(p_D(t,x)\le e^{b\max E}e^{-bt}\) uniformly in the starting point. This contradicts \(\lambda(D)<2b\) by (2) and proves the assertion.

Take \(b_n=\Lambda_*/2+1/n\), choose \(D_n\) of inradius one with \(\lambda(D_n)<2b_n\), and apply the assertion to \(E_n=\{j/n:1\le j\le n^2\}\). Translate each selected starting point to \(0\). For each fixed \(t>0\), rounding \(t\) up to the grid and using monotonicity in time gives
\[
    \liminf_{n\to\infty}p_{D_n}(t,0)\ge e^{-\Lambda_*t/2}. \tag{5}
\]

## 3. Pointed compactness and the survival comparison

The bounds \(p_{D_n}(1,0)\ge e^{-b_n}\) and (4) imply a fixed positive lower bound on \(\mathrm{dist}(0,D_n^c)\). Normalize conformal maps \(f_n:\mathbb D\to D_n\) by \(f_n(0)=0\), \(f_n'(0)>0\). Schwarz's lemma for the inverse on the centered inscribed disk and Koebe's theorem give
\[
 \mathrm{dist}(0,D_n^c)\le f_n'(0)\le4\,\mathrm{dist}(0,D_n^c)\le4.
\]
The univalent distortion bounds give local normality, and the derivative lower bound gives a nonconstant subsequential limit, univalent by Hurwitz. Write \(D_*=f(\mathbb D)\) for its image. The Carathéodory theorem gives \(D_*\) as the pointed kernel for every further subsequence; all compact subsets of \(D_*\) are eventually in \(D_n\). In particular \(R(D_*)\le1\).

We need more than compact inclusion for survival. For fixed \(L<\infty\),
\[
 d_n(L)=\sup_{z\in\partial D_*,\,|z|\le L}\mathrm{dist}(z,D_n^c)
                \longrightarrow0,
 \tag{6}
\]
with an empty supremum taken as zero. Otherwise, along a subsequence there are points in this compact boundary portion converging to some \(z\in\partial D_*\), with a fixed positive-radius disk about \(z\) lying in all sufficiently late corresponding \(D_n\). Its union with \(D_*\) is connected, contains \(0\), and is larger than \(D_*\) with all compacts eventually contained in that subsequence, contradicting its pointed kernel property.

Realize \(\tau_n=\tau_{D_n}\) and \(\tau_*=\tau_{D_*}\) for the same Brownian motion started at \(0\). Fix \(0<s<t\). On \(\{\tau_n>t,\tau_*\le s, |B_{\tau_*}|\le L\}\), the point \(B_{\tau_*}\) belongs both to \(\partial D_*\) and to \(D_n\); the path then remains in \(D_n\) for at least the next \(t-s\). By strong Markov at \(\tau_*\), its probability is bounded by the supremum of \(p_{D_n}(t-s,z)\) over \(z\in D_n\) within distance \(d_n(L)\) of \(D_n^c\). This tends to zero by (4) and (6). The excluded event \(\{\tau_*\le s,|B_{\tau_*}|>L\}\) is bounded by \(\mathbb P_0(\sup_{u\le s}|B_u|>L)\). Taking \(n\to\infty\) along the subsequence and then \(L\to\infty\) gives
\[
   \limsup_n p_{D_n}(t,0)\le p_{D_*}(s,0).
\]
Together with (5), this implies \(p_{D_*}(s,0)\ge e^{-\Lambda_*t/2}\) whenever \(0<s<t\). Now let \(t\downarrow s\) in the exponential. This proves (1) with strict survival, without assuming that \(\tau_*\) has no deterministic-time atoms.

By (3) and (1), \(\lambda(D_*)\le\Lambda_*\). If \(R(D_*)<1\), scale \(D_*\) by \(1/R(D_*)>1\); the resulting domain has inradius one and spectral bottom \(R(D_*)^2\lambda(D_*)<\Lambda_*\), since \(\Lambda_*>0\), a contradiction. Thus \(R(D_*)=1\), and the definition of \(\Lambda_*\) finishes the proof.

## Exact original question and scope

[Bañuelos, AIM problem list, problem 9, p. 26](https://www.math.purdue.edu/~banuelos/Lectures/aim.pdf#page=26) asks separately for the best constant and existence of extremal simply connected domains in the inradius inequality, allowing unbounded domains. [Bañuelos–Carroll, *The maximal expected lifetime of Brownian motion*, 2011, manuscript pp. 3–4](https://www.math.purdue.edu/~banuelos/Papers/LifetimeBC.pdf#page=3) prove the different mean-lifetime extremizer and explicitly leave the first-Dirichlet extremizer open in their opening discussion. [Carroll, *Old and new on the bass note*, 2001, §§1,5](https://www.maths.tcd.ie/pub/ims/bull47/S4701.pdf) discusses this classical optimal inradius problem with the variational bottom, including unbounded plane domains. The proof uses a finite-list adaptive survival argument, plus standard conformal compactness and whole-space heat estimates; continuity of a fixed-time survival probability is not continuity of the spectral bottom. The precise value of \(\Lambda_*\), classification of minimizers, and the existence of a minimizing \(L^2\) eigenfunction are not asserted. Targeted priority searches found no previous proof of the attainment assertion.