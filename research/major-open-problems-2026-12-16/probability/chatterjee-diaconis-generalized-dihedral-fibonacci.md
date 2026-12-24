# Optimal logarithmic Fibonacci mixing on all generalized dihedral groups

Let \(B\) be a finite abelian group, written additively, and \(G=B\rtimes_{-1}C_2\) with multiplication \((x,b)(y,d)=(x+(-1)^b y,b+d)\). Let \(\mu\) have generating support in \(G\), contain the identity, and have each positive mass at least \(a>0\). Consider Chatterjee–Diaconis's walk on \(G^2\):
\[
   (X,Y)\longmapsto (Y,YX\,E),\qquad E\sim\mu
\]
with independent noise at each step. For every \(B,\mu\) as above there is a constant \(\kappa_a>0\), depending only on \(a\), such that the five-step operator has norm at most \(1-\kappa_a\) on mean-zero \(L^2\) for the uniform law. Consequently the worst-start \(L^2\) density error is bounded by
\[
   |G|(1-\kappa_a)^{\lfloor t/5\rfloor}.
\]
In particular \(C_a\log(2|G|)\) steps suffice for error tending to zero as \(|G|\to\infty\), including for all cyclic \(B=\mathbb Z/m\) and all moduli \(m\). The order is optimal in fixed-accuracy total variation, because support grows by at most \((1/a)^t\) from a point on a space of \(|G|^2\) states. No bounded-exponent, coprimality or positive-density restriction on \(B\) is imposed. The class includes nonnilpotent groups, e.g. ordinary dihedral groups of twice any odd order \(m\ge3\), and does not mean all finite groups.

[Chatterjee–Diaconis, arXiv:2004.11491 v2, §8 p. 19](https://arxiv.org/pdf/2004.11491#page=19) give ergodicity and ask for rates for this same nonabelian Fibonacci recursion. [Dubail–Massoulié](https://arxiv.org/pdf/2106.10079#page=6) treat affine torus walks and repeat the nonlinear question. Targeted searches of Fibonacci/dihedral mixing found no matching theorem; this is not a novelty certificate. The projective lemma below is the finite abelian spectral-measure version of [Burger's relative Kazhdan argument, §2](https://people.math.ethz.ch/~burger/pub/1991_Kazhdan_constants.pdf#page=4); the new walk-specific step is producing its two shears and both angular translations from equal-length noise histories. This is complementary to the central Fourier proof for bounded nilpotency class.

## 1. Comparing short histories

Since the support generates the sign group, choose a supported reflection \((c,1)\). The automorphism \((x,b)\mapsto(x-bc,b)\) sends that reflection to \((0,1)\); it is an automorphism because \(b+(-1)^b d\), as an integer for \(b,d\in\{0,1\}\), equals \(b+d\) modulo 2 represented in \(\{0,1\}\). It preserves transition form and masses. Thus both \((0,0),(0,1)\) are supported. The angular coordinates \(e\in B\) of all supported \((e,f)\) generate \(B\): otherwise the support is in the proper semidirect subgroup on their generated angular subgroup.

Put
\[
 A_u=\begin{pmatrix}0&1\\(-1)^u&1\end{pmatrix},\quad A=A_0,\quad
 J=\mathrm{diag}(-1,1),\qquad A_1=AJ .
\]
Use a starting sign pair \((u_{-1},u_0)=(0,0)\) and write \(u_j\) for the second sign at time \(j\). At each step \(j\) the new pair is \((u_j,u_{j+1})\). Noise \((e_j,f_j)\) satisfies
\[
  u_{j+1}=u_{j-1}+u_j+f_j\pmod 2,\qquad
  z_{j+1}=A_{u_j}z_j+(-1)^{u_{j-1}+u_j}e_j\,\mathbf e_2,
\]
where \(z_j\in B^2\) is the angular vector. Any sign history can be realized with zero angular noise by taking \(e_j=0\) and \(f_j=u_{j+1}+u_j+u_{j-1}\).

Let \(P\) be the walk operator, \(\pi\) the uniform law, and \(\mathcal D(f)=\|f\|_{L^2(\pi)}^2-\|P^5f\|_{L^2(\pi)}^2\). Every noise history \(\omega\) of length five acts by a permutation \(\Phi_\omega\) of \(G^2\), and each specified supported history has probability at least \(a^5\). Since \(P^5f\) is the average of \(f\circ\Phi_\omega\), the exact Jensen identity gives
\[
 \mathcal D(f)=\tfrac12\sum_{\omega,\omega'}p_\omega p_{\omega'}
        \|f\circ\Phi_\omega-f\circ\Phi_{\omega'}\|_{L^2(\pi)}^2 .
\]
Thus for any two specified histories, the squared difference norm restricted to the angular variables on the starting sign \((0,0)\), with normalized measure on \(B^2\), is at most \(4a^{-10}\mathcal D(f)\).

Fix a terminal sign \(s=(u_4,u_5)\), and let \(f_s\) denote the slice on \(B^2\). Use as baseline \(u_1=u_2=u_3=0\), with all angular noise zero. Compare with the history toggling exactly \(u_i\), \(i=1,2,3\), keeping the same terminal sign. In the baseline output variables the relative linear maps are
\[
 R_i=A_{u_4}A^{4-i}JA^{-(4-i)}A_{u_4}^{-1}
      =K_s(A^{1-i}JA^{i-1})K_s^{-1},\qquad K_s=A_{u_4}A^3 .
\]
Indeed at the toggled step \(A\) is replaced by \(AJ\); the following \(3-i\) factors \(A\) and the terminal factor \(A_{u_4}\) conjugate \(AJA^{-1}\). The baseline angular map is invertible, so each norm \(\|f_s\circ R_i-f_s\|_2^2\) is controlled by the same constant times \(\mathcal D(f)\). The squares of consecutive products in the unconjugated list are
\[
  U=(J A^{-1}JA)^2=\begin{pmatrix}1&4\\0&1\end{pmatrix},
  \qquad A^{-1}UA .
\]
Both are nonidentity unipotents, with different fixed real lines \(\mathbb R(1,0)\) and \(\mathbb R(-1,1)\). Hence the squared displacements for both of their conjugates by \(K_s\) are at most a fixed multiple of \(a^{-10}\mathcal D(f)\), by the unitary word telescope.

For every supported \((e,f_0)\), consider a zero-angular-noise history to the same \(s\) having noise sign \(f_0\) at the last step \(j=4\). It exists by choosing \(u_3\) since \(f_4=u_5+u_4+u_3\). Replace just that step's noise by \((e,f_0)\). The angular outputs now differ by \(\pm e\mathbf e_2\), with identical signs and linear part. For the penultimate step \(j=3\), choose \(u_2\) to achieve \(f_3=u_4+u_3+u_2=f_0\) and do the same replacement. The output displacement is \(\pm e A_{u_4}\mathbf e_2=\pm(e,e)\). Positive and negative translations have equal displacement norms, and their products give the translation by \((e,0)\). Thus for each angular generator \(e\), the squared displacement norms of \(f_s\) under translations by \((e,0),(0,e)\) are bounded by \(C a^{-10}\mathcal D(f)\), uniformly in the group, \(e\), and \(s\).

## 2. Relative gap and full mixing

For fixed integer unipotents \(Q_1,Q_2\) as above, with distinct real fixed lines, and any \(e\in B\), let \(\Pi_e\) be the orthogonal projection onto functions of \(B^2\) invariant under the two translations by \(e\) just displayed. There is a constant \(C\), depending only on \(Q_1,Q_2\), such that for every \(h\in L^2(B^2)\),
\[
  \|(1-\Pi_e)h\|_2^2
   \le C\left(\sum_{j=1}^2\|h\circ Q_j-h\|_2^2
       +\|h(\,\cdot+(e,0))-h\|_2^2
       +\|h(\,\cdot+(0,e))-h\|_2^2\right).
\tag{1}
\]
For completeness, all four operators preserve the orthogonal decomposition of \(\Pi_e\), because linear integer automorphisms preserve \(\langle e\rangle^2\). If (1) were false, there would be unit vectors \(h_n\) in the orthogonal complement, for variable finite \(B_n,e_n\), with all four displacement norms tending to zero. Push the probabilities \(|\widehat h_n(\chi_1,\chi_2)|^2\) on the dual pairs to \(\mathbb T^2\) by evaluation at \(e_n\): the image \(\theta=(\theta_1,\theta_2)\) satisfies \(e^{2\pi i\theta_j}=\chi_j(e_n)\). The resulting probability \(\nu_n\) gives no mass to zero. Its integrals of \(|e^{2\pi i\theta_j}-1|^2\) tend to zero from the translation losses. Thus \(\nu_n\) concentrates in every neighborhood of zero. The linear losses make \(\nu_n\) and \((Q_j^\top)_*\nu_n\) differ by \(o(1)\) in total variation, since the Fourier coefficients under \(h\mapsto h\circ Q_j\) are permuted by \(Q_j^\top\) and the \(\ell^1\) difference of the squared magnitudes of unit coefficient vectors is at most twice their \(\ell^2\) distance.

For nonzero \(\theta\), map its canonical lift in \([-1/2,1/2)^2\) to its real projective line. In a fixed sufficiently small neighborhood of zero this direction map is exactly equivariant under \(Q_j^\top\), as no reduction modulo the integer lattice is necessary there. Exceptional phase mass tends to zero. A weak limit of the resulting probabilities on the compact real projective line is invariant under both \(Q_j^\top\). But each transpose unipotent has the Dirac mass at its unique fixed line as its only invariant probability: its powers send every line to the fixed line in the limit, so apply dominated convergence. Their fixed lines differ, being the annihilators of the distinct images of \(Q_j-I\), each equal to its fixed line. This contradiction proves (1), uniformly in \(B,e\) including all small orders.

Apply (1) to the two obtained shears for each \(s\). As the angular \(e\)'s generate \(B\), every nonzero Fourier pair is nontrivial on at least one \(e\). By summing the projected squared norms over at most \(1/a\) choices, we get \(\|f_s-\overline f_s\|_2^2\le C_a\mathcal D(f)\) for each terminal sign, with \(\overline f_s\) the angular mean. To control the means, compare any pair of zero-angular-noise histories from \((0,0)\) to the respective terminal signs. Each angular map is bijective, so the squared difference norm of the pulled-back functions is at least \(|\overline f_s-\overline f_{s'}|^2\) by Jensen. This gives the same \(C_a\mathcal D(f)\) bound for these mean differences. Decomposing variance into the average angular variances and the variance of the four means yields \(\|f-\pi f\|_2^2\le C_a\mathcal D(f)\). The adjoint has the same mean-zero norm, and evolves densities with respect to the uniform stationary law. A point mass has initial mean-zero density norm \(\sqrt{|G|^2-1}\), proving the asserted \(L^2\) rate and its total variation consequence.
