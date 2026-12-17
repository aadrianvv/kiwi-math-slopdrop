# Moving recurrence for pronilsystems

Research candidate, 17 December 2026. A positive answer within the nilsystem/inverse-limit class to the **measure** version of Boshernitzan's 2009 moving-recurrence question, with a uniform moving-time kernel. Not a resolution for all invariant systems.

**Theorem.** Let \((\Omega,\nu,T)\) be a probability-preserving inverse limit of ergodic nilsystems (finite nilsystems are allowed), and let \(f:\Omega\to K\) be any measurable map to a compact metric space. Suppose \(r_j\to+\infty\) are integers whose tails meet every finite-frequency Bohr neighborhood of zero in \(\mathbb Z\), and \(m_j\in\mathbb Z\) are arbitrary. Then
\[
  \liminf_j d_K(f(T^{m_j}x), f(T^{m_j+r_j}x))=0
       \qquad\text{for \(\nu\)-almost every \(x\)}.                    \tag{1}
\]
In particular this holds for \(r_j=j\) on every measure-preserving topological model of any such system or any of its measurable factors (pull back a compact-valued observable). The theorem only uses the usual inverse limit with increasing, generating factor \(\sigma\)-algebras, countably many sufficing in a standard probability space. No recurrence uniform over \(x\) or validity on arbitrary distal systems is asserted.

## 1. A weighted bump for one nilsystem

Let \(S\) be an ergodic nilrotation of \(X\) with Haar measure \(\mu\), and let \(d_X\) be any compatible metric. For every \(\varepsilon>0\), there exists a continuous nonnegative \(F_\varepsilon\) on \(X^2\), supported in \(d_X(y,z)<\varepsilon\), with the following property. There are an integer \(q\ge1\), a finite-dimensional torus and a vector \(\alpha\) in it, and a continuous \(\chi\) on that torus equal to 1 in a neighborhood of zero, such that for every \(w\in L^1(X,\mu)\),
\[
 \sup_{n\in\mathbb Z}
 \left|\int w(x)F_\varepsilon(S^n x,S^{n+k}x)\,d\mu(x)
             -\chi((k/q)\alpha)\int w\,d\mu\right|\longrightarrow0
          \quad (k\to+\infty,\ q\mid k).                              \tag{2}
\]
The same \(F_\varepsilon,q,\alpha,\chi\) work for every weight, but the error can depend on the weight. The support concerns endpoints only, not the starting point.

### 1.1 The connected model and its rational structure

First assume \(X\) is connected. Write its nilrotation as left multiplication by \(a_0\) on \(G_0/\Gamma_0\), allowing the acting nilpotent Lie group \(G_0\) to be disconnected. The identity component acts transitively on \(X\): its orbits are open because they are projections of open cosets of the identity component, and \(X\) is connected. Consequently \(a_0=b_0\gamma\) with \(b_0\in G_0^\circ\) and \(\gamma\in\Gamma_0\). On \(X=G_0^\circ/(\Gamma_0\cap G_0^\circ)\), the map is \(x\mapsto b_0A_0(x)\), with \(A_0\) conjugation by \(\gamma\) on the connected group. Lift to the simply connected cover \(H\), the inverse-image lattice \(\Delta\), and the lifted affine map \(x\mapsto b A(x)\), preserving the lattice under \(A\). The derivative \(dA\) is unipotent: iterating the commutator with \(\gamma\) a number of times at least the nilpotence step gives the identity; differentiating at the identity gives the corresponding power of \(dA-I\) equal to zero.

Set \(D=\log dA\) (the terminating nilpotent polynomial). The maps \(\exp(tD)\) preserve the Lie bracket for every real \(t\), since the bracket identity is polynomial in \(t\) and holds for all integers \(t\). They exponentiate to automorphisms of \(H\), also written \(\exp(tD)\). Form the simply connected Lie group
\[
 \widetilde G=H\rtimes_{\exp(tD)}\mathbb R,\qquad
 (h,t)(h',t')=(h\exp(tD)(h'),t+t'),
\]
with lattice \(\widetilde\Delta=\{(\delta,m):\delta\in\Delta,\ m\in\mathbb Z\}\). It is nilpotent: refine each lower-central quotient of \(\mathfrak h\) by a flag for \(D\) with trivial action on successive graded lines. In the resulting filtration \(D\) lowers the grade, each \(\operatorname{ad}(\mathfrak h)\) lowers the original lower-central filtration, and on the extra time direction the adjoint maps land in \(\mathfrak h\). Thus every adjoint is strictly triangular. The displayed subgroup is discrete and is a lattice by reducing \(t\) into \([0,1]\) and choosing \(h\) in the image under \(\exp(tD)\) of a compact fundamental set for \(H/\Delta\). The fiber \(t=0\bmod1\) is \(X=H/\Delta\). On it \(a=(b,1)\) acts by the given affine map, since \((b,1)(x,0)=(bA(x),1)\) and \((1,1)\) is a lattice element.

Use the Mal'cev rational structure of \(\widetilde\Delta\), in which the lower central Lie algebras \(\mathfrak g_i\) of \(\widetilde{\mathfrak g}\), and \(\mathfrak h\), are rational. (Equivalently the rational structure is supplied by the lattice of \(H\), preserved by \(dA\) and \(D\), together with the rational unit time direction.) The connected lower-central subgroups \(G_i\) have lattices \(\widetilde\Delta\cap G_i\), and quotient lattices are cocompact and discrete. For \(i\ge2\), \(G_i\subset H\). The horizontal torus
\[
 K_0=(H/G_2)/\overline\Delta
\]
is an \(S\)-factor, with the projected lattice denoted \(\overline\Delta\). Its action is translation by \(\alpha=[b]\), and ergodicity implies that one lift \(v\) of \(\alpha\) in lattice coordinates has \(1,v_1,\ldots,v_{\dim K_0}\) rationally independent. Indeed any rational dependence after clearing denominators would give a nonconstant invariant torus character; the dimension-zero statement has its usual vacuous meaning. The image of \(B=\log a\) in the rational abelianization \(\widetilde{\mathfrak g}/\mathfrak g_2\) has coordinates \((v,1)\). The time direction is rational since \((1,1)\in\widetilde\Delta\). These facts continue unchanged in all successive quotients by top lower-central groups.

### 1.2 Relative central motion at arbitrary starting time

Let \(s\ge2\) be the nilpotence step of the suspension group, and \(Z=G_s/(\widetilde\Delta\cap G_s)\) the top central torus acting on \(X\). Put \(\mathfrak v=\mathfrak g_{s-1}\cap\mathfrak h\). The image of \([B,\mathfrak v]\) in \(Z\) is dense. To see it, let an integral character of \(Z\) with real differential \(\ell\) annihilate this image. For each rational \(V\in\mathfrak v\), the functional \(Y\mapsto\ell([Y,V])\) is rational and kills \(\mathfrak g_2\), since \([\mathfrak g_2,\mathfrak g_{s-1}]\subseteq\mathfrak g_{s+1}=0\). It vanishes on \(B\). The rational independence of its coordinates in the abelianization forces the whole functional to vanish. Rational \(V\) span \(\mathfrak v\). Now \([\widetilde{\mathfrak g},\mathfrak v]\) spans \(\mathfrak g_s\); for \(s\ge3\) this is the lower central series definition because \(\mathfrak g_{s-1}\subseteq\mathfrak h\), and for \(s=2\) it follows because \(\mathfrak h\) has codimension one. Hence \(\ell=0\). The character criterion for density in a torus proves the assertion.

If \(V\in\mathfrak v\) and \(W=[B,V]\), set \(u_k=\exp(V/k)\in H\). For any integer \(n\),
\[
  S^n(u_k x)=u_k\,\exp(nW/k)\,S^n x,\qquad
  S^{n+k}(u_k x)=u_k\,\exp(nW/k)\exp(W)\,S^{n+k}x.                  \tag{3}
\]
This follows from \(\operatorname{Ad}(a^n)V=V+n W\) and centrality of \(W\). In particular there is no restriction on the magnitude or sign of \(n\).

Let \(F\) be a continuous function on \(X^2\) invariant under every simultaneous central translation \((y,z)\mapsto(c y,c z)\), \(c\in Z\). Let \(F_c(y,z)=F(y,c z)\). Changing variables \(x\mapsto u_k x\) in the weighted integral in (2), and factoring out the potentially large common central phase in (3), gives
\[
 \sup_n\left|\int w(x)(F-F_{\exp W})(S^n x,S^{n+k}x)\,d\mu(x)\right|
 \le \|F\|_\infty\|w\circ u_k-w\|_1
      +\|w\|_1\,\|F(u_k\cdot,u_k\cdot)-F\|_\infty=o(1).             \tag{4}
\]
Left translation preserves the Haar measure of \(H/\Delta\); its strong \(L^1\) continuity follows by approximating the weight by continuous functions. The second error is small by compactness, since \(u_k\to1\). Uniform continuity of \(c\mapsto F_c\) in sup norm and the density just proved allow a finite approximation of all \(c\in Z\) by \(\exp([B,V])\)'s; (4) consequently holds uniformly in \(c\). Integrate in \(c\). The average \(\int_Z F(y,c z)\,dc\) is invariant under separate central translations in the two coordinates and is thus a continuous function of \((\bar y,\bar z)\in(X/Z)^2\).

### 1.3 Transporting the bump through the central quotient

Make the metric \(d_X\) simultaneously \(Z\)-invariant by replacing it with \(d'(y,z)=\max_{c\in Z}d_X(c y,c z)\). This is compatible and dominates \(d_X\). A compatible quotient metric is \(\bar d(\bar y,\bar z)=\min_{c\in Z}d'(y,c z)\). Choose a continuous nonnegative bump \(\rho\) of \(d'\) positive for distances below \(\varepsilon/2\) and with support contained in distances below \(\varepsilon\). Its central average
\[
  g(\bar y,\bar z)=\int_Z \rho(d'(y,c z))\,dc
\]
is continuous and positive when \(\bar d(\bar y,\bar z)<\varepsilon/2\). The action is the free compact-torus quotient \(X/Z=(H/G_s)/(\Delta G_s/G_s)\); in particular all lifts on a fiber are related by central translations. Suppose the quotient induction gives a nonnegative continuous bump \(\bar F\) supported where \(\bar d<\varepsilon/3\), with the estimate (2) for the quotient and the same horizontal rotation. Define
\[
   F(y,z)=\bar F(\bar y,\bar z)\,\rho(d'(y,z))/g(\bar y,\bar z)
\]
where \(g>0\), with value zero elsewhere. The denominator is bounded away from zero on the compact support of \(\bar F\). This is continuous, simultaneously \(Z\)-invariant and supported sufficiently near the diagonal, with central average exactly \(\bar F\). Apply (4) and the quotient estimate with projected weight \({\mathbb E}(w\mid X/Z)\).

At step one the map is translation by \(\alpha\) on the horizontal torus and take \(F(y,z)=\chi(z-y)\), with a continuous \(\chi\) equal to 1 near zero and supported in a sufficiently small neighborhood. This works for any chosen compatible metric by compactness. This proves (2) for connected \(X\), with \(q=1\).

### 1.4 Finite components

In a compact nilmanifold each \(G_0^\circ\)-orbit is open and connected, and they partition \(X\) into finitely many components by compactness. Ergodicity cycles these components; write them as \(X_i=S^iX_0\) for \(0\le i<q\). The power \(S^q\) on \(X_0\) is an ergodic connected affine nilsystem with normalized component Haar measure (an invariant set for the power sweeps to an invariant set for \(S\)). Its connected-model proof gives \(F_0\), chosen with support close enough to the diagonal that all \(q\) maps \(S^j\) send such pairs into the desired neighborhood in \(X\). For \(y,z\in X_j\), set \(F(y,z)=F_0(S^{-j}y,S^{-j}z)\), and set \(F=0\) for distinct components. If \(x=S^i x_0\), \(k=q\ell\), \(j\equiv n+i\bmod q\), then the two arguments of \(F_0\) are \((S^q)^m x_0,(S^q)^{m+\ell}x_0\) with integer \(m=(n+i-j)/q\). Apply (2) on each component to the pulled-back weight; the errors are uniform in \(m\). This proves (2) as stated.

## 2. Observable and inverse-limit transfer

Fix a measurable \(A\subseteq\Omega\) of positive measure and \(\eta>0\). By finite-valued quantization of \(f\) followed by approximation in the increasing nilfactor \(\sigma\)-algebras, there is a finite-valued \(f_0\) on one nilfactor \(\pi:\Omega\to X\) with
\[
   \nu\{x:d_K(f(x),f_0(\pi x))>\eta/3\}<\nu(A)/8.
\]
For example approximate the indicators of finitely many partition atoms of small diameter by their conditional expectations and choose a largest conditional-probability label. On each atom of \(f_0\) choose a compact subset losing arbitrarily little Haar measure; thus there is compact \(C\subseteq X\), complement of measure \(<\nu(A)/8\), on which \(f_0\) is continuous. Choose \(\varepsilon>0\) so that sufficiently near pairs in \(C\) have the same \(f_0\) value. Let \(D\subseteq\Omega\) be the union of the observable approximation error set and \(\pi^{-1}(X\setminus C)\), so \(\nu(D)<\nu(A)/4\).

Use \(F_\varepsilon\) from (2) on the factor. For sufficiently large \(k\) in the set \(q\mid k,\ (k/q)\alpha\) near zero, the weighted integral with \(1_A\) (pushed forward as \(\mathbb E(1_A\mid X)\)) is \(\nu(A)+o(1)\), uniformly in \(n\). The loss for an endpoint in \(D\) is \(\nu(D)+o(1)\) for either endpoint: for the first endpoint change variables by \(T^n\) and apply (2) with starting index 0 and projected weight \(\mathbb E(1_D\mid X)\); for the second use \(T^{n+k}\) and starting index \(-k\). Subtract both losses. The remaining weighted integral is positive, and on its support the two observable values are at distance at most \(2\eta/3<\eta\). This use of (2) needs the **same normalized leading constant** for arbitrary weights, not a lower bound depending on the closeness tolerance; this is why the quotient normalization in §1.3 matters.

The condition \(q\mid k,\ (k/q)\alpha\) near zero is a Bohr neighborhood, by adding frequencies \(1/q\) and real lifts of \(\alpha_i/q\). Hence the gap sequence meets it arbitrarily late. For each \(\eta>0\), if a positive-measure set had no such close pair after some index, applying the preceding argument with that set as \(A\) gives a contradiction. Intersect over \(\eta=1,1/2,\ldots\). This proves (1).

## 3. Context and prior

* Boshernitzan–Glasner, [*On two recurrence problems*](https://arxiv.org/abs/0902.3931), Fundamenta Mathematicae **206** (2009), 113–130, Problem 6.1 asks whether the \(\inf\) of the moving distances is zero almost surely for arbitrary systems with gaps \(k\). Their Theorem 6.4 gives a dense \(G_\delta\) in minimal systems, a topological assertion which does not imply the above almost-sure conclusion. The current theorem proves the stronger \(\liminf\) and allows Bohr recurrent gap sets, but only for the stated measurable class.
* Chen–Ma–Wu, [*Moving recurrent properties for the doubling map on the unit interval*](https://doi.org/10.3934/dcds.2016.36.2969), Theorem 1.1, treat mixing on three sets (their term “2-fold mixing”) with the indicated direction of the starting times and obtain dimension statements for the doubling map. This does not cover the nonmixing higher-step nilsystems. Their historical note cites Grivaux–Roginskaya (2013) and Grivaux (2014) for related weakly mixing arithmetic nonrecurrence results.
* The affine suspension and the rationality of lower central subgroups are standard Lie/nilmanifold structure, not new ingredients. For contemporary standard setup see Flis–Frączek–Kułaga-Przymus–Lemańczyk, [*Approximate orthogonality of powers for ergodic affine unipotent diffeomorphisms on nilmanifolds*](https://arxiv.org/abs/1609.00699) (asymptotically orthogonal powers, a distinct property), and for classical rational subgroups the Mal'cev criterion in Raghunathan, *Discrete Subgroups of Lie Groups*, Ch. II. The defining group calculation in (3) and the normalized relative central averaging do not use a polynomial formula for the starting times.
* A targeted search for moving recurrence on nilsystems/nilmanifolds, arbitrary starts, known mixing cases and recent AI preprints did not locate the exact weighted-kernel theorem or its measurable inverse-limit conclusion. Priority remains provisional. Nothing here resolves Problem 6.1 for general measure-preserving transformations.
