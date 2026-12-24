# Harmonic continuation through every ellipsoidal cylinder
Research manuscript, 19 December 2026.

**Theorem.** Let \(E\subset\mathbb R^p\) be any nondegenerate ellipsoid and \(I\subset\mathbb R\) any nonempty open interval, bounded or unbounded. Every harmonic function on \(E\times I\) which continuously vanishes on \(\partial E\times I\) has a unique harmonic extension to \(\mathbb R^p\times I\). In particular at infinite height the extension is globally harmonic (and has an entire complexification). The proof gives a common, polynomial-in-frequency bound on compact subsets of \(\mathbb R^p\) for the continued transverse Dirichlet eigenfunctions.

**Posed scope and prior.** [Khavinson–Lundberg–Render (2017), *Dirichlet's problem with entire data posed on an ellipsoidal cylinder*, §4, p. 6 of the author's manuscript](https://arxiv.org/pdf/1602.02837#page=6) explicitly reduce the already-treated small-order boundary-data case to this homogeneous question and conjecture a positive answer for elliptic cylinders. [Gardiner–Render (2018), §3, after Question 3](https://researchrepository.ucd.ie/server/api/core/bitstreams/4f30a1be-c5e2-485e-832d-7d30ee045c45/content#page=8) repeat the ellipsoidal analogue of their finite circular cylinder theorem, at least at infinite height. This theorem answers both homogeneous forms, including every repeated-axis pattern. It does not assert existence of harmonic entire solutions for arbitrary nonzero entire boundary data. For such data when one globally harmonic solution is already known, it does prove that every (continuous-trace) solution on the infinite cylinder is globally continuable.

The circular case is [Gardiner–Render (2016)](https://doi.org/10.1016/j.jmaa.2015.08.077). Confocal separation and ellipsoidal Helmholtz modes themselves are classical, e.g. [Boyer–Kalnins–Miller, *Symmetry and separation of variables for the Helmholtz and Laplace equations*](https://doi.org/10.1017/S0027763000017165), [Arscott–Taylor–Zahar (1983)](https://doi.org/10.2307/2007381), and [Levitina–Brambilla (2005)](https://doi.org/10.1016/j.cpc.2005.04.006) for the triaxial Dirichlet region. The proof below derives the required joint eigenspace and boundary conditions directly and uses a positive exterior radial coefficient to obtain simultaneous continuation with polynomial frequency cost. A focused search found no previous statement of the homogeneous ellipsoidal cylinder theorem.

## 1. Commuting operators on the actual Dirichlet eigenspaces

After a rigid motion let \(E=\{\sum_{i=1}^p x_i^2/a_i<1\}\), where the \(a_i>0\) are squared semiaxes. Partition the coordinates into blocks \(A\) of equal \(a_i=a_A\), with sizes \(m_A\). Write \(P_i=\partial_i\) and \(M_{ij}=x_i\partial_j-x_j\partial_i\). Define
\[
 D_A=\sum_{i\in A}P_i^2+
 \sum_{B\ne A}\frac{\sum_{i\in A,\,j\in B} M_{ij}^2}{a_A-a_B},
 \qquad J_A=\sum_{i<j,\ i,j\in A}M_{ij}^2 .
 \tag{1}
\]
Every operator here commutes with the Euclidean Laplacian. The \(D_A\) commute with each other. Indeed for distinct parameters write \(D_i=P_i^2+\sum_{j\ne i}M_{ij}^2/(a_i-a_j)\). The translation contributions to \([D_i,D_j]\) cancel because \(P_i^2+P_j^2\) commutes with \(M_{ij}\), and disjoint index pairs commute. For a third index \(k\), put \(X=M_{ij}^2,\ Y=M_{ik}^2,\ Z=M_{jk}^2\). The three-index rotation Casimir gives \([X,Y+Z]=[Y,X+Z]=0\), so writing \(d_{ij}=a_i-a_j\), the remaining commutator is \([X,Y]\) times
\[
 -(d_{ij}d_{jk})^{-1}+(d_{ik}d_{ij})^{-1}+(d_{ik}d_{jk})^{-1}=0 .
\]
Taking sums over blocks cancels all internal denominators identically, so a limit of distinct parameters proves the grouped assertion without a singular coefficient. Each \(D_A\) is invariant under every independent block rotation, hence commutes with every \(J_B\); the latter commute amongst themselves. Singleton reflections also commute with these operators.

The key boundary point is that \(D_A\) preserves the **Dirichlet** eigenspaces, not only local Helmholtz solutions. Write \(D_A=\operatorname{div}(\mathsf A\nabla)\), since the rotation vector fields have zero divergence. On \(\partial E\), \(\mathsf A\nu=\alpha_A\nu\) for the unit normal \(\nu\), with \(\alpha_A=\sum_{i\in A}x_i^2/a_i\). To check this, use the unnormalized normal \(n_i=x_i/a_i\) and \(v_{ij}=x_i e_j-x_j e_i\); for \(i\in A,j\notin A\),
\[
 \frac{v_{ij}\cdot n}{a_i-a_j}=\frac{x_i x_j}{a_i a_j}.
\]
The cross-block contributions together with the diagonal block projector then give \(\mathsf A n=\alpha_A n\) on \(\sum x_i^2/a_i=1\). Also \(\nu^{\mathsf T}(\partial_\nu\mathsf A)\nu=0\): the constant terms have zero derivative, while every derivative of \(v_{ij}\) in direction \(\nu\) is the corresponding skew map of \(\nu\), orthogonal to \(\nu\).

If \(u\) is a Dirichlet eigenfunction, then \(\nabla u=g\nu\) and \(\Delta u=0\) on the wall. Put \(\mathsf B=\mathsf A-\alpha_A \mathsf I\), extended by that formula to a neighborhood. The vector \(\mathsf B\nabla u\) vanishes along the wall, so its divergence there is its normal derivative dotted with \(\nu\). The term containing \(\nabla_\nu\nabla u\) vanishes by \(\mathsf B\nu=0\); the remaining term equals \(-g\partial_\nu\alpha_A\), canceled by the derivative term in
\[
 D_Au-\alpha_A\Delta u=\operatorname{div}(\mathsf B\nabla u)+\nabla\alpha_A\cdot\nabla u .
\]
Thus \(D_Au=0\) on the wall. The \(J_A\) and singleton reflections also preserve Dirichlet eigenspaces, by invariance of \(E\) under their block actions. On each finite-dimensional real eigenspace all these operators are symmetric (integration by parts, with zero Dirichlet traces, for the divergence-form operators). Simultaneous diagonalization gives a full real orthonormal Dirichlet basis of joint eigenfunctions on \(E\). Below let \(-\Delta u=\lambda^2 u\), \(D_Au=c_Au\), \(J_Au=j_Au\). Thus \(\sum_A c_A=-\lambda^2\), and \(j_A\le0\), since \(J_A\) is the spherical Laplacian on that block (zero for a singleton).

## 2. Confocal ODE and endpoint signs

Relabel the distinct poles \(b_A=-a_A\) as \(b_1<\cdots<b_k<0\), with the corresponding \(m_A\) etc. Points with every block radius positive have \(k\) confocal coordinates \(s_1,\ldots,s_k\), the roots of
\[
 \sum_A\frac{|x_A|^2}{s-b_A}=1 .
\]
There is one in each \((b_j,b_{j+1})\) and one in \((b_k,\infty)\), the last below 0 inside \(E\). Together with the block directions these are coordinates: the block squared radii are
\(-\prod_\ell(b_A-s_\ell)/\prod_{B\ne A}(b_A-b_B)\) by rational residues, positive throughout the indicated product of intervals. At any coordinate endpoint that is a pole, exactly one block radius goes to zero proportionally to the square root of the distance to the endpoint, when all other confocal coordinates are fixed in the interiors of their intervals.

For a formal parameter \(s\) combine the Cartesian operators as
\[
 \mathcal L(s)=\sum_A \frac{D_A}{s-b_A}-\sum_A\frac{J_A}{(s-b_A)^2}
   =\sum_i\frac{P_i^2}{s+a_i}
     -\sum_{i<j}\frac{M_{ij}^2}{(s+a_i)(s+a_j)} .
 \tag{2}
\]
Substitute a confocal root **after** applying the operator. Write \(v_i=x_i/(s+a_i)\) and \(M(s)=\sum_A m_A/(s-b_A)\). At a root the principal coefficient of (2) is \(v v^{\mathsf T}\), by the identity for the sum of squared \(2\times2\) minors of \((x_i/\sqrt{s+a_i},\,\xi_i/\sqrt{s+a_i})\) before substitution (or by expansion, including when a denominator is negative). Its first-order coefficient at \(i\) is \(v_i\sum_{j\ne i}(s+a_j)^{-1}\). Differentiating the confocal relation gives \(v\cdot\nabla s=2\); subtracting two confocal relations shows \(v\cdot\nabla s_\ell=0\) for the other roots, and \(v\) preserves block directions. Also \((v\cdot\nabla)v_i=-v_i/(s+a_i)\) when \(s=s(x)\). Hence (2) on each coordinate equals \(4\partial_s^2+2M(s)\partial_s\). In particular every separated **slice**, without assuming factorization, obeys
\[
 u_{ss}+\tfrac12 M(s)u_s+H(s)u=0,\qquad
 H(s)=-\tfrac14\sum_A\frac{c_A}{s-b_A}
                 +\tfrac14\sum_A\frac{j_A}{(s-b_A)^2}.
 \tag{3}
\]

On every one of the \(k\) original confocal intervals, \(H\) is positive somewhere. To see it, fix all other coordinates and block directions at a nonzero interior evaluation and let \(f(s)\) be that real slice. The divergence weight of (3) is \(W=\prod_A|s-b_A|^{m_A/2}\). For a singleton block, the fixed parity gives \(f(s)=G(s)\) or \(|s-b_A|^{1/2}G(s)\) near its endpoint, with \(G\) real analytic there. For a repeated block, \(j_A=-\ell_A(\ell_A+m_A-2)\) for some integer \(\ell_A\ge0\), since the angular slices in that block lie in the corresponding spherical-harmonic eigenspace. Taylor expansion in the vanishing block and homogeneous spherical-harmonic decomposition show that the nonzero powers in its radius are \(\ell_A,\ell_A+2,\ldots\). Thus along a fixed block direction and fixed remaining coordinates \(f(s)=|s-b_A|^{\ell_A/2}G(s)\) with analytic \(G\) near the endpoint. Here changes in the other block radii are analytic in \(s\); the endpoint lies inside \(E\) except for the separate radial endpoint \(s=0\), where \(f=0\) and the eigenfunction is smooth up to the wall.

These descriptions give \(Wff'\to0\) at each endpoint and integrability of \(W(f')^2\) and \(WHf^2\). In particular a double pole requires \(m_A\ge2,\ell_A\ge1\) and the most singular integrand is \(O(|s-b_A|^{m_A/2+\ell_A-2})\); a singleton has only a simple pole, and even in the odd case \(W(f')^2=O(|s-b_A|^{-1/2})\). Thus
\(\int WH f^2=\int W(f')^2>0\). Equality would make the nonzero slice constant, hence \(H\) zero on the interval, impossible since \(H(s)\sim\lambda^2/(4s)\) at infinity.

Let \(d_A\in\{0,1,2\}\) be the actual pole order of \(H\) at \(b_A\) and \(D=\sum_A d_A\). A double pole is strictly negative on both of its sides, because its coefficient is \(j_A/4<0\). A simple pole is negative on one side. Choose positive witnesses \(h_j\) in the \(k-1\) bounded angular intervals and \(h_k\) in \((b_k,0)\), in increasing order. For \(j\ge2\), the sign changes between the positive witnesses \(h_{j-1},h_j\) and the adjoining sides of the pole at \(b_j\) force at least \(d_j\) distinct zeros. At the first pole, if \(d_1=2\) there is one more zero between \(b_1\) and \(h_1\); if \(d_1=1\) none is needed. The possibility \(d_1=0\) itself is impossible: the negative value at very negative \(s\) and the positive \(h_1\) would give another zero with no intervening pole, already exceeding the degree \(D-1\). That degree is exact by \(H(s)\sim\lambda^2/(4s)\) when the denominator is \(\prod_A(s-b_A)^{d_A}\). It follows that **all** numerator roots \(r_\ell\) lie in \((b_1,0)\), and
\[
 H(s)=\frac{\lambda^2}{4}\,
       \frac{\prod_{\ell=1}^{D-1}(s-r_\ell)}
            {\prod_A(s-b_A)^{d_A}}>0\qquad(s\ge0).
 \tag{4}
\]
The empty-product case \(D=1\) is included.

## 3. Uniform exterior continuation of the eigenfunctions

Take the radial solution of (3) with \(R(0)=0,\ R'(0)=1\). For any fixed \(S>0\), (4) gives \(H(s)\le C_S\lambda^2\) and \(H(s)\ge c_S\lambda^2 s^{D-1}\) on \(0\le s\le S\); the constants are uniform in the joint mode since \(D\le2k\) and all the roots are in \((b_1,0)\). For \(s\le\delta=\lambda^{-1}\) (large \(\lambda\)), the first-order system for \((\lambda R,R')\) costs at most a fixed factor since its matrix has norm \(O(\lambda)\). For \(s\ge\delta\), put \(\mathcal E=R'^2+H R^2\). Since \(M>0\) and (4) gives \(H'/H\le(D-1)/s\), one has \(\mathcal E'\le((D-1)/s)\mathcal E\). Thus \(\mathcal E(s)\le C(s/\delta)^{D-1}\), giving a polynomial-in-\(\lambda\) bound for \(R\) on \([0,S]\) (and boundedly many low modes can be absorbed in the constant).

For \(y\in\partial E\) the global radial chart is \(x_i=\sqrt{(s+a_i)/a_i}\,y_i\). Indeed \(\sum x_i^2/(s+a_i)=1\), and the other roots are constant along this path: \(\sum x_i^2/(v+a_i)=1+(s-v)\sum y_i^2/(a_i(v+a_i))\). This is a real-analytic collar for small negative \(s\), and a diffeomorphism \((0,\infty)\times\partial E\) onto the exterior, by uniqueness and simplicity of the last confocal root. In this chart extend \(u\) by \(R(s)g(y)\), where \(g=\partial_s u|_{s=0}\). This equals the original eigenfunction on the inner collar by the radial ODE, first off the coordinate degeneracies and then everywhere by continuity. The formula is smooth on the entire exterior, including coincident angular coordinates. It satisfies \((\Delta+\lambda^2)u=0\) there: in local coordinates on \(\partial E\), apply the pulled-back operator to \(R(s)g(y)\). For each fixed \(y\) the result is real analytic in \(s\) (the chart and metric are analytic in \(s\), and the needed tangential derivatives of \(g\) are fixed). It vanishes on the small negative interval, so it vanishes for all \(s\ge0\).

For an \(L^2(E)\)-normalized mode, standard smooth-boundary Dirichlet elliptic estimates and Sobolev embedding give a bound polynomial in \(1+\lambda\) on its \(C^1(\overline E)\) norm. Together with the radial transfer, this gives \(\|\widetilde u\|_{L^\infty(K)}\le C_K(1+\lambda)^C\) for every compact \(K\subset\mathbb R^p\), uniformly over all joint modes. This is the quantitative ingredient needed to pass from individual eigenfunctions to the cylinder.

## 4. The cylinder

Expand \(h(\cdot,z)\) in the above Dirichlet basis on each slice. Smooth Dirichlet boundary regularity locally in \(z\) and Green's identity give \(f_n''=\lambda_n^2 f_n\) for each coefficient. For two slices \(z_1<z_2\) in \(I\), their \(L^2\) norms bound \(f_n\) at either end uniformly in \(n\), so on a compact inner interval \(|f_n(z)|\le C e^{-\delta\lambda_n}\) for some \(\delta>0\). The eigenvalue count up to frequency \(\lambda\) is polynomial, e.g. by Weyl's law or Dirichlet comparison with an enclosing cube. The sums \(f_n(z)\widetilde u_n(x')\) therefore converge uniformly on compact sets past the wall, and each summand is harmonic. The resulting harmonic function agrees with the original by the transverse \(L^2\) identity and continuity, and is unique by analytic continuation. For \(I=\mathbb R\), a globally harmonic function real-complexifies to an entire function by complexifying its Poisson formula on arbitrarily large real balls (each kernel is holomorphic on a complex ball of a fixed fraction of the real radius). The interval case \(p=1\) also follows directly by repeated flat reflection.
