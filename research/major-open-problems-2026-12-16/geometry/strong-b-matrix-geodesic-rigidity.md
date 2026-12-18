# The unique minimum-volume matrix interpolation in the strong (B) inequality

Research draft, 18 December 2026. This is a classification for arbitrary linear paths, not a solution of the log-Brunn–Minkowski conjecture or of the (B) conjecture for general even log-concave measures.

## 1. Statements

For positive definite real matrices \(P,Q\), write
\[
 P\#_\theta Q=P^{1/2}(P^{-1/2}QP^{-1/2})^\theta P^{1/2},
 \qquad 0<\theta<1.
\]
Let \(\nu\) be any rotationally invariant probability on \(\mathbb R^d\), \(d\ge2\), other than \(\delta_0\), and \(T_0,T_1,T_\theta\) invertible real matrices. Suppose that for every origin-centered full-dimensional ellipsoid \(E\)
\[
 \nu(T_\theta E)\ \ge\ \nu(T_0 E)^{1-\theta}\nu(T_1 E)^\theta. \tag{1}
\]
Then
\[
 |\det T_\theta|\ \ge\ |\det T_0|^{1-\theta}|\det T_1|^\theta. \tag{2}
\]
If equality holds in (2), then necessarily
\[
 B_\theta=B_0\#_\theta B_1,\qquad
 B_i=T_i^{-1}T_i^{-\mathsf T}. \tag{3}
\]
Conversely, if \(\nu\) has the strong (B) property for symmetric generators, (3) implies (1) for every origin-symmetric convex body. In particular every pair \(T_0,T_1\) has a unique minimum-volume interpolation satisfying (1), up to left orthogonal multiplication. Here minimum volume means the least common factor \(|\det T_\theta|\) by which every reference body is dilated, not volume among ellipsoids drawn from some varying reference set.

Thus, for such a \(\nu\) and a continuous path \(T:J\to\mathrm{GL}_d(\mathbb R)\) on a real interval with \(\log|\det T(t)|\) affine, the following are equivalent: \(t\mapsto\nu(T(t)K)\) is log-concave for every origin-symmetric convex body; the midpoint version holds just for centered ellipsoids; and, for one (hence any) \(a\in J\),
\[
 T(t)=O(t)e^{(t-a)H}T(a),\qquad H=H^{\mathsf T},\ O(t)\in\mathrm O(d). \tag{4}
\]
In fact, for full log-concavity rather than just midpoint testing, the characterization does not require path continuity. In \(d=1\) the determinant-affine version is immediate from absolute scalars and the assumed ordinary (B) property.

For \(\mu=C_\#\nu\), \(C\) invertible, replace \(T\) throughout the shape criterion by \(C^{-1}T\). If \(\nu\) has strong (B), for a one-parameter group \(T(t)=e^{tS}\) one equivalently has
\[
 \boxed{\quad t\mapsto \mu(e^{tS}K)\text{ is log-concave for every }K=-K
 \quad\Longleftrightarrow\quad C^{-1}SC\text{ is normal.}\quad} \tag{5}
\]
The body quantifier here runs through full-dimensional symmetric convex bodies. The (B) property is understood in multiplicative form at possible zero masses.

## 2. Thin ellipsoids and a bounded-drift test

The law of a radial random vector \(X\) can be represented by \(RU\), with \(R\ge0\) independent of a uniform unit vector \(U\). This follows also by applying an independent Haar-distributed rotation to \(X\). Put \(F(r)=\Pr(|X_1|\le r)\) for \(r>0\). In dimension \(d\ge2\), \(|U_1|\) has no atoms and its distribution function is bounded below by \(c_d\min(r,1)\). By using a bounded interval of radii with positive mass, this gives \(F(r)\ge c\min(r,1)\) for some \(c>0\). Moreover \(F\) is continuous on \((0,\infty)\) by conditioning on \(R\), and \(F(r)<1\) for at least one \(r>0\) since \(\Pr(R>0)>0\).

For a unit vector \(u\), exhaust the slab \(\{x:|\langle x,u\rangle|\le\delta\}\) up to the two boundary hyperplanes by the ellipsoids
\[
 \frac{\langle x,u\rangle^2}{\delta^2}
 +\frac{|P_{u^\perp}x|^2}{L^2}\le1,\qquad L\uparrow\infty.
\]
The boundary hyperplanes still have zero \(\nu\)-mass after each \(T_i\), by continuity of the marginal at strictly positive arguments. Thus (1) holds for these slabs. Their image masses are \(F(\delta/|T_i^{-\mathsf T}u|)\).

We use an elementary all-scales fact: if \(G(s)=\log F(e^s)\), and for real \(a,b,c\)
\[
 G(s-b)\ge (1-\theta)G(s-a)+\theta G(s-c)\qquad(s\in\mathbb R),
\]
then \(b\le(1-\theta)a+\theta c\). Otherwise a random variable \(Y\) taking \(b-a,b-c\) with probabilities \(1-\theta,\theta\) has strictly positive mean \(m\). For iid copies \(Y_j\), iteration gives \(G(s)\ge\mathbb E G(s+\sum_{j=1}^N Y_j)\). The latter tends to zero: on \(\sum Y_j\ge Nm/2\) this follows from \(G\uparrow0\), and on the complement the total negative contribution tends to zero since the probability is exponentially small by the bounded-step Chernoff estimate and \(-G(s+\sum Y_j)\le C_s(1+N)\). This contradicts \(G(s)<0\) for some \(s\). In particular no differentiability or regularly varying density at the origin is required.

Apply this to \(a=\log |T_0^{-\mathsf T}u|\), \(b=\log |T_\theta^{-\mathsf T}u|\), and \(c=\log |T_1^{-\mathsf T}u|\), then square. By homogeneity, for every real \(u\)
\[
 u^{\mathsf T}B_\theta u
 \ \le\ (u^{\mathsf T}B_0u)^{1-\theta}(u^{\mathsf T}B_1u)^\theta. \tag{6}
\]

## 3. Matrix rigidity and the converse

By congruence in (6), make \(B_0=I\), then orthogonally diagonalize \(B_1=\mathrm{diag}(\lambda_j)\). The new \(B_\theta\) has \(j\)-th diagonal entry at most \(\lambda_j^\theta\). Hadamard's inequality gives \(\det B_\theta\le\prod_j \lambda_j^\theta\) in these coordinates, proving (2) on restoring the congruence. In the case of equality every positive diagonal entry is maximal and equality in Hadamard forces \(B_\theta\) diagonal. Undoing the transformations proves (3).

For sufficiency set \(W_i=T_i T_0^{-1}\), so \(W_0=I\), and replace \(K\) by \(T_0 K\). The induced congruence \(B_i\mapsto T_0 B_i T_0^{\mathsf T}\) sends the geometric mean to the geometric mean: a normalization factor mapping \(B_0\) to \(I\) differs from \(B_0^{-1/2}\) by a left orthogonal factor, which preserves positive powers. Thus (3) now means \((W_\theta^{\mathsf T}W_\theta)^{1/2}=P^\theta\), where \(P=(W_1^{\mathsf T}W_1)^{1/2}\). Left orthogonal polar factors do not affect radial measure. The known strong (B) inequality for the symmetric generator \(\log P\) proves (1) for all symmetric convex bodies.

For the path consequence, (3) at all midpoints and path continuity first give the same equality at all dyadic weights, hence at all weights in each compact subinterval: the geometric-mean path between two fixed endpoints obeys the same midpoint recursion, seen by congruence to powers of one matrix. For full log-concavity, directly use all weights instead. Fix \(a<b\) and normalize \(T(a)=I\) by the right change above. Then \(B(t)=B(b)^{(t-a)/(b-a)}\) on \([a,b]\); for \(t>b\) use \(b\) as a weighted interior point of \([a,t]\) and take an SPD power root. For \(t<a\) use \(I=B(t)\#_\lambda B(b)\) with \(\lambda=(a-t)/(b-t)\). The defining identity gives \(B(t)^{-1}=(B(t)^{-1/2}B(b)B(t)^{-1/2})^\lambda\), so \(B(b)=B(t)^{1-1/\lambda}\), proving the same power formula there. The singleton interval is trivial. Polar decomposition now proves (4), with \(H=-\log B(b)/(2(b-a))\); the forward direction of strong (B) proves its converse.

In the generator case conjugate by \(C\) and write \(M=C^{-1}SC=H+J\), \(H=(M+M^{\mathsf T})/2\), \(J=(M-M^{\mathsf T})/2\). The determinant is automatically log-affine. At \(t=0\) the first derivative of \(e^{tM^{\mathsf T}}e^{tM}\) identifies the symmetric exponent in (4) as \(H\). Its second derivative must be \(4H^2\), whereas direct differentiation gives \(4H^2+2[H,J]\), so \([H,J]=0\), exactly normality. Conversely this commutator condition gives \(e^{tM}=e^{tJ}e^{tH}\), and the skew factor is orthogonal. For a real symmetric \(S\), normality of its conjugate (which has real spectrum) is equivalent to symmetry of the conjugate, hence to \([S,CC^{\mathsf T}]=0\).

## 4. Sources and overlap

- Cordero-Erausquin, Fradelizi and Maurey, [*A Gaussian correlation inequality for symmetric convex sets*](https://annals.math.princeton.edu/2004/160-3/p07), Annals 160 (2004), prove standard Gaussian strong (B); use their positive case, not a new proof.
- Cordero-Erausquin and Rotem, [*Improved log-concavity for rotationally invariant measures of symmetric convex sets*](https://arxiv.org/abs/2111.05110), Theorem 1, give strong (B) for every radial probability density proportional to \(e^{-w(|x|)}\) with \(w\) nondecreasing and \(s\mapsto w(e^s)\) convex. They explicitly give the equivalent sufficient self-adjointness condition after an elliptical change of coordinates. Thus all these measures are within the iff classification here. The argument in §2 applies even to arbitrary radial probabilities without the strong property and proves a necessity only for those.
- Cordero-Erausquin and Rotem, [*Several results regarding the (B)-conjecture*](https://webusers.imj-prg.fr/~dario.cordero/Docs/articles/B-note-gafa.pdf), Theorem 6, give Gaussian failures of strong (B) arbitrarily close to the standard Gaussian, via thin boxes and second variation. Kalantzopoulos, [*Commutativity in a Poincaré-Type Inequality*](https://arxiv.org/abs/2610.07248), Theorems 1 and 3, gives the exact commuting/noncommuting characterization for Gaussian covariance and a symmetric generator (orthogonally reduce to the diagonal generator; links his variance inequality to the second variation in Lemma 4). Thus that symmetric-Gaussian special case is already known, not part of the novelty. His characterization uses boxes (indeed with axes near coordinate alignment), a distinct useful strengthening not claimed here. The new portions are the determinant bound and minimum-volume geodesic characterization for arbitrary matrix interpolations, and the exact normality condition for nonsymmetric generators, across the whole indicated radial/elliptical class. A targeted search for the strong (B) inequality along matrix geometric means, affine determinant and nonsymmetric matrix paths found no exact prior for those portions.
