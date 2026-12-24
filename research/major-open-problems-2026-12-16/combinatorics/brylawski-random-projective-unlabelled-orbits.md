# Uniform unlabelled matroids in the Brylawski random regimes

Companion to [hyperplane reconstruction of random projective matroids](brylawski-random-projective-hyperplane-reconstruction.md). For every fixed \(q\) and \(\min(n,N-n)\ge C_qr\), a uniformly chosen **isomorphism type** of simple rank-\(r\), \(n\)-element \(\mathrm{GF}(q)\)-representable matroid is hyperplane-reconstructible with failure probability at most \(e^{-c_q\min(n,N-n)}\). Constants can be enlarged or reduced. This differs from choosing one representation uniformly. It uses global orbit weights and still makes no assertion about unrestricted binary matroids.

## 1. Stabilizer mass of a fixed-size random subset

Write \(N=|\operatorname{PG}(r-1,q)|\), \(m=\min(n,N-n)\), and \(G=P\Gamma L(r,q)\). For a uniform \(n\)-subset \(S\), its stabilizer also stabilizes the complementary subset, so work with a uniform \(m\)-subset. For \(m\ge C_q r\) we claim
\[
 \mathbb E(|G_S|-1)\le e^{-c_qm}.                                             \tag{1}
\]
If \(m>q^{r/2}\), the disjoint-orbit-pair argument of the main note applies in the full ambient space: a nonidentity semilinear collineation moves \(\Omega_q(N)\) points, so a fixed matching of consecutive nontrivial orbit pairs has that size. Under Bernoulli sampling with parameter \(m/N\), invariance has probability at most \(e^{-\Omega_q(m)}\); conditioning on the mode \(m\) costs at most \(N+1\). Summing over \(|G|=q^{O(r^2)}\) gives (1).

Suppose \(m\le q^{r/2}\). A collineation with \(F\) fixed points has invariant-subset polynomial \((1+z)^F\prod_\mathcal C(1+z^{|\mathcal C|})\), over its moved cycles \(\mathcal C\) of length at least two. When \(F\ge2m\), set \(\rho=m/(F-m+1)\). Choosing full cycles of total length \(L\) costs at most a factor \(\rho^L\) relative to \(\binom Fm\), because \(\binom F{m-L}/\binom Fm\le\rho^L\). Thus the fraction of fixed-size subsets invariant under this collineation is at most
\[
 \frac{\binom Fm}{\binom Nm}\,\prod_\mathcal C(1+\rho^{|\mathcal C|})
 \ \le\ (F/N)^m\,\exp(N\rho^2/2).                                           \tag{2}
\]
For a nonidentity linear collineation whose largest eigenspace has rank \(r-k\), \(1\le k\le r/8\), its other eigenspaces have total dimension at most \(k\). Thus \(F/N\le q^{-k}(1+o(1))\) uniformly in this range; also \(F\ge\Omega_q(q^{r-k})\), so \(F\ge2m\) eventually and \(N\rho^2=O_q(mq^{-r/4})\). There are at most \((q-1)q^{2rk}\) such collineations, since for some scalar \(\lambda\in\mathrm{GF}(q)^\times\) their representing matrix minus \(\lambda I\) has rank \(k\) and factors as an \(r\)-by-\(k\) times a \(k\)-by-\(r\) matrix. Their summand from (2) is at most \(q^{-km/2}\). Taking \(C_q\) large, the sum over \(k\ge1\) is \(e^{-\Omega_q(m)}\).

All other nonidentity collineations have \(F=O_q(q^{7r/8})\). For a linear map this follows by bounding each of its at most \(q-1\) projective eigenspaces. For a nontrivial field automorphism \(\sigma\), work in the span of its projectively fixed points, choose a basis of such fixed points and use the coordinate equations \(\sigma(x_i)=c_i x_i\) after projective normalization, as in the main note. The count is \(O_q(q^{r/2})\) even if that span is proper. Evaluate the invariant-subset polynomial at \(z=(m/N)q^{r/16}<1\). Its value is at most \(\exp[Fz+Nz^2/2]=e^{o(m)}\). Since \(\binom Nm\ge (N/m)^m\), its normalized coefficient at \(m\) is at most \(q^{-rm/16}e^{o(m)}\). This beats the remaining \(q^{O(r^2)}\) maps when \(C_q\) is large. This proves (1).

## 2. Choosing types rather than representations

Take the \(G\)-invariant good event in the main proof (spanning, rigid distinct codimension-two cards, and the listed representability or completion properties). Burnside weighting gives, for its complement,
\[
 \frac{\#\{\text{bad }G\text{-orbits}\}}{\#\{\text{all }G\text{-orbits}\}}
     =\frac{\mathbb E[|G_S|\mathbf1_{\rm bad}]}{\mathbb E|G_S|}
     \le \mathbb P(\mathrm{bad})+e^{-c_qm}.                                  \tag{3}
\]
This is simply the identity that every orbit's size times its stabilizer order is \(|G|\).

Two good subsets with isomorphic matroids are in the same \(G\)-orbit. The main definition of a good subset includes that the full rank-\(r\) representation is 3-connected and has a \(\operatorname{PG}(2,q)\)-minor, by the simultaneous sprinkling of §3. Geelen–Whittle therefore extend its isomorphisms to ambient semilinear maps, so the assertion is valid for every fixed field \(q\), not just binary and ternary.

The good orbits consequently give distinct reconstructible rank-\(r\) matroid types. Every simple rank-\(r\) type over \(\mathrm{GF}(q)\) has a projective subset realization, so the number of types with no good realization is at most the number of bad orbits. Combining these statements with (3) proves the asserted uniform-unlabelled estimate. This does not require that every bad type have a unique representation, nor does it count the nonspanning bad orbits as rank-\(r\) types.
