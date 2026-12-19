# Simultaneously strongly exposed projections in a Hilbert space

**Affirmative answer to Andrew Eberhard's problem at Variational Analysis Down Under (2018), [preprint §4](https://arxiv.org/pdf/1806.01163#page=3), [published account §5, p. 433](https://doi.org/10.1007/s10957-018-1399-x).** The question asks whether, for two compact convex sets in a Hilbert space, a common point can be chosen so that the residual from each of its two metric projections strongly exposes the corresponding projection. The answer holds for any finite number of sets. In fact compactness and convexity can both be dropped, retaining boundedness and norm closedness. This is not a statement that the different projection points coincide.

## 1. The compact case in one maximization

Let \(C_1,\ldots,C_m\) be nonempty compact subsets of a real Hilbert space \(H\), fix \(a>1\) and \(b\in H\), and maximize over the compact product the function
\[
  \Phi_b(p_1,\ldots,p_m)
     =a\|z\|^2-\sum_{i=1}^{m}\|p_i\|^2+2\langle b,z\rangle,
  \qquad z=\sum_{i=1}^m p_i.
\]
Write \(p_i\) for the maximizing points and put \(x=b+az\). Replacing just \(p_i\) by \(q\in C_i\) yields
\[
  0\ge \Phi_b(p_1,\ldots,q,\ldots,p_m)-\Phi_b(p_1,\ldots,p_i,\ldots,p_m)
    =2\langle x-p_i,q-p_i\rangle+(a-1)\|q-p_i\|^2. \tag{1}
\]
In particular
\[
 \|x-q\|^2-\|x-p_i\|^2\ge a\|q-p_i\|^2.
\]
Thus \(p_i\) is the unique nearest point of \(C_i\) to \(x\), even without convexity. It is also strongly exposed by \(x-p_i\), with the explicit quadratic gap in (1). For nonsingleton \(C_i\), the normal \(x-p_i\) is nonzero by (1). If there are singleton sets and nonzero normals are required there too, take \(b\) sufficiently far from zero; \(z\) and all the \(p_i\)'s stay in fixed bounded sets. The zero-dimensional case with singleton sets is vacuous if strong exposure is defined only by uniqueness and convergence of maximizing sequences.

## 2. Arbitrary norm-closed bounded sets

Let the sets \(C_i\) instead be nonempty norm-closed and bounded. The conclusion (1) still holds for any \(a>1\), with \(b\) arbitrarily close to any prescribed \(b_0\in H\). Form the bounded norm-closed aggregate set
\[
 A=\overline{\left\{\left(z,a\|z\|^2-\sum_i\|p_i\|^2\right):
       p_i\in C_i,\ z=\sum_i p_i\right\}}\ \subset H\times\mathbb R.
\]
Strongly exposing linear directions are norm dense for a closed bounded subset of a Hilbert space (a special case of the Bourgain–Stegall principle; an elementary proof is in §3). Choose such a direction for \(A\) close to \((2b_0,1)\). Its last coordinate is positive, so after dividing by it the direction is \((2b,1)\) with \(b\) as close to \(b_0\) as desired. Consequently any maximizing sequence of product tuples for \(\Phi_b\) has norm-convergent sums \(z_n=\sum_i p_{i,n}\). It remains to show that this does not lose attainment through cancellation between coordinates of those tuples.

Write \(\epsilon_n=\sup \Phi_b-\Phi_b(p_{1,n},\ldots,p_{m,n})\to0\). Fix \(i\). For two tuples in the sequence, swap their \(i\)-th points, and compare the objective at each swapped tuple with that at the original. Their total gain is at most \(\epsilon_n+\epsilon_k\). With \(d=p_{i,k}-p_{i,n}\), direct expansion gives this same total gain as
\[
  2a\bigl(\|d\|^2+\langle z_n-z_k,d\rangle\bigr).
\]
Since \(z_n\) is norm Cauchy and \(d\) is bounded, this forces every \((p_{i,n})_n\) to be norm Cauchy. Norm closedness gives a limiting tuple in the original product, and continuity gives a true maximizer. Applying (1) finishes the stronger theorem.

In particular the common points are relatively dense: choose any center \(c\) and radius \(R\) containing \(\sum_i C_i\). For a desired location \(y\), choose \(b_0=y-ac\). The construction gives a common point within \(aR+\eta\) of \(y\) for any prescribed \(\eta>0\), retaining the quadratic gap with coefficient \((a-1)/2\). The restriction to finite families is necessary in general: in \(\mathbb R^2\), take the centered unit segments in a countable dense set of directions. For any \(x\), some segment direction \(u\) has \(|\langle x,u\rangle|<1\); its projection is an interior point of that segment, and its normal exposes the entire segment.

## 3. Elementary Hilbert support-direction lemma

For a nonempty closed bounded subset \(D\) of a Hilbert space, the directions \(v\) for which \(\langle v,\cdot\rangle\) strongly attains its maximum on \(D\) form a dense \(G_\delta\). Here is a short slice proof, so the extension uses no variational principle as a black box. Let \(M\ge1\) bound the norms in \(D\), put \(h(v)=\sup_{p\in D}\langle v,p\rangle\), and set \(D(v,\gamma)=\{p\in D:\langle v,p\rangle>h(v)-\gamma\}\). For each \(\varepsilon>0\), the condition that some such slice has diameter less than \(\varepsilon\) is open: \(|h(v)-h(w)|\le M\|v-w\|\) permits a smaller \(w\)-slice inside a fixed \(v\)-slice.

To prove density near \(v\), put \(L=\lim_{\gamma\downarrow0}\sup_{p\in D(v,\gamma)}\|p\|^2\), and take \(\tau=\varepsilon/3\). Choose \(\nu>0\) so that \(\sup_{D(v,\nu)}\|p\|^2<L+\tau^2/8\). Take \(t>0\) with \(tM\) less than the desired perturbation and \(2tM^2<\nu/4\). Choose \(p\in D\) satisfying \(\|p\|^2>L-\tau^2/8\) and \(h(v)-\langle v,p\rangle<\min(\nu/4,t\tau^2/16)\), which is possible by the definition of \(L\). Set \(w=v+tp\) and \(0<\gamma<\min(\nu/4,t\tau^2/16)\). For \(q\in D(w,\gamma)\) we have \(\langle w,q-p\rangle>-\gamma\), hence \(q\in D(v,\nu)\) by the choice of constants and \(|t\langle p,q-p\rangle|\le2tM^2\). It follows that
\[
 -\gamma<\langle w,q-p\rangle
 \le t\tau^2/16+\tfrac t2\bigl(\tau^2/4-\|q-p\|^2\bigr).
\]
Thus \(\|q-p\|<\tau\), and the \(w\)-slice has diameter less than \(\varepsilon\). Baire gives a dense \(G_\delta\) of directions with arbitrarily small slices. Any maximizing sequence for such a direction is norm Cauchy, and closedness gives its unique limit in \(D\).

**Priority.** The support-direction lemma is classical; compare [Stegall, *Optimization of functions on certain subsets of Banach spaces* (1978)](https://doi.org/10.1007/BF01351389) and his later [*Optimization and differentiation in Banach spaces*](https://www.sciencedirect.com/science/article/pii/0024379586903149). The contribution is the coupled objective with the shared residual and the exchange argument that transfers norm attainment on aggregate sums back to all components. A targeted search for the exact stated Eberhard problem and simultaneous strong exposure by projection residuals did not locate a prior solution.