# Cameron’s generalized derangement sum can be Borel-summable and negative

**Research draft, 19 December 2026.** A separate boundary to [the polynomial-profile fixed-point law](cameron-oligomorphic-derangements-canonical-fixed-point-law.md), for the same [Cameron homepage Problem 8](https://webspace.maths.qmul.ac.uk/p.j.cameron/oldprob.html). Unlike a case of indeterminate moments, the following ordered-tuple orbit counts are not the factorial moments of **any** probability law. Moreover, a specified classical analytic Borel–Laplace summation of the alternating series gives a strictly negative value.

Let \(X=\mathbb Q/\mathbb Z\) with its natural cyclic order, and let \(G=\operatorname{Aut}(X,\mathrm{cyc})\) act on \(Y=X\sqcup\binom X2\); the sorts are disjoint, and the action on the second is induced from the first. Let \(F_n\) count the orbits of ordered injective \(n\)-tuples from \(Y\), with \(F_0=1\).

**Theorem.** This is an oligomorphic action and the formal series \(\sum_n (-1)^n F_n/n!\) has zero ordinary power-series radius after adding the summation variable. Its ordinary Borel transform \(\mathfrak B(s)=\sum_{n\ge0}(-1)^n F_n s^n/(n!)^2\) is analytic near zero, continues in an open fixed-width neighborhood of \([0,\infty)\), and
\[
  \int_0^\infty e^{-s}\mathfrak B(s)\,ds
       =1-\frac32\log2<0.
\]
There is no probability measure on \([0,\infty)\) whose factorial moments are these \(F_n\), in particular no law supported on the nonnegative integers. The claim is about the Laplace integral of the analytically continued Borel transform in the positive direction; it does not assert an entire Borel transform or ordinary Abel summability in this example.

## 1. Count support orbits by finite rotations

The support of an ordered \(Y\)-tuple is the union of its singleton and two-point entries, as a subset of \(X\). An \(n\)-tuple has support size at most \(2n\). The circular-order group acts transitively on all \(m\)-sets, and the permutation group induced by the setwise stabilizer of any \(m\)-set is the cyclic group \(C_m\) of order \(m\). Indeed, a circular-order-preserving bijection between finite cyclic configurations extends to the whole rational circle by matching the corresponding open arcs by order isomorphisms; the claims for \(m=1,2\) use the same argument. Thus there are finitely many \(Y\)-tuple orbits of each length, and for each support size \(m\ge1\) their count is the finite Burnside average over rotations of a fixed support \([m]\).

Let \(A_{n,m}\) count the ordered injective \(n\)-tuples from \([m]\sqcup\binom{[m]}2\) with full support \([m]\). The identity contributes \(A_{n,m}/m\). A nonidentity rotation has all its cycles of the same length \(d>1\). If it fixes a \(Y\)-tuple pointwise, any support vertex must occur in a fixed singleton or in a fixed two-set. None can occur if \(d>2\). The only remaining element is the unique half-turn for \(m\) even, where the only fixed entries are the \(m/2\) two-point cycles themselves. Full support forces all of them to be present once each, so this occurs exactly when \(m=2n\) and contributes \(n!/(2n)\). Therefore for \(n\ge1\)
\[
       F_n=\sum_{m=1}^{2n}\frac{A_{n,m}}{m}+\frac{n!}{2n}.
       \tag{1}
\]
The term \(A_{n,2n}=(2n)!/2^n\), obtained from perfect matchings with their \(n\) pairs assigned to the ordered positions, already shows \(\limsup(F_n/n!)^{1/n}=\infty\).

## 2. A signed law, and no positive law with the same moments

For \(m\ge1\) write \(T_m=m(m+1)/2\). Give mass \(1/(m2^m)\) to \(T_m\) and additional mass \(1/(2m2^m)\) to \(m\), combining masses at coincident positive integers. Add the atom \(1-\frac32\log2\) at zero, making a signed measure \(\nu\) of total mass one. Its only negative atom is the atom at zero, since
\(\log2=2\sum_{j\ge0}(1/3)^{2j+1}/(2j+1)>2/3\).

For every \(n\ge1\), \((T_m)_n=\sum_{j=1}^{2n}\binom mj A_{n,j}\) by partitioning all ordered distinct tuples according to their supports. The elementary identity
\[
   \sum_{m\ge j}\frac{\binom mj}{m2^m}=\frac1j\qquad(j\ge1)
\]
follows from \(\binom mj/m=\binom{m-1}{j-1}/j\) and the binomial series at \(1/2\). Therefore the first positive part of \(\nu\) contributes the sum in (1), and the second contributes \(n!/(2n)\) by \((m)_n=n!\binom mn\). The mass at zero does not change any positive-degree factorial moment. Hence \(\int(t)_n\,d\nu(t)=F_n\) for every \(n\ge0\).

Write \(\nu=\nu_+-b\delta_0\), \(b=\frac32\log2-1>0\). Suppose a probability measure \(\mu\) on \([0,\infty)\) had the same factorial moments, and hence the same ordinary moments (the falling factorials form a triangular polynomial basis). The probability laws \((\mu+b\delta_0)/(1+b)\) and \(\nu_+/(1+b)\) would have equal moments of all orders. Symmetrize each by replacing a sample \(t\) by \(\pm\sqrt t\) with independent equiprobable sign. Their even moments remain equal and their odd moments vanish. The symmetrized \(\nu_+\) has a finite exponential absolute moment since \(\sqrt{T_m}\le m\) and the atomic weights decay geometrically. The same holds for the other symmetrized law: sum the nonnegative Taylor series of \(\cosh(c\sqrt t)\) for small positive \(c\), using equality of the even moments. Thus the two symmetric laws have equal moment generating functions near zero and are equal, and squaring gives equality of the original normalized laws. This is impossible at zero, since \(\nu_+\) has no atom there and \(\mu+b\delta_0\) has at least mass \(b\).

## 3. Exact negative Borel–Laplace value

Let \(L_m(s)=\sum_{j=0}^m\binom mj(-s)^j/j!\) be the ordinary Laguerre polynomial. The measure \(\nu\) has a finite exponential moment in \(\sqrt m\) against its total variation, as just noted. For small complex \(s\), the absolute sum of the terms of \(L_m(s)\) is at most \(\exp(2\sqrt{m|s|})\): use \(\binom mj\le m^j/j!\) and \((2j)!/(j!)^2\le4^j\) to compare with the even terms of the exponential. This justifies exchange near zero and gives
\[
    \mathfrak B(s)=\int L_m(s)\,d\nu(m).
\]
For \(x\ge0\) the [Laguerre inequality, NIST DLMF 18.14.8](https://dlmf.nist.gov/18.14.E8) gives \(|L_m(x)|\le e^{x/2}\). For the analytic continuation use the exact derivative \(\partial_x^j L_m(x)=(-1)^j L_{m-j}^{(j)}(x)\), which follows also by coefficient differentiation; the same inequality bounds its absolute value by \(e^{x/2}\binom mj\). Taylor expansion at any \(x\ge0\) gives
\[
     |L_m(x+w)|\le e^{x/2+2\sqrt{m|w|}}.
\]
Consequently the signed sum defining \(\mathfrak B\) is normally convergent on disks of a common small radius about every \(x\ge0\), giving one analytic continuation along that ray. On the ray, \(|\mathfrak B(s)|\le \|\nu\|_{\rm TV}e^{s/2}\), so multiplication by \(e^{-s}\) and integration is absolutely convergent and permits exchange with the signed measure. Direct integration of each finite Laguerre expansion gives
\[
    \int_0^\infty e^{-s} L_m(s)\,ds
       =\sum_{j=0}^m(-1)^j\binom mj
       =\mathbf 1_{\{m=0\}} .
\]
This yields the negative value \(1-\tfrac32\log2\) as claimed. The circle group itself acting only on points has the positive fixed-point law from the main theorem; it is adding the induced pair sort that makes this single-statistic interpretation fail.

**Scope and priority.** The original problem and modified-cycle-index/shift perspective are Cameron’s. The finite cyclic orbit count and the Laguerre identities are classical inputs. A search on circular-order oligomorphic actions, the generalized derangement sum and modified cycle-index regularization found no exact prior for the points-plus-pairs counterexample or this negative Borel value. This does not claim that every natural summation prescription on every oligomorphic group is negative or undefined.
