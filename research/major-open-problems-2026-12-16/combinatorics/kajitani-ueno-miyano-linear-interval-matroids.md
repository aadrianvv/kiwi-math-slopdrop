# Cyclic basis ordering for matroids with linear interval quotas

Research draft, December 18, 2026. The class in this note uses **nonwrapping intervals of one linear order** for its quota description; the asserted basis ordering is cyclic and generally different from that linear order.

**Theorem.** Let \(M\) be a matroid on \(E\), with \(n=|E|\) and rank \(r\ge1\). Suppose there is a linear order of \(E\) and a family of ordinary intervals \(I\) in that order, with integer upper quotas \(c_I\), such that an \(r\)-element subset \(B\) is a basis if and only if \(|B\cap I|\le c_I\) for every such \(I\). Then \(M\) admits an ordering of \(E\) around a circle in which every \(r\) consecutive elements form a basis if and only if
\[
 r\,|S|\le n\,r_M(S)\qquad(S\subseteq E).
\tag{1}
\]
The same conclusion holds for the duals of these matroids. In particular, this proves the Kajitani–Ueno–Miyano conjecture for all laminar matroids and all lattice path matroids, for arbitrary \(n,r\), without a coprimality condition. For every \(1\le w\le r_M(E)\), if the rank-\(w\) truncation has such an interval quota presentation, (1) with \(r\) on the left replaced by \(w\) is equivalent to cyclic orderability with every \(w\)-window independent. This includes the original \(w\)-window formulation for laminar matroids.

**Exact prior and limits.** The conjecture is posed, with arbitrary independent-window width \(w\), in [Kajitani–Ueno–Miyano, *Ordering of the elements of a matroid such that its consecutive \(w\) elements are independent*, Discrete Math. 72 (1988), 187–194](https://doi.org/10.1016/0012-365X(88)90209-9); the published abstract states the density conjecture separately from the linear-order theorem. [Van den Heuvel–Thomassé, JCTB 102 (2012), 638–646](https://arxiv.org/abs/0912.2929) established the coprime case and weighted circular arboricity. [McGuinness, EJC 31(4) (2024), Paper 4.9](https://arxiv.org/abs/2308.12239) proved the paving case; [Bérczi–Jánosik–Mátravölgyi, EJC 33(1) (2026), Paper 1.20](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v33i1p20) settled split matroids decomposable into disjoint bases. [Fletcher, 2026, v2](https://doi.org/10.5281/zenodo.22698709) covers all rank three with divisible ground size, with Lean; the usual coprime result completes rank three. The tight-set reduction in §2 is a general mechanism also used in Fletcher's paper; the strict-case interval permutation is the point here. Targeted primary-text and direct repository searches found no source specifically covering the stated linear-interval class, though only the original 1988 abstract (not the full classification of its early cases) was accessible in this check. The family in §4 is outside the cited coprime, paving, rank-three, and disjoint base-decomposition ranges. Ordinary interval constraints are more restrictive than the cyclic interval constraints of general positroids; in particular this argument does not prove the conjecture for every positroid.

## 1. One-sided rounding at a fixed window width

Identify the input linear order with \(0,1,\ldots,n-1\). Fix a width \(1\le r\le n\). Write \(g=\gcd(n,r)\), \(L=n/g\), \(R=r/g\) and \(\rho=r/n=R/L\). Assign input element \(qL+t\), \(0\le q<g\), \(0\le t<L\), to output position
\[
 p(qL+t)=q+tr\pmod n.
\tag{2}
\]
Within each \(q\), these are all the positions congruent to \(q\) modulo \(g\), in a different order; thus \(p\) is a bijection. We claim that for every input interval \(I=[u,v)\subseteq[0,n)\) and every output interval \(J=\{a,a+1,\ldots,a+r-1\}\bmod n\),
\[
 |p(I)\cap J|\le \lfloor\rho\,|I|\rfloor+1.
\tag{3}
\]

For all integers \(x\), \(1_J(x\bmod n)=\lfloor(x-a)/n\rfloor-\lfloor(x-a-r)/n\rfloor\). Telescoping along an input block gives the number in \(J\) from the first \(t\) places of block \(q\) as
\[
 \left\lfloor \rho t+\phi_q\right\rfloor,\qquad
 \phi_q=\big\{(q-a-r)/n\big\}.
\tag{4}
\]
Each full block contributes \(R\). If the endpoint is \(v=n\), take \(q_v=g,\ t_v=0\); in the associated prefix formula \(gR+\lfloor\phi_g\rfloor=n\rho\) one can take \(\phi_g=\phi_{q_u}\), as the fractional part does not affect this zero-length prefix. Otherwise the standard endpoint decomposition \(u=q_uL+t_u,\ v=q_vL+t_v\) gives
\[
 \phi_{q_v}-\phi_{q_u}\le(q_v-q_u)/n<1/L.
\]
Indeed taking fractional parts can only decrease this difference when the unreduced argument increases by less than one. Applying \(\lfloor A\rfloor-\lfloor B\rfloor\le\lceil A-B\rceil\) to the two prefixes yields
\[
 |p(I)\cap J|
 \le \left\lceil \rho(v-u)+(\phi_{q_v}-\phi_{q_u})\right\rceil
 \le \lfloor\rho(v-u)\rfloor+1.
\]
Here the fractional part of \(\rho(v-u)\) is a multiple of \(1/L\) not exceeding \(1-1/L\); the last inequality also holds for the special \(v=n\) convention. The empty interval is immediate. The asserted bound is one-sided and uses a **linear** input interval.

## 2. Strict density and exact tight-set splitting

Necessity of (1) is the usual average: each element is in \(r\) of the \(n\) output windows, while a window that is a basis uses at most \(r_M(S)\) elements of \(S\). For sufficiency, in every quota replace \(c_I\) by \(r_M(I)\) if desired: the latter is at most \(c_I\) and no basis is lost. If (1) is strict at every nonempty proper \(S\), then for each such quota the integer \(c_I\) is strictly greater than \(\rho |I|\). Thus (3) satisfies every quota, and the empty and full interval are harmless. This gives the required cyclic ordering via (2), with no separate finite case.

Induct on the ground size for nonstrict density. If \(\varnothing\ne S\ne E\) is tight, then
\[
 n_1=|S|=g_1 L,\quad r_1=r_M(S)=g_1 R,\quad
 n_2=|E\setminus S|=(g-g_1)L,\quad r_2=r-r_1=(g-g_1)R
\]
with \(0<g_1<g\). Both \(M|S\) and \(M/S\) have density bound (1) at the same ratio \(\rho\): for the restriction this is inherited, and for \(X\subseteq E\setminus S\) subtract the equality for \(S\) from \(r_M(S\cup X)\ge\rho|S\cup X|\). They inherit interval-quota base presentations in the induced linear orders. For the restriction, hold a fixed basis \(D\) of \(M/S\): a size-\(r_1\) subset \(B\subseteq S\) is a basis of \(M|S\) exactly when \(B\cup D\) is a basis of \(M\). The quota for \(I\) becomes the quota \(c_I-|D\cap I|\) on \(I\cap S\). A fixed basis of \(M|S\) gives the analogous statement for \(M/S\). Intersecting an ordinary interval with any subset still gives an interval in the subset's induced order.

Take the inductive circular orders on the two parts. In the common circle of \(n\) positions, fill the slots with residues \(0,\ldots,g_1-1\pmod g\) by the first order, and the remaining slots by the second, preserving the cyclic order within both parts. Every \(r=gR\) positions contain precisely \(R\) of each residue, so each \(r\)-window intersects the first part in a consecutive \(r_1\)-window of its induced order and the second in a consecutive \(r_2\)-window. The assertion about consecutive windows holds even across the common wrap, since deleting the other slots from a cyclic interval leaves a cyclic interval of the remaining slots. A basis of the restriction together with a basis of the contraction is a basis of \(M\), completing the induction. Ground size \(1\) and the free case \(r=n\) are automatic.

The dual statement follows because the complement of an \(r\)-window is an \((n-r)\)-window, and
\[
 r_{M^*}(S)-(1-\rho)|S|=r_M(E\setminus S)-\rho\,|E\setminus S|.
\]
A rank-zero dual has the empty basis convention. For width \(w\), apply the result to the truncation, whose rank at \(S\) is \(\min(w,r_M(S))\); the truncation's density bound is equivalent to \(w|S|\le nr_M(S)\), since \(w|S|\le nw\) always.

## 3. Two consequences of the presentation

* In [Fife–Oxley, *Laminar matroids*](https://www.math.lsu.edu/~oxley/LaminarMatroids_revised.pdf), independence is described by upper quotas on a laminar family. Put the family in a rooted inclusion tree, add \(E\) and singleton leaves if needed, then take a depth-first leaf order. Every quota set is an ordinary interval. This also presents every truncation by simply requiring size \(w\) of a basis.
* In [Bonin–de Mier–Noy, *Lattice path matroids*, Theorem 3.3](https://web.mat.upc.edu/marc.noy/uploads/2013/05/LP-matroids.pdf), a basis encodes positions of the north steps of a path between two bounding lattice paths. At each prefix of the input order, the number of north steps lies between the two bounding counts for that prefix. Upper prefix bounds are ordinary interval quotas; lower prefix bounds become upper **suffix** quotas because the total is \(r\). This proves the basis-ordering assertion. No arbitrary-width statement for this class is needed here unless its truncation has an indicated presentation.

## 4. An unbounded-rank family beyond the listed earlier scopes

For any integer \(k\ge3\), let \(|E|=5k\), use a nested pair \(A\subset F\) of sizes \(4,5k-6\), with capacities \(2,2k-2\), and truncate to rank \(2k\). These define a laminar matroid \(M_k\), with the two inner quota counts individually attainable. Its density bound can be checked without any general polyhedral characterization: for any subset \(S\), the maximal allowed size of its intersection with \(F\) is
\[
 \min\big(2k-2,\ |S\cap(F\setminus A)|+\min(2,|S\cap A|)\big)\ge(2/5)|S\cap F|.
\]
Then adding the outside elements and truncating at \(2k\) still gives \(r_{M_k}(S)\ge(2/5)|S|\). Here \(r=2k\ge6\), \(n/r=5/2\), and \(\gcd(n,r)=k\); neither the paving nor the coprime or integer-base-partition hypothesis holds. The restriction on \(A\) is \(U_{2,4}\), so the family is not binary/graphic. Its dual is not paving either: removing the six outside elements drops rank to \(2k-2\), so a nonempty cocircuit of size at most six exists, while the dual rank is \(3k>6\).

## 5. What fails for arbitrary cyclic quota sets

A stronger universal permutation claiming (3) simultaneously for **cyclic** input intervals is already impossible at \((n,r)=(9,3)\). The following standalone Python 3 check is exhaustive (rotation of input labels allows fixing the first output label to \(0\)); it is an obstruction only to this uniform rounding device, not a counterexample to any matroid conjecture.

~~~python
from itertools import combinations, permutations
n, r = 9, 3
tests = [({(a+j) % n for j in range(ell)}, (r*ell)//n+1)
         for a in range(n) for ell in range(1,n)]
ok = {frozenset(B) for B in combinations(range(n),r)
      if all(len(I.intersection(B)) <= bound for I,bound in tests)}
assert len(ok) == 21
for tail in permutations(range(1,n)):
    w = (0,) + tail
    ww = w + w
    assert any(frozenset(ww[j:j+r]) not in ok for j in range(n))
print("PASS: 21 allowed triples; all 40320 anchored cyclic permutations excluded")
~~~

For the exact *cyclic* interval base description of positroids, see [Ardila–Rincón–Williams, Proposition 5.6](https://people.math.harvard.edu/~williams/papers/positroid-ncpartitions.pdf).
