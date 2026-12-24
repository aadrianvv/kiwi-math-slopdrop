# Stanley's pure-O conjecture for two coprime odd line weights

**Theorem.** Fix coprime odd integers \(3\le p<q\), and set \(N_{p,q}=10(p+1)(q+1)^2\). If a simple rank-three matroid on \(n\ge N_{p,q}\) points has lines of just the two sizes \(p+1,q+1\), then the independence \(h\)-vector of its dual is a pure O-sequence. This holds for every pair of line counts that occurs, without representability and over any coefficient field. It concerns a fixed pair of nonconsecutive even sizes, not arbitrary line sizes or the full corank-three case.

This is a scoped positive case of [Stanley, *Cohen–Macaulay complexes*, 1977, §7, p. 59](https://math.mit.edu/~rstan/pubs/pubfiles/34.pdf#page=9). It extends the stripe method in the [consecutive-size case](stanley-pure-o-dual-consecutive-line-sizes.md), and uses exactly the half-slit device there. The all-uniform cases are already covered in the [uniform companion](stanley-pure-o-dual-steiner-line-matroids.md); assume both sizes occur below. The dual rank is \(n-3\) and its corank is three, so the established [small-rank and corank-two cases](https://arxiv.org/abs/1106.2576) do not imply this. The [Davis half-weight criterion](https://itsdavis.com/solved-conjectures/results/stanley-pure-o-sequence/half/) also does not apply: complements of both lines are proper cyclic flats in the dual, and there exist disjoint lines. Indeed, take a point outside one line; it is on at least \((n-1)/q>q+1\) lines, at most \(q+1\) of which meet that line. The [large-cogirth/dense-flat conditions](https://itsdavis.com/solved-conjectures/results/stanley-pure-o-sequence/flat/) are distinct: restrictions of the dual have nullity at most three, hence positive-rank restrictions have a fundamental cocircuit of size at most four, and the required test-set bound grows quadratically in \(n-3\). A targeted literature and repository check did not locate the following nonconsecutive-weight construction. The size threshold is not asserted sharp.

## 1. Stripe arithmetic and its half integral implementation

Write \(B_p,B_q\) for the line counts by weight, \(r=n-3\), \(C_d(k)=\binom{d-k}{2}_+\), and \(L_d(k)=(d-1-k)_+\). The target count in degree \(r-k\) is the full ternary count less \(B_pC_p(k)+B_qC_q(k)\). To see this, in the face-polynomial expression for the dual independence \(h\)-vector remove the complements lying on a line and having at least three points; they count once. A line of size \(d+1\) contributes
\[
  \sum_{j=3}^{d+1}\binom{d+1}{j} t^{n-j}(1-t)^{j-3}
    =t^{n-d-1}\sum_{a=0}^{d-2}\binom{a+2}{2}t^a .
\]
Indeed, after factoring \(t^{n-d-1}\), multiplying by \((1-t)^3\) gives \(1\) modulo \(t^{d-1}\) by the binomial theorem; the polynomial before this multiplication has degree at most \(d-2\). The identical uniform calculation with size \(n\) gives the full ternary count.

Identify the degree-\(r\) monomials with the triangular sites \((x,y)\), \(x,y\ge0\), \(x+y\le r\). Delete some sites and take the divisors of the remaining degree-\(r\) monomials. A degree-\((r-k)\) site is absent precisely when **all** its degree-\(r\) extensions \((x,y)+(u,v)\), \(u,v\ge0\), \(u+v\le k\), are deleted. The desired purity follows once these erosion counts equal the target deficits.

Choose \(a\) stripes of period \(p\) and \(b\) of period \(q\), with \(pa+qb=n-1\). In a stripe of period \(d\), let \(D\) be the sum of later periods; the local ambient right boundary is \(x+y'\le R=D+d-2\). Use heights \(0\le y'\le d-2\) and leave the guard row \(d-1\). Delete \(u\) full \((d-1)\)-by-\((d-1)\) rectangles, starting at \(x=0,d,\ldots,(u-1)d\), and the remaining diagonal tail from \(x=du\), with \(0\le u\le\lfloor D/d\rfloor\). Guard rows and columns preclude any full extension triangle crossing components. The rectangles contribute \(u L_d(k)^2\). For \(k\le d-2\) the tail has \(L_d(k)\) possible base rows and \(D-du+L_d(k)-y'\) possible bases per row \(y'\). The total erosion is
\[
                   (2u+1) C_d(k)+[D-(d+1)u] L_d(k),                    \tag{1}
\]
and is zero for \(k\ge d-1\).

As in the consecutive-size proof, a desired half-integral total of the rectangle counts of fixed odd period \(d\) can be realized exactly if it does not exceed their integer total capacity. Allocate its floor, leaving a stripe with \(D-du\ge d\); in that stripe's tail restore the slit \(x=R-\gamma\), \(0\le y'\le\gamma\), where \(\gamma=(d-3)/2\). A formerly eroded base hits the slit exactly if its pure horizontal permitted increments hit it. With \(v=x-(R-\gamma-k)\), this is \(0\le v\le k\), \(0\le y'<L_d(k)\), \(v+y'\le\gamma\). The left boundary of the tail cannot interfere because \(D-du\ge d\). Reflection in this rectangle exchanges the two halves, since \(k+L_d(k)-1=d-2=2\gamma+1\). Restoring the slit therefore removes \(L_d(k)(k+1)/2\) bases, exactly the change \(C_d(k)-(d+1)L_d(k)/2\) corresponding to increasing the formal rectangle count in (1) by half.

## 2. Selecting a stripe order

Let \(\mu_p=(p+1)B_p/n\) and \(\mu_q=(q+1)B_q/n\) be the average incidences per point. The possible incidence pairs at individual points lie among the lattice solutions \((a,b)\ge0\) to \(pa+qb=n-1\); consecutive solutions are \((a,b),(a+q,b-p)\). Pair counting gives
\[
               p(p+1)B_p+q(q+1)B_q=n(n-1).                            \tag{2}
\]
For a solution \((a,b)\), let \(I\) be the number of short/long pairs with the long stripe later. Any integer in \([0,ab]\) can be realized by interleaving the two types: choose a nonincreasing list of \(a\) integers in \([0,b]\) summing to \(I\), specifying the numbers of long stripes after the successive short stripes. Then the sums of \(D\) by period are
\[
                    D_p=p\binom a2+qI,\qquad
                    D_q=q\binom b2+p(ab-I).
\]
We want (1) to sum to \(B_dC_d(k)\) for each period \(d\) separately. Thus choose
\[
 I=\frac{(p+1)B_p-a(pa+1)}{2q}
       =\frac{ab}{2}+\frac{n(\mu_p-a)}{2q},\qquad
 U_p=\frac{B_p-a}{2},\qquad U_q=\frac{B_q-b}{2}.                          \tag{3}
\]
These choices give \(D_p=(p+1)U_p\) by substitution, and \(D_q=(q+1)U_q\) by (2). The number \(I\) is an integer: modulo \(2q\), the left side of (2) is \(p(p+1)B_p\); its right side \((pa+qb)(pa+qb+1)\) is \(pa(pa+1)\), because \(b(qb+1)\) is even. Now \(p\) is invertible modulo \(2q\).

The feasible means for a given lattice point \((a,b)\) form the interval \([a-qab/n,a+qab/n]\). Take the two immediate lattice neighbors bracketing the actual \(\mu_p\), or the lattice point itself if equality holds. If the two bracketing candidates are \((a,b),(a+q,b-p)\), their intervals overlap exactly when
\[
                          2a(b-p)\ \ge\ pq+1.
\]
If \(a>0\) and \(b-p>0\), this follows from \(n=pa+q(b-p)+pq+1\) and \(n\ge(q+1)(pq+1)\): one of the positive integers \(a,b-p\) is at least \((n-pq-1)/(2q)\).

At an endpoint with \(a=0\), a point on any short line has short incidence a positive multiple of \(q\), so there are at least \(pq+1\) such active points: the other points on \(q\) short lines through one active point are distinct. Hence \(\mu_p\ge q(pq+1)/n\). This is exactly the lower endpoint of the feasible interval of the next candidate, which has short count \(q\), since \(n=pq+q(b-p)+1\). The endpoint \(b-p=0\) follows identically using long incidences, multiples of \(p\), and \(\mu_q\ge p(pq+1)/n\). Both types occur, so the unsupported endpoint with zero mean is never needed. Thus there is a feasible bracketing solution, with \(a,b>0\), \(|a-\mu_p|\le q\), and \(|b-\mu_q|\le p\).

## 3. Capacity, including rare line types

For a period \(d\) with \(m_d\) stripes the total capacity is at least \(D_d/d-m_d\). For \(d=p\), if \(\mu_p\ge1\) then \(a\le(q+1)\mu_p\) and
\[
 D_p=\frac{n\mu_p-(p+1)a}{2}
        \ \ge\ \frac{a}{2}\bigl(n/(q+1)-(p+1)\bigr)
        \ \ge\ p(p+1)a
\]
by the stated size bound. Therefore \(D_p/p-a\ge D_p/(p+1)=U_p\). The symmetric inequality for \(d=q\) follows when \(\mu_q\ge1\); our bound implies \(n\ge(2q+1)(q+1)(p+1)\). These inequalities do not depend on the chosen interleaving.

At most one of the two means is below one. Suppose first \(0<\mu_p<1\). The least lattice short count is zero (otherwise every point has at least one short line), so the feasible bracketing choice has \(a=q\). Formula (3), together with \(n=pq+qb+1\), gives \(0\le I\le b\). Place \(b-I\) long stripes first, then one short stripe, then the remaining \(I\) long stripes, and then the other \(q-1\) short stripes. This puts all later-long contributions in one short stripe and yields short capacity exactly
\[
     \binom q2+\left\lfloor \frac{qI}{p}\right\rfloor
          =\lfloor D_p/p\rfloor
          =\left\lfloor (1+1/p) U_p\right\rfloor .
\]
If \(U_p\) is integral this suffices. If it is half-integral, it suffices that \(U_p\ge p/2\). Any short line meets at least \((p+1)(q-1)\) other short lines, since every point on it has short incidence at least \(q\), and the lines through distinct points counted this way cannot coincide. Hence \(U_p=(B_p-q)/2\ge p(q-1)/2\ge p/2\). The rare-long case is exactly the interchanged argument, concentrating its inversions \(ab-I\), with \(b=p\) and \(U_q\ge q(p-1)/2\). The other period retains its interleaving-independent capacity.

Finally distribute each integer rectangle total within its individual stripe capacities; for a half-integral total use the slit after distributing the floor. All resulting erosions sum to (1) with zero linear coefficients by (3), giving the desired deficits. The complement is nonempty (a guard row is present as soon as there are at least two stripes), and taking divisors of its top sites proves purity.

For explicit unbounded families within the hypotheses, take line sizes \(4,8\) (weights \(3,7\)). Use four groups of \(8^d\) points, with the lines of \(\operatorname{AG}(d,8)\) inside each group. Label each group by \(\mathbb F_{8^d}\), choose four distinct scalars \(\alpha_i\), and for each \(u,v\in\mathbb F_{8^d}\) use the cross-group block \(\{(i,u+\alpha_i v):1\le i\le4\}\). For each cross-group pair the two equations solve uniquely for \(u,v\), so these blocks together with the internal lines form a pairwise balanced design and its simple rank-three line matroid. This example only illustrates nonvacuity; the proof uses the incidence identities and applies to all matroids in its stated range.
