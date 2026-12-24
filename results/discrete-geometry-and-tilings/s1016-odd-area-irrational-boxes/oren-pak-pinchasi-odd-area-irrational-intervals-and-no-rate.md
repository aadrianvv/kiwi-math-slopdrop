# Odd area of two equal intervals: exact rational threshold, every irrational, no uniform rate

## Results and prior scope

For \(a>1\), put \(T_a=[0,1)\cup[a,a+1)\). For odd \(N\geq1\), let \(A_N(a)\) be the infimum of the length of the symmetric difference of \(N\) translates of \(T_a\), and \(\mathrm{OA}(T_a)=\inf_{N\ {\rm odd}} A_N(a)\). Repetitions are allowed; padding by coincident pairs therefore identifies the infimum for \(N\) with that for at most \(N\) odd translates. If distinct translation vectors are required, perturb such pairs, preserving the infimum.

* If \(a=p/q>1\) is reduced, \(\mathrm{OA}(T_a)=2/q\). The exact first odd budget attaining \(2/q\) is \(M(p,q)\), given below.
* **For every irrational \(a>1\), \(\mathrm{OA}(T_a)=0\).** With \(p/q>1\) any reduced approximation,
\[
   \frac2N\leq A_N(a),\qquad
   A_N(a)\geq\frac2q-2N|a-p/q|,\qquad
   A_N(a)\leq\frac2q+2(q-1)|a-p/q|\quad(N\geq M(p,q)).
\]
In particular \(A_N(a)=O_a(N^{-1/2})\) for bounded partial quotients. In the other direction **there is no common decay rate**, even for \(a\in(1,2)\): given any positive \(r(N)\to0\) on the odd integers, some fixed irrational \(a\in(1,2)\) has \(A_N(a)/r(N)\) unbounded.
* These statements about the infinite-budget value transfer to two unit squares separated along a side, and to Cartesian products as specified below. The question whether any convex body has zero odd area, the unit disk, and the sharp optimal rate for a fixed bounded-type irrational are not addressed.

[Oren–Pak–Pinchasi, *On the Odd Area of Planar Sets*, DCG 55 (2016), pp. 715–724, preprint Theorem 3 and Corollary 2, Theorem 4, and §3](https://www.math.ucla.edu/~pak/papers/odd_area.pdf#page=5) already give the value \(2/q\) in the rational case, with a much larger upper estimate for the necessary number of copies. Their zero example uses one exceptionally fast rational approximation scheme (Theorem 4, preprint p. 8). Section 3 asks about the finite-budget decay rate for shapes with zero odd area. The new comparison uses the endpoints of the compressed *single* interval, not the number of copies of the input set. Targeted searches by author, title, and exact two-interval wording located no matching all-irrational result or finite-budget threshold. [Steinerberger 2026](https://arxiv.org/abs/2606.08337) disproves \(\mathrm{OA}(\text{unit disk})=\pi\), not the positivity question or the interval assertions here.

## 1. Rational model, with the exact first attainable budget

Write \(\oplus\) for parity sum and \(X\) for translation by \(1/q\). Over \(\mathbb F_2\), in the \(1/q\)-mesh, the cell pattern of \(T_{p/q}\) is
\[
 P_{p,q}(X)=(1+X^p)(1+X+\cdots+X^{q-1})
           =\frac{(1+X^p)(1+X^q)}{1+X}.
\]
For an arbitrary family of \(N\) real translations, fix almost any point \(x\) modulo \(1/q\) and restrict to the fiber \(x+(1/q)\mathbb Z\). Each translated pair contributes a monomial translate of this same cell pattern. The output on the fiber is \(P_{p,q}Q_x\) for an odd-weight Laurent polynomial \(Q_x\) with at most \(N\) terms, since coinciding monomials cancel in pairs. Conversely any such polynomial gives an actual family of translates on the mesh, attaining its output weight on almost all fibers. Thus, writing \(\operatorname{wt}\) for the number of nonzero coefficients,
\[
 A_N(p/q)=\frac1q\,\min\{\operatorname{wt}(P_{p,q}Q): Q\in\mathbb F_2[X,X^{-1}],\ 
                           \operatorname{wt}(Q)\leq N,\ \operatorname{wt}(Q)\text{ odd}\}.
\]
The product is nonzero and has even weight, so this is at least \(2/q\).

The coprimality of \(p,q\) gives \(\gcd(1+X^p,1+X^q)=1+X\), so their least common multiple is \(P_{p,q}\). Therefore \(P_{p,q}\mid(1+X^k)\) if and only if \(p,q\mid k\), equivalently \(pq\mid k\). Indeed, \(1+X^m\mid1+X^k\) if and only if \(m\mid k\), by reducing the exponent modulo \(m\). In characteristic two the multiplicity at \(1\) of \(1+X^m\) is \(2^{v_2(m)}\); the multiplicity for \(P_{p,q}\) is \(2^{v_2(pq)}\) since one of \(p,q\) is odd. It follows that
\[
 Q_0(X)=\frac{1+X^{pq}}{P_{p,q}(X)}
\]
is an odd-weight polynomial. If an odd-weight \(Q\) gives output of weight two, that output is \(X^u(1+X^k)\) and necessarily \(k=b\,pq\) for an odd integer \(b\geq1\) (by comparing multiplicities at \(1\)). Its unique multiplier is \(X^uQ_0(X)(1+X^{pq}+\cdots+X^{(b-1)pq})\). The terms in these shifted copies of \(Q_0\) have disjoint support, since \(\deg Q_0<pq\). Thus the least possible number of translations is precisely \(M(p,q)=\operatorname{wt}(Q_0)\), and \(A_N(p/q)=2/q\) if and only if \(N\geq M(p,q)\).

For explicit evaluation, \(M(p,1)=1\). If \(q\geq2\), take \(r\in\{1,\ldots,q-1\}\) with \(rp\equiv1\pmod q\) and \(h=(rp-1)/q\). Then
\[
 M(p,q)=(q-r)h+r(p-h) \ \leq\ 2p\,\min(r,q-r)+1.
\]
To see this, note that \((1+X^q)Q_0=(1+X)\sum_{j=0}^{q-1} X^{jp}\). For each start exponent \(jp\), the unique other endpoint in its residue class modulo \(q\) is \(j'p+1\), \(j'\equiv j-r\pmod q\). Their distances in steps of size \(q\) are \(h\) when \(j\geq r\) and \(p-h\) otherwise. In that residue class division by \(1+X^q\) produces exactly the finite run of monomials between the two endpoints, with that many terms; residues are disjoint. The inequality follows from \(h=(rp-1)/q\) and \(p-h=((q-r)p+1)/q\), bounding the expression first by \(2pr\) and also by \(2p(q-r)+1\). Alternatively the coarser bound \(M(p,q)\leq pq\) follows directly from \(\deg Q_0<pq\).

## 2. Endpoint-stable transfer to an irrational

Let \(I=[0,1)\) and apply \(Q_0\) to \(I\) with the same shift \(1/q\), denoting the resulting parity sum by \(H\). The identity
\[
   (1+X^q)Q_0=(1+X)\sum_{j=0}^{q-1}X^{jp}
\]
exactly says that \(H\) consists of the \(q\) intervals of length \(1/q\) starting at \(j p/q\), \(0\leq j<q\). For example one can cancel \(1+X\) in the polynomial algebra and use \(1+\cdots+X^{q-1}\) for the cell pattern of \(I\). These intervals are disjoint since \(p/q>1\).

For the same odd family of \(M(p,q)\) translates of \(T_a\), the output is \(H\oplus(H+a)\). At \(a=p/q\), interior intervals match exactly and the two end intervals remain. At \(a=p/q+\delta\), pair the \(q-1\) interior intervals as before. Each interval/shift symmetric difference has length at most \(2|\delta|\); the two unpaired intervals have combined length \(2/q\). This proves the claimed upper bound. In particular convergents \(p_j/q_j\) of any irrational \(a>1\) give \(A_{M(p_j,q_j)}(a)<4/q_j\) for all sufficiently large \(j\), using \(|a-p_j/q_j|<1/(q_jq_{j+1})\). Hence the infinite-budget odd area is zero. This argument only pays for \(q-1\) compressed interval pairs, even when \(Q_0\) has order \(q^2\) terms.

For \(q_j\geq2\) the usual determinant identity \(p_jq_{j-1}-p_{j-1}q_j=\pm1\) gives \(\min(r,q_j-r)=\min(q_{j-1},q_j-q_{j-1})\leq q_{j-1}\), hence \(M(p_j,q_j)=O_a(q_jq_{j-1})\). In particular \(M(p_j,q_j)\leq C_a q_j^2\) for large \(j\). If the partial quotients are bounded, choose the largest denominator \(q_j\leq\sqrt{N/C_a}\); its ratio to the next denominator is bounded below away from zero. It gives \(A_N(a)=O_a(N^{-1/2})\) on all large odd budgets.

## 3. Lower bounds and arbitrarily slow convergence

For any given family of \(N\) shifts, replacing the second interval by its shift from \(a\) to \(p/q\) changes the final parity set in length by at most \(2N|a-p/q|\). Taking infima and using the rational bound proves \(A_N(a)\geq 2/q-2N|a-p/q|\).

For the universal \(2/N\) estimate, let \(H\) now be the parity sum of the \(N\) copies of \([0,1)\) (one for each shift). Periodization modulo one has parity one almost everywhere, so \(|H|\geq1\). On each \(a\)-lattice fiber \(y+a\mathbb Z\), each interval contributes at most one occupied site, and \(H\) has at most \(N\) occupied sites. If the sequence of sites is not empty, \(H\oplus(H+a)\) has at least two occupied sites there, since a finite nonempty zero–one sequence has a first rise and a last fall. Thus on each fiber its count is at least \(2/N\) times the number of \(H\)-sites. Integrating over \(y\in[0,a)\) proves \(|H\oplus(H+a)|\geq (2/N)|H|\geq2/N\).

To show that no common upper decay modulus exists, build an infinite simple continued fraction in \((1,2)\), with \(p_j/q_j\) its successive convergents. Once \(p_j/q_j\) is fixed, select an increasing odd \(N_j\geq M(p_j,q_j)\) with \(j\,r(N_j)<1/q_j\). Pick the next partial quotient so large that \(q_{j+1}>4N_j\). This is compatible with every later digit. The resulting irrational \(a\) has \(|a-p_j/q_j|<1/(4N_jq_j)\) at each such step. The two bounds give \(A_{N_j}(a)>3/(2q_j)>j r(N_j)\). If desired, impose \(q_{j+1}>q_j^j\) at the same steps; this makes the example Liouville. The bounds also describe actual plateaus near \(2/q_j\) whenever \(N\geq M(p_j,q_j)\) and \(N q_j|a-p_j/q_j|\) is small. This is not a matching asymptotic for every fixed irrational.

## 4. Product interpretation

For bounded measurable sets \(S,B\) in separate Euclidean factors, \(\mathrm{OA}(S\times B)=\mathrm{OA}(S)\mathrm{OA}(B)\). Indeed, for any odd family of translates of the product, the second-factor points with an odd number of active translates of \(B\) have measure at least \(\mathrm{OA}(B)\); horizontal fibers over these points have measure at least \(\mathrm{OA}(S)\), giving the lower bound. Conversely the Cartesian product of two finite odd families is an odd family and its parity indicator factors as the product of the two parity indicators, giving the reverse bound by infima. In particular a unit interval has odd area one by periodization modulo one, so two unit squares separated along a side by the gap \(a-1\) have the same infinite-budget odd area as \(T_a\). The horizontal constructions carry directly to the squares for the upper bounds; the equality concerns their infinite-budget value, not any assertion about the finite-budget optimum when also permitting vertical motion.
