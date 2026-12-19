# Ulam's two rotation races are not asymptotically fair

In [Scottish Book Problem 102(b), printed p.186](https://amarketplaceofideas.com/wp-content/uploads/2024/06/the-scottish-cafe-book-mathematics-with-selected-problems-from-the-new-scottish-book-2ed.pdf#page=199), Ulam compares the first positive \(n\) for which \((na-b)\bmod 2\pi<\varepsilon\) with the first positive \(n\) for which \((na-nb)\bmod 2\pi<\varepsilon\). The problem asks which wins and suggests equal limiting measures. Here the modulus is the nonnegative, **one-sided** residue as written, and angle pairs have normalized Haar measure. Divide all angles and the tolerance by \(2\pi\), so all calculations are on \(\mathbb R/\mathbb Z\).

**Theorem.** For independent uniform rotations \(a,b\), put
\[
  I_\epsilon=\min\{n\ge1:\{na-b\}<\epsilon\},\qquad
  R_\epsilon=\min\{n\ge1:\{n(a-b)\}<\epsilon\}.
\]
There are independent continuous random variables \(I,R\) such that
\((\epsilon I_\epsilon,\epsilon R_\epsilon)\Rightarrow(I,R)\) as \(\epsilon\downarrow0\). Their survival functions \(A(t)=\Pr(I>t)\), \(H(t)=\Pr(R>t)\) are given explicitly below and satisfy \(A(t)\le H(t)\) for every \(t\). In particular
\[
 \lim_{\epsilon\downarrow0}\Pr(I_\epsilon<R_\epsilon)
   =1-\int_0^\infty A(t)\,d(1-H(t))
   \ \ge\ \frac12+\frac{C}{2}-\frac{2C^2}{3}
   \ >\ 0.5575,\qquad C=\frac{6}{\pi^2}.
\]
Thus the fixed-target set has the larger measure at all sufficiently small tolerances. The finite-tolerance transition between the two sets is not classified here. The universal interpretation of the under-specified square-walk comparison in part (a) is also false; see §4.

**Priority.** The [Marklof–Strömbergsson affine-lattice equidistribution theorem](https://arxiv.org/pdf/0706.4395#page=18) supplies the necessary conditional marginal convergence. The explicit distribution of unweighted rotation gaps, which also supplies the affine marginal after integrating their excess lengths, is classical; see [Polanco–Schultz–Zaharescu](https://arxiv.org/abs/1511.09399) for formulas, prior attribution and effective results. We give both marginal derivations in the same Farey coordinates because in those coordinates the strict comparison is pointwise. The new steps are the asymptotic independence in Ulam's coupled race and the opposite-to-fair comparison. A focused search found no prior answer to the literal Ulam race. No result is claimed for a symmetric absolute-distance convention.

## 1. Conditional convergence breaks the coupling

Put \(x=a\) and \(c=a-b\). Then \(x,c\) are independent uniform on the circle, the first race condition is \(\{(n-1)x+c\}<\epsilon\), and the second race depends only on \(c\). For any fixed irrational \(c\), consider the affine lattice of row vectors
\[
 \left(\mathbb Z^2+(0,c)\right)
 \begin{pmatrix}1&x\\0&1\end{pmatrix}
 \begin{pmatrix}\epsilon&0\\0&\epsilon^{-1}\end{pmatrix}
 =\{(\epsilon k,\epsilon^{-1}(kx+j+c)):k,j\in\mathbb Z\}.
\]
Marklof–Strömbergsson, Theorem 5.2 in the cited preprint, applies with \(d=2\), \(M=1_2\), irrational translation vector \((0,c)\), and \(x\) uniform on \([0,1]\). The lattice converges in law to Haar probability on the affine unimodular lattice space. For fixed \(t>0\), apart from \(k=0\) (irrelevant for each fixed irrational \(c\) when \(\epsilon\) is small), \(\epsilon I_\epsilon>t\) is the void event in \((0,t-\epsilon]\times[0,1)\). A bounded rectangle with fixed sides gives a continuity set for its void event: almost surely no affine-lattice point lies on a side, since conditional on the linear lattice its translation is uniform modulo that lattice. Monotone sandwiches by rectangles with right edges \(t\pm\eta\) handle the moving \(t-\epsilon\) edge. Hence \(\Pr_x(\epsilon I_\epsilon>t\mid c)\to A(t)\), independent of the chosen irrational \(c\).

Consequently the conditional probabilities converge in \(L^1(dc)\) by bounded convergence. Multiplying them by the possibly rapidly varying indicator \(1_{\{\epsilon R_\epsilon(c)>s\}}\) shows, for every \(s,t>0\),
\[
 \Pr(\epsilon I_\epsilon>t,\ \epsilon R_\epsilon>s)
   = A(t)\Pr(\epsilon R_\epsilon>s)+o(1).
\]
Thus once the continuous marginal limits are verified, the joint limit is the asserted product. In particular this is not an assumption that the two finite races are independent.

## 2. Farey coordinates give both marginal laws

Write \(\mathcal T=\{(u,v)\in(0,1]^2:u+v>1\}\) and use the measure \(C\,du\,dv/(uv)\) there. It has total mass one, since \(\int_0^1-\log(1-v)\,dv/v=\zeta(2)\).

For adjacent Farey fractions \(a_0/q<a_1/r\) of order \(N\), \(a_1q-a_0r=1\), \(q+r>N\), and \(1\le q,r\le N\). For \(z\) in the gap put \(\delta_1=qz-a_0\) and \(\delta_2=a_1-rz\). They are positive, with \(\delta_1=h/r\), \(\delta_2=(1-h)/q\) and \(h\) uniform on \((0,1)\) conditional on the Farey gap. The minimum positive residue \(\min_{1\le k\le N}\{kz\}\) is \(\delta_1\) for irrational \(z\). In fact write \((k,\lfloor kz\rfloor)=i(q,a_0)+j(r,a_1)\) in the unimodular basis. If the residue \(i\delta_1-j\delta_2\) is positive and \(k>0\), then \(i\ge1\): otherwise positivity forces \(j<0\), making \(k<0\). And \(j\le0\), since \(i,j\ge1\) would give \(k>N\). The lower bound \(\delta_1\) is attained at \(k=q\). Thus the homogeneous survival at \(\epsilon R_\epsilon>t\), with \(N=\lfloor t/\epsilon\rfloor\), is the Farey sum of \((1-\epsilon r)_+/(qr)\).

For the affine marginal use the points \(iz\bmod 1\) for \(0\le i\le N\), with \(N=\lfloor t/\epsilon\rfloor-1\) (for fixed positive \(t\), \(N\ge2\) ultimately). Their circular gaps have lengths \(\delta_1,\delta_2,\delta_1+\delta_2\) with counts \(N+1-q,N+1-r,q+r-N-1\). Here is a direct proof. From \(i\), choose the candidate successor \(i+q\) when \(i+q\le N\), or \(i-r\) when \(i\ge r\); the cases are disjoint. Otherwise \(i+q-r\in[0,N]\) is a candidate with positive clockwise displacement \(\delta_1+\delta_2<1\). The candidates have the indicated lengths and counts. Each distance is at least the true next-point gap, and their sum is \(r\delta_1+q\delta_2=1\), the sum of the actual gaps, so all are exact. A uniform translate \(c\) avoids the target interval of width \(\epsilon\) at all these points with probability equal to the sum of the excesses \((g-\epsilon)_+\) over these gaps. This gives the unconditional marginal because \(x,c\) are independent and uniform.

For fixed \(t>0\), let \(N\to\infty\), \(\epsilon N\to t\). Adjacent Farey gaps have distinct ordered denominator pairs \((q,r)\) ranging over coprime pairs with \(q+r>N\), and gap lengths \(1/(qr)\). (The numerator equation \(a_1q-a_0r=1\) gives the unique pair of neighboring fractions in \([0,1]\) for each such denominator pair.) On subregions away from \(u=0\) and \(v=0\), Möbius inversion gives the Riemann-sum limit with coprime density \(C=\sum_{d\ge1}\mu(d)d^{-2}\): for each fixed \(d\) apply the ordinary Riemann sum on the grid of multiples of \(d\), and bound the tail by \(O(\sum_{d>D}d^{-2})\) for bounded integrands. The contribution with \(q\le\eta N\) to the total gap measure is at most \(\eta/(1-\eta)\), since the at most \(q\) admissible \(r\)'s for that \(q\) have \(r>(1-\eta)N\). The same holds for \(r\le\eta N\). The conditional survival probabilities are bounded by one, so this controls both tails and yields the full limit.

In formulas, define \(H_{u,v}(t)=((1-tu)_++(1-tv)_+)/2\), using symmetry of \(\mathcal T\) to symmetrize the one-sided homogeneous calculation. For \(u\le v\) put \(a_*=1/v\), \(b_*=1/u\), and for uniform random variables on the indicated intervals set
\[
 \begin{split}
 A_{u,v}(t)={}&(1-u)\,\mathbb E(U_{[0,a_*]}-t)_+
      +(1-v)\,\mathbb E(U_{[0,b_*]}-t)_+\\
      &+(u+v-1)\,\mathbb E(U_{[a_*,b_*]}-t)_+ .
 \end{split}
\]
For \(u>v\) exchange them (and use a point mass for a degenerate interval). Indeed the three scaled lengths limit to \(h/v,\ (1-h)/u,\ h/v+(1-h)/u\), so integrating out \(h\) gives these three uniforms. Then the limits are
\[
 H(t)=C\int_{\mathcal T}H_{u,v}(t)\frac{du\,dv}{uv}
     =C\int_0^{\min(1,1/t)}\frac{-\log(1-v)}{v}(1-tv)\,dv,\qquad
 A(t)=C\int_{\mathcal T}A_{u,v}(t)\frac{du\,dv}{uv}.
\]
Both functions are continuous, with value \(1\) at zero and limit zero at infinity, by bounded convergence. They are the marginal survival functions, and §1 now proves the claimed joint convergence. The continuous independent limits put no mass on equality, so the exact limit of the strict win probability is the integral in the theorem.

## 3. Pointwise comparison and a quantitative unfairness gap

For each \(u\le v\), \(A_{u,v}(0)=H_{u,v}(0)=1\) and \(A_{u,v}\) is convex in \(t\). On \(0\le t\le a_*\), \(H_{u,v}\) is linear. For \(a_*\le t<b_*\), when \(u<v\), the first term of \(A_{u,v}\) is zero, the last two are quadratic in \(b_*-t\), and \(H_{u,v}=(b_*-t)/(2b_*)\). Their ratio decreases in \(t\); at the left endpoint it equals
\[
 \frac{A_{u,v}(a_*)}{H_{u,v}(a_*)}
   =(1-v)(b_*-a_*)+(u+v-1)b_* =2-\frac1v \ \le 1.
\]
Above \(b_*\) both vanish. The endpoint comparison and convexity on \([0,a_*]\) give \(A_{u,v}\le H_{u,v}\) there too; for \(u=v\) use the zero values at their common endpoint. Integrating gives \(A\le H\).

For \(0\le t\le1\) there is no clipping of either uniform upper endpoint. The formulas give \(H(t)=1-Ct\) and \(A_{u,v}(t)=1-t+\frac12t^2(u+v-2uv)\). Since \(\int_{\mathcal T}(1/u+1/v-2)\,du\,dv=1\), it follows that \(A(t)=1-t+\frac12Ct^2\). Two independent copies of \(R\) race fairly, so the excess of the limiting fixed-target win probability over \(1/2\) is \(\int_0^\infty(H-A)\,d(1-H)\), at least
\[
   C\int_0^1\left((1-C)t-\frac{C}{2}t^2\right)\,dt
       =\frac C2-\frac{2C^2}3.
\]
This proves the quantitative bound without approximating the full integral.

## 4. The square-walk comparison need not have either universal sign

For part (a), let every moving point in one step receive an independent uniform vector in the radius-\(\delta\) disk, start near the center far enough to avoid the square boundary, and take \(\epsilon=\delta/4\). For initial separation \(r=\delta/2\), the one-mover relative displacement has constant density \(1/(\pi\delta^2)\) on the entire target disk (which does not contain zero). The two-mover difference density is the overlap area of the two displacement disks divided by \((\pi\delta^2)^2\); it is strictly smaller than \(1/(\pi\delta^2)\) at every nonzero displacement. Thus the fixed-point version gives the higher probability. For \(r=3\delta/2\), the same target disk lies entirely outside radius \(\delta\) but inside radius \(2\delta\); the one-mover probability is zero and the two-mover probability is positive. Both examples start outside the target separation and use exactly the same isotropic step law. They refute a universal comparison, not a particular extra specification of random motion absent from the source.
