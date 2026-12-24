# Gaussian fluctuations of the Wiener-sausage surface area in every dimension at least four

**Research draft, 19 December 2026.** This answers the surface-area part of [Spodarev's 2009 question, *Limit Theorems in Stochastic Geometry*, slide 35](https://www.uni-ulm.de/fileadmin/website_uni_ulm/mawi.inst.110/mitarbeiter/spodarev/publications/folien_Lviv.pdf#page=35), for every \(d\ge4\). [Spodarev’s later slides](https://www.uni-ulm.de/fileadmin/website_uni_ulm/mawi.inst.110/mitarbeiter/spodarev/publications/folien_Wiener.pdf#page=41) explicitly restate the topological boundary-area version. It is about fluctuations, not the previously known first-order mean and almost-sure equivalent. No assertion is made for \(d=2,3\) or for lower intrinsic volumes.

## 1. Statement and earlier results

Let \(B\) be standard Brownian motion in \(\mathbb R^d\), so each coordinate has variance \(t\), and set
\[
  \mathcal S_t(r)=\mathcal H^{d-1}\bigl(\partial (B[0,t]+\overline B(0,r))\bigr).
\]
Here \(\partial\) is the topological boundary of the closed parallel set, exactly the area convention in the question. For \(d\ge4\) there is a constant \(0<\sigma_d^2<\infty\) such that, writing \(\omega_{d-1}\) for the area of the unit sphere and \(\mu_d=(d-2)^2\omega_{d-1}/2\),
\[
 \frac{\operatorname{Var}(\mathcal S_t(1))}{t}\longrightarrow\sigma_d^2,
 \qquad
 \frac{\mathcal S_t(1)-\mu_d t}{\sqrt t}\ \Longrightarrow\ N(0,\sigma_d^2).
                                                                             \tag{1}
\]
The mean differs from \(\mu_d t\) by \(O_d(\log(2+t))\) for \(d=4\), and \(O_d(1)\) for \(d\ge5\). Equivalently, on the unit time interval,
\[
 r^{2-d}\bigl(\mathcal S_1(r)-\mu_d r^{d-3}\bigr)
   \Longrightarrow N(0,\sigma_d^2),\qquad
 r^{4-2d}\operatorname{Var}(\mathcal S_1(r))\longrightarrow\sigma_d^2
 \quad(r\downarrow0).
                                                                             \tag{2}
\]
[Rataj–Schmidt–Spodarev (2009)](https://www.uni-ulm.de/fileadmin/website_uni_ulm/mawi.inst.110/mitarbeiter/spodarev/publications/BMWiener.pdf) calculated the mean and its leading small-radius behavior. [Honzl–Rataj (2012), (1.3) and Corollary 4.1](https://dml.cz/bitstream/handle/10338.dmlcz/142041/CzechMathJ_62-2012-1_5.pdf#page=8) proved the almost-sure leading equivalent for \(d\ge3\), not the fluctuation limit. [Berezhkovskii–Bezrukov (2011), (3.7)](https://pmc.ncbi.nlm.nih.gov/articles/PMC3258286/) give a separate three-dimensional \(t\log t\) variance calculation via differentiation of a volume-moment asymptotic; we do not use or extend that calculation. The surface result here does not differentiate any volume limit or assume positive reach, smooth boundary, or equality with perimeter.

## 2. A deterministic local bound and the cost of merging

For arbitrary compact \(A\subset\mathbb R^d\), write \(K_A=A+\overline B(0,1)\) and \(F(A)=\mathcal H^{d-1}(\partial K_A)\). In every unit cube \(Q\),
\[
               \mathcal H^{d-1}(\partial K_A\cap Q)\le C_d.                \tag{3}
\]
Partition \(Q\) into finitely many subcubes of diameter at most \(1/8\) and cover the unit sphere by finitely many caps of Euclidean radius \(1/8\). Every boundary point \(x\) has \(\operatorname{dist}(x,A)=1\) and at least one nearest point \(a_x\in A\), giving a unit vector \(u_x=x-a_x\). In a subcube, assign \(x\) to a cap containing such a vector, or use overlapping pieces indexed by the caps. For \(x,y\) in the same piece, the inequalities \(|y-a_x|\ge1\) and \(|x-a_y|\ge1\) give, with \(v=y-x\),
\[
 u_x\cdot v\ge-\tfrac12|v|^2,\qquad
 u_y\cdot v\le\tfrac12|v|^2.
\]
If \(u\) is the cap center, \(|u\cdot v|\le (1/8+1/16)|v|\). The orthogonal projection to \(u^\perp\) is therefore injective on the piece, with uniformly Lipschitz inverse. Its projected set is bounded, so its Hausdorff measure, and hence that of the piece, is uniformly bounded. This proves (3) for the entire topological boundary, even when the carrier or the boundary is wild.

Let \(A,C\) be two compact carriers. The boundary of \(K_A\cup K_C\) is contained in the union of their boundaries; every point of \(\partial K_A\setminus K_C\) still contributes to the union boundary, and similarly with the two sets exchanged. Their two exposed portions are disjoint. Since \(K_A\cup K_C=K_{A\cup C}\),
\[
 \begin{split}
 0\le \Delta(A,C)&:=F(A)+F(C)-F(A\cup C)\\
 &\le \mathcal H^{d-1}(\partial K_A\cap K_C)
       +\mathcal H^{d-1}(\partial K_C\cap K_A)\\
 &\le C_d\#\{z\in\mathbb Z^d:A\cap B(z,R)\ne\varnothing,\
                            C\cap B(z,R)\ne\varnothing\},                 \tag{4}
 \end{split}
\]
for a fixed large \(R=R(d)\), by covering with unit cubes and using (3). These statements require neither negligible seam curvature nor any differentiability in the radius. The surface functional is measurable: the offset is a continuous compact-set operation, and its compact boundary hits an open set iff some rational ball contained in that set hits both offset and complement. Hausdorff measure of compact sets is Borel by finite rational open covers. By (3), a Brownian path of bounded time has a surface area with finite moments of all fixed orders, dominated by a constant times the number of cubes in a ball of radius \(2+\sup|B_s|\).

## 3. Uniform second moment for the merge cost

For two independent Brownian paths starting at zero, of lengths at most \(T\ge1\), let \(N_T\) be the number of their common enlarged-range cubes in (4). A bound on the probability to hit \(B(z,R)\) within time \(T\), from any point in \(B(w,R)\), is
\[
  g_T(z-w)=C(1+|z-w|)^{2-d}\exp\bigl(-c|z-w|^2/(1+T)\bigr).                \tag{5}
\]
The same bound with \(w=0\) holds from zero. For separation larger than \(4R\), after a hit before \(T\) the conditional expected occupation of \(B(z,2R)\) by time \(T+1\) is bounded below by a positive constant, by the Markov property and Brownian continuity. Bounding that occupation by the Gaussian heat kernel and integrating from \(0\) to \(T+1\) gives (5); the bounded separations are absorbed by \(C\). In the same way, the infinite-horizon hit is at most \(C(1+|z-w|)^{2-d}\).

For one path, hitting both balls centered at \(z,w\) by time \(T\) has probability at most
\[
        g_T(z)g_T(w-z)+g_T(w)g_T(z-w),
\]
by ordering their first hitting times and using the Markov property. Coincident or overlapping balls cause no problem since bounded separations have \(g_T\ge1\) after enlarging \(C\). Applying independence to the two paths and then \((a+b)^2\le2a^2+2b^2\) shows
\[
 \mathbb E N_T^2\le 4\left(\sum_z g_T(z)^2\right)^2,\qquad
 \|N_T\|_2\le C\,\ell_d(T),\qquad
 \ell_d(T)=
 \begin{cases}\log(2+T), & d=4,\\1,&d\ge5.\end{cases}                      \tag{6}
\]
The last summation integrates the radial power \(r^{3-d}\) up to order \(\sqrt T\), with a Gaussian tail. For adjacent intervals of a single Brownian path, translation to their common endpoint and reversing the earlier interval produce exactly two independent Brownian paths from zero. Thus their surface merge has centered \(L^2\) norm at most \(C\ell_d(T)\), where \(T\) may be the total length or any larger value. Its mean satisfies the same bound.

## 4. Convergence of variance and central limit theorem

Write \(X_t=\mathcal S_t(1)-\mathbb E\mathcal S_t(1)\). Splitting Brownian motion at time \(t\) expresses \(X_{2t}\) as a sum of two independent copies of \(X_t\), minus a centered merge cost. By (6),
\[
 \left|\frac{\|X_{2t}\|_2}{\sqrt{2t}}-\frac{\|X_t\|_2}{\sqrt t}\right|
        \le \frac{C\ell_d(2t)}{\sqrt{2t}}.
\]
This is summable along dyadic \(t\), so \(\|X_{2^j}\|_2/\sqrt{2^j}\) converges to a finite \(\sigma_d\).

For arbitrary \(t\) and fixed dyadic \(m\), take \(M=\lfloor t/m\rfloor\) consecutive full blocks of length \(m\), and merge adjacent groups in dyadic levels, allowing a single shorter final group. At level \(j\) each merge uses an interval of length at most \(2^{j+1}m\), and there are at most \(C M/2^j\) merges as long as that level is used. The centered costs at that level are mutually independent: their time intervals are disjoint and each cost is a translation-invariant function of just that interval's Brownian increments. Thus the \(L^2\) norm, divided by \(\sqrt t\), of their total across all levels is at most
\[
  C\sum_{j\ge0}\frac{\ell_d(2^{j+1}m)}{\sqrt{2^j m}}
       \le C\frac{\ell_d(m)}{\sqrt m}.
\]
The leftover interval has centered surface norm bounded in terms of \(m\), and the last merger costs \(O(\ell_d(t))\) in \(L^2\), so both are \(o(\sqrt t)\) for fixed \(m\). We have proved
\[
 \limsup_{t\to\infty}
 \left\|\frac{X_t-\sum_{i=1}^{\lfloor t/m\rfloor}X_m^{(i)}}{\sqrt t}\right\|_2
       \le C\ell_d(m)/\sqrt m,                                               \tag{7}
\]
with independent identically distributed block scores \(X_m^{(i)}\). First apply the independent-sum CLT to this block sum at fixed \(m\), then let dyadic \(m\to\infty\). The limit in distribution is \(N(0,\sigma_d^2)\); (7) and the norm triangle inequality give the variance limit for arbitrary \(t\) as well.

For the centering, \(M(t)=\mathbb E\mathcal S_t(1)\) is nonnegative, locally bounded, and subadditive by (4). Hence \(M(t)/t\to\mu\) as \(t\to\infty\), by dividing a long interval into fixed-size blocks and a bounded remainder. For \(t\ge1\), telescoping the exact means of consecutive equal doublings gives
\[
 0\le M(t)-\mu t
    =\sum_{j\ge0}2^{-j-1}\mathbb E\,\Delta_j
    \le C\ell_d(t),
\]
where \(\Delta_j\) is the merge of two intervals of length \(2^j t\). To identify \(\mu\), Brownian scaling and the Honzl–Rataj almost-sure equivalent give \(\mathcal S_t(1)/t\to (d-2)^2\pi\kappa_{d-2}=\mu_d\) in probability (the distribution is that of \(r^{3-d}\mathcal S_1(r)\) with \(r=t^{-1/2}\)), where \(\kappa_{d-2}\) is the volume of the \((d-2)\)-dimensional unit ball. On the other hand the variance estimate just proved gives \(\mathcal S_t(1)/t-M(t)/t\to0\) in probability. Thus \(\mu=\mu_d\), and the centering error is negligible in (1). Brownian scaling now gives (2).

## 5. The limiting variance is strictly positive

For the unit interval \([i,i+1]\) let \(D_i=B_{i+1}-B_i\) and \(Z_i(s)=B_{i+s}-B_i-sD_i\), \(0\le s\le1\). These bridges are independent of their endpoint increments, with independent pairs \((Z_i,D_i)\) across unit blocks. Fix a small \(\epsilon>0\). Let \(f_L\) be a deterministic continuous piecewise-linear path from zero straight to \(Le_1\) and straight back in unit time. Let \(E_L=\{\sup_s|Z_i(s)-f_L(s)|<\epsilon\}\), \(E_0=\{\sup_s|Z_i(s)|<\epsilon\}\), with probabilities \(p_L,p_0>0\) by the full support of the Brownian bridge in the uniform topology. The test
\[
   \xi_i=\mathbf1_{\{|D_i|\le\epsilon\}}
                 \left(\frac{\mathbf1_{E_L}}{p_L}-\frac{\mathbf1_{E_0}}{p_0}\right)
\]
has conditional mean zero given \(D_i\), finite second moment, and is centered and independent across blocks.

Condition on one endpoint increment \(D_i=b\) with \(|b|\le\epsilon\), translating \(B_i\) to zero. The carrier outside this unit block is the union of a reversed Brownian path from zero and a future Brownian path from \(b\). Their lengths can depend on \(i,t\), but their joint law is the same under both bridge events, and both are independent of the bridge. Under \(E_0\) the block carrier stays inside \(B(0,2\epsilon)\), so its surface is bounded by an absolute dimension-dependent constant by (3). Under \(E_L\) the block carrier is within \(2\epsilon\) of the out-and-back segment, and for every longitudinal coordinate between \(2\epsilon\) and \(L-2\epsilon\) continuity supplies a path point with that coordinate and transverse displacement at most \(2\epsilon\). The projection of its unit sausage onto \(e_2^\perp\) therefore contains a cylinder of length \(L-4\epsilon\) and \((d-2)\)-dimensional base radius \(1-2\epsilon\). The projection of the boundary of any compact solid contains its whole projection, by taking a fiber extremum. Since orthogonal projection is \(1\)-Lipschitz, the surface of the long block is at least \(c_d L\) for large \(L\).

The merge error between that long block and the exterior carrier has expected value bounded uniformly in \(L,i,t,b\). Namely (4) restricts it to the common enlarged cubes in a fixed-width tube along the segment, and the exterior hit probability at longitudinal integer \(k\) is at most \(C_d(1+k)^{2-d}\) by the infinite-horizon form of (5), adding the two exterior paths. There are only \(O_d(1)\) tube cubes per unit longitudinal length, and the sum over \(k\ge0\) is finite for \(d\ge4\). Under \(E_0\) the merge error is nonnegative. Subtract the two conditional anticipated full surfaces: their exterior-only terms cancel; the long case thus exceeds the short case by at least \(c_d L-C_d\), uniformly in the conditioned increments. Take \(L\) large and then fixed. It follows that \(\mathbb E[X_t\xi_i]\ge c_d'>0\) for every full unit interval in \([0,t]\), where the positive constant includes the probability of \(|D_i|\le\epsilon\). By Bessel's inequality for the orthogonal centered tests,
\[
      \operatorname{Var}(\mathcal S_t(1))
        \ge \sum_{0\le i<\lfloor t\rfloor}
                 \frac{(\mathbb E[X_t\xi_i])^2}{\mathbb E[\xi_i^2]}
        \ge c_d''\lfloor t\rfloor.
\]
Together with §4 this proves \(\sigma_d^2>0\).
