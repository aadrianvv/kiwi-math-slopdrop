# Hedenmalm's 2010 Dirichlet-symbol exponential integral: exact phases and variance counterexample

## 1. Scope and statements

[Hedenmalm, Oberwolfach Report 49/2010, Special Session §4, printed p. 2871](https://publications.mfo.de/bitstream/handle/mfo/3207/OWR_2010_49.pdf?isAllowed=y&sequence=1#page=59) asks for the boundary growth of
\[
J_r(F)=\int_0^1 \exp\!\left(\frac{|F(re^{2\pi i x})|^2}{L}\right)\,dx,\qquad
L=\log\frac1{1-r^2},
\]
when \(F\) has norm \(<1\) in his \(D_0^{\odot 2}\) space. We use normalized angular measure; unnormalized arclength multiplies \(J_r\) by \(2\pi r\). In the stated norm, a representation \(F=\sum_j t_j f_j g_j\) with two Dirichlet orthonormal bases and \(0\le t_j\le\sigma\) certifies \(\|F\|_{D_0^{\odot2}}\le\sigma\), without requiring the representation to minimize the norm.

Use the permutation family of Zachary Chase, published in [Hedenmalm–Shimorin, Adv. Math. 372 (2020) 107301, Theorem 1.7.3 and §8](https://arxiv.org/pdf/1903.12223#page=21). For each integer \(d\ge3\), it gives explicit symbols \(F_{d,\sigma}\) for \(0\le\sigma<1\), with \(\|F_{d,\sigma}\|\le\sigma\) and asymptotic variance
\[
C=\lim_{r\uparrow1}L^{-1}\int_0^1|F_{d,\sigma}(re^{2\pi i x})|^2\,dx
=\frac{\sigma^2 A_d^2}{\log d},\qquad A_d=\pi-4\arcsin(1/\sqrt{d+1}).
\tag{1}
\]
The variance computation and the permutation are credited prior. The new conclusions concern the square-exponential integral:

1. For \(d\) divisible by four, as \(r\uparrow1\),
\[
J_r(F_{d,\sigma})\longrightarrow\frac1{1-C}\quad(C<1),\qquad
J_r(F_{d,\sigma})\sim \sqrt{\frac{\pi L}{\log d}}\quad(C=1).
\tag{2}
\]
For \(C>1\) the rate is strictly positive and exactly
\[
\lim_{r\uparrow1}\frac{\log J_r(F_{d,\sigma})}{L}
=\frac{1}{\log d}\max_{t\in\mathbb R^2}\!\left(P_d(t)-\frac{|t|^2}{4C}\right)>0,
\tag{3}
\]
where \(P_d\) is the pressure of the circle map \(x\mapsto dx\bmod 1\) for potential \(t\cdot(\cos 2\pi x,\sin 2\pi x)\), defined precisely below. The formula for the rate itself holds for all integers \(d\ge3\) and \(C>0\), without the implication that the three regimes are separated at \(C=1\) for those other \(d\).
2. There are two explicit norm-\(<1\) symbols of the **same** asymptotic variance \(C=997/1000<1\), one with bounded integral tending to \(1000/3\) and one with strictly positive power growth. Thus asymptotic variance alone does not determine boundedness, even within the strict norm ball. Use \(d=28\) and \(d=3\) respectively, with \(\sigma=\sqrt{C\log d}/A_d\).

For instance \(A_{28}>\pi-4/\sqrt{28}>2.2\), so \(A_{28}^2>\log28\): the first inequality uses \(\arcsin x\le x/\sqrt{1-x^2}\) and the last follows already from \(e^4>28\). Thus all three phases in (2)–(3) occur within the requested strict norm ball. In particular the general norm hypothesis does not imply boundedness or subpolynomial growth in \((1-r)^{-1}\). **No universal sharp growth bound, and no identification of \(\sigma\) with the minimizing representation norm, is claimed.**

## 2. Permutation model and Abel cutoff

Let \(b_0=0\), \(b_j=d^j-b_{j-1}-1\), and \(I_j=\{b_{j-1}+1,\ldots,b_j\}\). These partition the positive integers since the intervals are nonempty and \(b_j\to\infty\) (for example \(b_j=d^{j+1}/(d+1)-1/2+c(-1)^j\) with a bounded constant \(c\), or use induction \(b_j\le d^j-1\)). Put \(\pi(k)=d^j-k\) on \(I_j\); reflection exchanges its two endpoints and is a permutation. With bases \(f_k=z^k/\sqrt k\), \(g_k=z^{\pi(k)}/\sqrt{\pi(k)}\), and all \(t_k=\sigma\), the explicit symbol is
\[
F_{d,\sigma}(z)=\sigma\sum_{j\ge1} a_{d,j} z^{d^j},\qquad
a_{d,j}=\sum_{k\in I_j}\frac1{\sqrt{k(d^j-k)}}=A_d+O_d(d^{-j}).
\tag{4}
\]
The last identity is a Riemann sum with normalized endpoints \(1/(d+1)+O_d(d^{-j})\) and \(1-1/(d+1)+O_d(d^{-j})\), over which \([u(1-u)]^{-1/2}\) is smooth. Integrating this function gives \(A_d\).

Let \(N=\lfloor L/\log d\rfloor\), \(\Xi(x)=(\cos2\pi x,\sin2\pi x)\), and identify complex values with two-vectors. For \(\sigma>0\), set \(X_r(x)=F_{d,\sigma}(re^{2\pi i x})/(\sigma A_d)\). Uniformly in \(x,r\) as \(r\uparrow1\),
\[
\left|X_r(x)-\sum_{j=1}^N\Xi(d^j x)\right|\le B_d.
\tag{5}
\]
Indeed the coefficient errors in (4) are summable. Also \(\sum_{j\le N}(1-r^{d^j})\le(1-r)\sum_{j\le N}d^j\le d/(d-1)\), since \((1-r)d^N\le 1\); and \(r^{d^{N+k}}\le \exp(-d^{k-1}/2)\) for \(k\ge1\), because \((1-r)d^{N+k}\ge d^{k-1}/(1+r)\). This also proves (1) directly: the unweighted vector sum has squared mean \(N\) by Fourier orthogonality, and (5) changes this mean by \(O_d(\sqrt N+1)\).

## 3. Pressure: exact uniform finite-length comparison and the local quartic

For real \(t\in\mathbb R^2\) write
\[
Z_N(t)=\int_0^1 \exp\!\left(t\cdot\sum_{j=0}^{N-1}\Xi(d^j x)\right)dx,\qquad
P_d(t)=\lim_{N\to\infty}N^{-1}\log Z_N(t).
\tag{6}
\]
Starting at \(j=1\) gives the same distribution because \(x\mapsto dx\bmod1\) preserves uniform measure. The relevant scalar lacunary pressure and arithmetic carrying effects are known: see [Aistleitner–Gantert–Kabluchko–Prochno–Ramanan, Large deviation principles for lacunary sums, Theorem B and §3.3](https://arxiv.org/abs/2012.05281) and [Frühwirth–Juhos–Prochno, The large deviation behavior of lacunary sums, Theorem B](https://link.springer.com/article/10.1007/s00605-022-01733-x). Here are the pressure facts and uniformities used in the square-exponential calculation.

Let
\[
(\mathcal L_t h)(x)=d^{-1}\sum_{k=0}^{d-1} e^{\,t\cdot\Xi((x+k)/d)}h((x+k)/d).
\]
Then \(Z_N(t)=\int \mathcal L_t^N1\). In the sum over all \(d^N\) inverse branches of the Nth iterate, compare branch by branch at two points \(x,y\in[0,1]\). The sums of potentials differ by at most \(2\pi |t|\,|x-y|\sum_{j=0}^{N-1}d^{j-N}\le 2\pi |t|/(d-1)=B(t)\). Thus
\[
e^{-B(t)}Z_N(t)\le\mathcal L_t^N1\le e^{B(t)}Z_N(t).
\]
Positivity gives \(e^{-B}Z_NZ_M\le Z_{N+M}\le e^B Z_NZ_M\). Apply sub/superadditivity to \(\log Z_N\pm B\) to obtain (6) with
\[
|\log Z_N(t)-NP_d(t)|\le B(t).
\tag{7}
\]
In particular the comparison is uniform on all compact real \(t\) sets and improves to \(o(1)\) when \(t\to0\).

For \(d\ge4\) (hence for \(4\mid d\)) the local expansion is
\[
P_d(t)=\frac{|t|^2}{4}-\frac{|t|^4}{64}+O_d(|t|^5).
\tag{8}
\]
Justifying the interchange of derivatives with (6): on periodic Lipschitz functions the unweighted \(\mathcal L_0^N\) is the equally spaced inverse-grid mean, with residual operator norm \(O(d^{-N})\) on the mean-zero space (an elementary Riemann-sum Lipschitz error in sup norm, and Lipschitz constant decaying by \(d^{-N}\)). Thus \(1\) is isolated simple with complementary spectral radius at most \(1/d\). The family \(\mathcal L_t\) is holomorphic in two complex parameters near zero in this Banach space, by the exponential power series. Fixed resolvent circles, one about 1 and one of radius strictly between \(1/d\) and 1, give the analytic simple eigenvalue \(\lambda(t)\) and its rank-one projection, with a uniform geometrically small residual power on a small complex neighborhood. Consequently \(Z_N(t)=\lambda(t)^N b(t)+O(\kappa^N)\) there, with \(\kappa<\inf|\lambda(t)|\), \(b(0)=1\); shrinking the neighborhood gives an analytic log branch and locally uniform convergence of \(N^{-1}\log Z_N\) to \(\log\lambda\). Taylor derivatives converge.

For the finite sums, products of at most four factors from \(\Xi(d^j x)\) have the same expectations as for independent unit-circle vectors: writing each factor in frequencies \(\pm d^j\), a relation among at most four signed powers must cancel separately at every exponent. Otherwise at the least nonzero exponent of the combined sum, its integer coefficient is a nonzero multiple of \(d\). If \(d=4\) this would already use all four terms with the same sign at that exponent and leave nothing to cancel it; for \(d>4\) it is impossible. The Taylor coefficients through degree four are therefore those of \(N\log \int_0^1 e^{t\cdot\Xi(x)}dx\). The latter one-step expectation is \(1+|t|^2/4+|t|^4/64+O(|t|^6)\) for real \(t\), and taking logarithms gives (8).

If \(4\mid d\), each inverse fiber consists of unions of rotated squares on the unit circle. Put \(R=|t|\). The exponential average on a square is
\((\cosh(R\cos\theta)+\cosh(R\sin\theta))/2\le(\cosh R+1)/2=\cosh^2(R/2)\) by the power series and \(\cos^{2k}\theta+\sin^{2k}\theta\le1\) for \(k\ge1\). The same holds for the full fiber, and positivity of \(\mathcal L_t\) yields
\[
Z_N(t)\le \cosh^{2N}(|t|/2),\qquad
P_d(t)\le2\log\cosh(|t|/2)<\frac{|t|^2}{4}\quad(t\ne0).
\tag{9}
\]
The last strict inequality follows by integrating \(\tanh u<u\) for \(u>0\).

## 4. Square-exponential phases

Set \(c_r=\sigma^2 A_d^2 N/L\), so \(c_r\le C\) and \(c_r=C+O_d(1/N)\). The two-dimensional Gaussian integration identity and Tonelli give exactly
\[
J_r(F_{d,\sigma})=\frac{N}{4\pi c_r}\int_{\mathbb R^2}
e^{-N|t|^2/(4c_r)}W_r(t)\,dt,\qquad
W_r(t)=\int_0^1 e^{t\cdot X_r(x)}dx.
\tag{10}
\]
Use \(c_r>0\) here; \(\sigma=0\) is immediate. From (5) and (7) it follows that
\[
|\log W_r(t)-NP_d(t)|\le (B_d+2\pi/(d-1))|t|.
\tag{11}
\]
Thus the Abel replacement contributes \(\exp(O_d(|t|))\) in the auxiliary moment generating function; in particular it tends to 1 at shrinking saddles, not just to an unspecified bounded multiplier. Uniformly outside any large fixed disk in the \(t\)-plane, the elementary bound \(W_r(t)\le e^{(N+B_d)|t|}\) makes the integrand in (10) at most \(e^{-cN|t|^2}\) for a fixed \(c>0\). On each fixed disk, (11), continuity (all \(N^{-1}\log Z_N\) are \(1\)-Lipschitz) and \(c_r\to C>0\) prove the usual compact Laplace maximum by a small-ball lower bound and a supremum upper bound. Since \(N/L\to1/\log d\), this proves (3) as a rate identity for all \(d\ge3\). For \(4\mid d\) and \(C>1\), its maximum is positive at a small nonzero \(t\) by (8).

For \(4\mid d\), \(0<C<1\), rescale \(t=s/\sqrt N\) in (10). By (8) and (11) the integrand tends to \(\exp\{-(1/C-1)|s|^2/4\}\); (5), (9) and \(c_r\le C\) give an integrable Gaussian majorant with at most an additional \(\exp(B_d|s|)\) factor. The resulting integral with prefactor \(1/(4\pi C)\) is \(1/(1-C)\).

At \(C=1,\ 4\mid d\), use \(t=s/N^{1/4}\). Within \(|t|\le\delta\) for a sufficiently small fixed \(\delta>0\), (8), (11), and \(c_r\le1\) yield a majorant \(\exp(-|s|^4/128+O_d(\delta))\). For each fixed \(s\), \(1/c_r-1=O(1/N)\) causes an exponent change \(O(N^{-1/2}|s|^2)=o(1)\), and the limit is \(e^{-|s|^4/64}\). On \(\delta\le |t|\le M\) the strict gap in (9) makes contributions exponentially small, as are those on \(|t|>M\) by the preceding bound. Hence
\[
N^{-1/2}J_r(F_{d,\sigma})\longrightarrow
\frac1{4\pi}\int_{\mathbb R^2}e^{-|s|^4/64}\,ds
=\sqrt{\pi}.
\]
This is the second assertion of (2).

## 5. Same variance, opposite boundedness inside the strict norm ball

Fix \(C=997/1000\). With \(d=28\) use (2). With \(d=3\) the required scale \(\sigma=\sqrt{C\log3}/A_3\) is also less than 1: \(A_3=\pi/3\) and \((333/106)^2/(9(1099/1000))>C\), with \(\pi>333/106\) and \(\log3<1099/1000\). For the latter use \(2\sum_{k\ge0}(1/2)^{2k+1}/(2k+1)\), keeping \(k=0,1,2,3\) and bounding the rest by \(1/1728\). For the former, Machin's formula with the first four alternating terms for \(\arctan(1/5)\) and the upper bound \(1/239\) for \(\arctan(1/239)\) gives the stated lower rational bound.

To prove \(P_3((1,0))>1/(4C)\), let \(I_k=I_k(1)=\sum_{j\ge0}(1/2)^{2j+k}/(j!(j+k)!)\), \(k\ge0\). The absolutely convergent Fourier expansion of \(e^{\cos\theta}\) has coefficients \(I_{|k|}\), by multiplying its two exponential series. Every summand in \(Z_N((1,0))\) after integrating is nonnegative, and adjacency has exact cancellation \(3\cdot3^j-3^{j+1}=0\). Retain the Fourier configurations obtained by choosing a matching of adjacent positions in the path of \(N\) positions, assigning \((3,-1)\) or \((-3,1)\) on each chosen ordered adjacent pair and zero elsewhere. The assignments from distinct signed matchings are distinct: read the first nonzero position of any run as a left endpoint and consume the next position. Thus
\[
Z_N((1,0))\ \ge\ I_0^N Q_N,\qquad Q_N=Q_{N-1}+\alpha Q_{N-2},\quad
Q_0=Q_1=1,\quad \alpha=\frac{2I_3I_1}{I_0^2}.
\tag{12}
\]
The elementary positive root of this recurrence gives
\[
P_3((1,0))\ge\log I_0+\log((1+\sqrt{1+4\alpha})/2).
\tag{13}
\]
This uses the same nearest-neighbor carry already exploited in [Aistleitner et al., §3.3.3](https://arxiv.org/pdf/2012.05281#page=26) on predetermined disjoint pairs, here summing over all compatible matchings to get the needed quantitative lower bound.

For completeness all numerical bounds in (13) admit the following rational certificate. \(I_0>1+613/2304\) and \(I_0<1267/1000\) by the first four terms and a geometric upper bound on the residual series (starting at \(j=4\), subsequent ratios at most \(1/100\)). The 8-term alternating log series at \(613/2304\) exceeds \(2359/10000\). Also
\[
\alpha>2(17/768)(217/384)(1000/1267)^2>\frac{1558}{100000},
\]
where the lower bounds on \(I_3,I_1\) keep two and three positive terms respectively. For \(y=1534/100000\), \(y+y^2<1558/100000\), so \((1+\sqrt{1+4\alpha})/2>1+y\), and \(y-y^2/2>152/10000\). Therefore (13) gives \(P_3((1,0))>2511/10000>250/997=1/(4C)\). Evaluating the rate maximum (3) at \(t=(1,0)\) proves strict power growth of the \(d=3\) symbol, whereas both examples have exactly the same variance in (1).

**Priority.** The original question is 2010; the present result resolves the possible growth qualitatively and exactly in an explicit family, not a conjectured universal optimum. Chase's permutation/second-moment lower bound and known geometric-progression pressure are credited above. [Hedenmalm, Bloch functions and asymptotic tail variance, Adv. Math. 313 (2017)](https://arxiv.org/abs/1509.06630) deals with the unit ball of \(L^\infty\) Bergman projections, not this norm on all operator symbols. [Debnath–Hedenmalm 2026, §6](https://arxiv.org/pdf/2608.04666v3) cites the Chase second moment and studies related Schwarzian asymptotic variances, not the square-exponential phases. Searches specifically for the mock-Bloch/Chase symbol and exponential-square tail estimates did not locate these conclusions.