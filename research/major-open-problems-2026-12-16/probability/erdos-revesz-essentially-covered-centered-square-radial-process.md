# Erdős–Révész Q18: the largest essentially covered centered square, and almost-sure angular homogeneity

Research manuscript, 19 December 2026. The proof was independently checked within this campaign.

[Erdős and Révész, *Problems and results on random walks*, 1987, printed p. 64, Question 18](https://users.renyi.hu/~p_erdos/1987-26.pdf#page=6) explicitly ask about the largest square about the origin with a fixed positive fraction of its sites visited, and also suggest reformulating questions for other centers. We give the exact limiting distribution of the logarithmic radius in the proposed **origin-centered planar** problem; we do not optimize over centers or treat the fully covered endpoint \(p=1\).

The one-radius beta marginal for a centered disk is **prior**: [Révész (1993), Theorem A, printed p. 478](https://acta.hu/download.phtml?id=2185#page=2) attributes it to Auer–Révész (1990). The same page's Theorem 1 proves angular homogeneity in probability and explicitly asks in its Remark whether it holds almost surely; Theorem 2 shrinks sector apertures to \((\log n)^{-1+\vartheta}\) for \(1/2<\vartheta<1\), still in probability. We prove its almost-sure version uniformly over logarithmic bulk radii and down to each fixed inverse power of \(\log n\). The genuinely new radial statement is the **uniform joint process**, needed because fractional coverage is not monotone in the radius, and its exact maximum-radius law. This also supplies a compact-logarithmic-scale process extension of the separate same-project Q19 finite-dimensional law.

## 1. Results

Let \(S\) be planar nearest-neighbor simple symmetric random walk from zero, \(D_r=\{x\in\mathbb Z^2:|x|\le r\}\), \(Q_r=[-r,r]^2\cap\mathbb Z^2\), and \(C_t(E)=|E\cap\{S_0,\ldots,S_t\}|/|E|\). For \(0<p<1\) set
\[
 R_n(p)=\max\{r\in\mathbb N_0:C_n(Q_r)\ge p\},\qquad d=-\log(1-p)>0.
\]
Write \(Z_t=(B_t+i B'_t)/\sqrt2\) for standard complex Brownian motion, with independent standard real components before division by \(\sqrt 2\). Let
\[
 t_d=\inf\{t\in[0,1]: |Z_t|^2\ge d(1-t)\}.
\]
Then
\[
 \frac{2\log(1\vee R_n(p))}{\log n}\ \Longrightarrow\ \Theta_p:=1-t_d.
\tag{1}
\]
The same law holds for centered disks. The variable \(\Theta_p\) takes values strictly between zero and one a.s. and has explicit positive moments
\[
             \mathbb E[\Theta_p^s]
                =\frac{1}{{}_1F_1(-s;1;-d)}
                =\frac{e^d}{{}_1F_1(1+s;1;d)},\qquad s\ge0.
\tag{2}
\]
In particular its mean is \(1/(1+d)\).

More precisely, jointly for \(E_r=D_r,Q_r\), the process of vacant fractions
\[
 \left(1-C_n(E_{n^{\theta/2}})\right)_{\theta\in[a,1]}
          \ \Longrightarrow\
 \left(e^{-|Z_{1-\theta}|^2/\theta}\right)_{\theta\in[a,1]}
 \quad (0<a<1)
\tag{3}
\]
in the uniform topology (or after linear interpolation at a vanishing-mesh set of logarithmic radii). In addition, for \(0<a<b<1\) and any fixed \(A>0\),
\[
 \sup_{\substack{n^{a/2}\le r\le n^{b/2}\\
             0\le\alpha<\beta\le2\pi,\;\beta-\alpha\ge(\log n)^{-A}}}
     |C_n(D_r\cap\{\arg x\in[\alpha,\beta]\})-C_n(D_r)|
       \longrightarrow0\quad\text{a.s.}
\tag{4}
\]
Any convention at \(x=0\) gives the same answer. In particular (4) settles the almost-sure question in the 1993 Remark. It does not characterize the fastest admissible shrinking apertures or answer the distinct fully covered thin-sector question.

## 2. A uniform conditional bridge estimate

Here is the quantitative estimate that permits both uncountable radii and the deterministic observation clock. Put \(L=\log N\). Use finitely many pairs \((r,E)\) with
\[
 N^{a/2}\le r\le\sqrt N L,\qquad
 |E|\ge r^2 L^{-D},\qquad E\subset D_{r L^D},
\tag{5}
\]
where \(a>0,D>0\) are fixed; the family size is bounded by a fixed power of \(L\). The family may also be random, independently of \(S\), provided (5) holds on the conditioning event for the family. Write \(\theta_r=2\log r/L\), \(\lambda_t(x)=|\{0\le i\le t:S_i=x\}|\) and
\[
 M_N(r,t)=\frac{\pi}{L|D_r|}\sum_{x\in D_r}\lambda_t(x),\qquad
 \Phi_{E,t}(q)=\frac1{|E|}\sum_{x\in E}e^{-q\pi\lambda_t(x)/L}.
\]
Use \(e^{-\infty u}=\mathbf1_{\{u=0\}}\), and \(f_q(\theta)=q/(1+\theta q)\) for \(0\le q<\infty\), \(f_\infty(\theta)=1/\theta\). For any fixed finite list of \(q\)'s in \([0,\infty]\), simultaneously over the pairs (5) and all integer \(0\le t\le 2N\),
\[
      \Phi_{E,t}(q)=\exp[-M_N(r,t) f_q(\theta_r)]+o(1).
\tag{6}
\]
The error is bounded by a deterministic sequence tending to zero outside an event of probability \(O(L^{-P})\) for any prescribed fixed \(P\) (constants can depend on the exponents and \(q\)'s).

To prove this fix \(r\). Set \(A_r=r L^{D+10}\), \(B_r=A_r L^{10}\), \(R=\sqrt N L^{D+24}\). Split the walk into its initial path from zero through first exit from \(D_{B_r}\), then complete interior segments from first entrance into \(D_{A_r}\) to next exit from \(D_{B_r}\), alternating with the exterior pieces. Count local times strictly before the exit of each segment. Only the interior pieces, including the initial one and any final unfinished one, can contribute to the sampled sets. The probability to leave \(D_R\) by time \(2N\) is superpolynomial in \(L^{-1}\), by the bounded-increment maximal inequality. From a point on the exit boundary of \(D_{B_r}\), the probability to exit \(D_R\) before reentering \(D_{A_r}\) is at least \(c\log L/L\), uniformly: apply optional stopping to the planar potential kernel on the annulus. Its boundary values are \(2\log(\text{radius})/\pi+c_0+O(A_r^{-1})\) by the unit overshoot and standard potential-kernel asymptotic. The numerator is \(2\log(B_r/A_r)/\pi+O(A_r^{-1})\), the denominator is \(O(L)\). By the strong Markov property, before \(2N\) the number of completed segments is at most \(K_0 L\) except with probability \(O(L^{-H})\), with \(H\) as large as desired by increasing the fixed \(K_0\). This estimate need not condition on the duration of any segment.

For the first \(\lceil K_0 L\rceil+2\) possible interior pieces expose their entrance and exit **positions**, and the intervening exterior increment paths, but not any interior lengths. Recurrence makes this fixed finite list well defined. Ordinary finite-path probability factorization, or repeated strong Markov conditioning, now makes the interior pieces independent with the respective exit-point-conditioned laws. In detail the probability of each full concatenation is the product of its segment probabilities; fixing endpoints and exterior increments restricts each interior path only to run from its entrance to its specified first exit. There is no conditioning on how many pieces fit within \(t\). We will bound all prefixes of this fixed roster and the largest single-piece influence, so later using the actual count at \(t\) does not impose an illicit conditional law.

For a piece from \(x\) on the \(A_r\)-entrance boundary to \(y\) on the \(B_r\)-exit boundary, let \(h_y(z)=P_z(S_{\tau_{B_r}}=y)\). Its ratio \(h_y(z)/h_y(x)\) for \(|z|\le rL^D\) equals \(1+O(A_r/B_r)\) uniformly over all attainable \(y\). Indeed the positive harmonic function \(h_y\) has adjacent oscillation at any interior point of \(D_{2A_r}\) at most \(C h_y(0)/B_r\), by the difference estimate and Harnack inequality [Lawler–Limic, Theorems 6.3.8(b) and 6.3.9](https://www.math.uchicago.edu/~lawler/srwbook.pdf#page=131); sum along nearest-neighbor paths from zero. The same ratio bound holds for the initial piece from \(x=0\).

For interior pieces, optional stopping of the potential kernel gives, uniformly in \(z\in E\cup D_r\),
\[
 G_{B_r}(x,z)=\frac{2}{\pi}\log(B_r/A_r)+O(L^{-10}),\qquad
 G_{B_r}(z,z)=\frac{2}{\pi}\log B_r+c_0+O(L^{-10}).
\tag{7}
\]
Here \(G_{B_r}(x,z)=\mathbb E_x a(S_{\tau_{B_r}}-z)-a(x-z)\); use \(|z|/A_r\le L^{-10}\), unit overshoot, and \(a(w)=(2/\pi)\log|w|+c_0+O(|w|^{-2})\) for this walk. For every fixed \(q>0\) put \(w=e^{q\pi/L}-1\). The conditional loss of \(\mathbb E e^{-q\pi\lambda_{\rm piece}(z)/L}\) compared to one is
\[
 \frac{G_{B_r}(x,z)h_y(z)}{h_y(x)}\,\frac{w}{1+wG_{B_r}(z,z)} .
\tag{8}
\]
To see this apply the one-site killed Green identity to \(h_y-v\), where \(v(x)\) is the same weighted exit probability, so \(h_y-v=G_{B_r}(\,\cdot\,,z) w v(z)\). Divide by \(h_y(x)\) and solve at \(z\). At \(q=\infty\) use the limit \(w\to\infty\); at \(q=0\) the loss is zero. Set
\[
       a_r=\frac{2\log(B_r/A_r)}{L},\qquad
       b_r=\frac{2\log B_r+\pi c_0}{L}.
\]
Then (8) equals \(a_r f_{q_*}(b_r)+O(L^{-8})\), where \(q_*=(L/\pi)(e^{q\pi/L}-1)\) for finite \(q\) and \(q_*=\infty\) for hard vacancy. By (7), the mean contribution of any complete interior piece to \(M_N(r,t)\) is \(a_r+O(L^{-8})\). Notice \(a_r=O(\log L/L)\), \(b_r=\theta_r+O(\log L/L)\), and \(q_*=q+O_q(L^{-1})\) for fixed finite \(q\). Thus the conditional mean of the empirical test after \(k\) independent full pieces (excluding the initial piece) is
\[
 \frac1{|E|}\sum_{z\in E}\prod_{j=1}^k(1-\text{loss}_{j,z})
      =\exp[-k a_r f_q(\theta_r)]+o(1)
      \qquad(k\le K_0 L)
\tag{9}
\]
uniformly. The logarithmic product errors are \(O(L(\log L/L)^2)+o(1)\), even when the leading exponential is small.

We justify uniform concentration and control of the initial and unfinished pieces. Conditional on the fixed endpoints, for each piece including the initial one and every fixed integer \(h\) both of the following nonnegative variables have \(h\)-th moment \(O_h((\log L/L)^h)\):
\[
 V_E=\frac{|\text{piece range}\cap E|}{|E|},\qquad
 O_r=\frac{\pi}{L|D_r|}\sum_{x\in D_r}\lambda_{\rm piece}(x).
\tag{10}
\]
For \(V_E\), use \(h\) independent samples from \(E\). Their pairwise distances, and their distances to zero in the initial piece, exceed \(rL^{-J}\) off a proportion \(O_h(L^{D-2J})\) by the lattice ball count, with \(J\) chosen large compared to \(D+h\). For good tuples every one-target hit before exiting \(D_{B_r}\), from the initial position or another listed target, is at most \(C_J\log L/L\) by (7)'s potential identity at general distance: the Green numerator is \(O_J(\log L)\), its diagonal denominator \(\asymp L\). Sum over the at most \(h!\) orders of first hits and use the Markov property. Conditioning on the terminal exit multiplies each order's upper bound by at most \(C\), since the Poisson-kernel ratio at the last hit to the initial position is bounded. Bad tuples give no larger contribution than their proportion. For \(O_r\), order the \(h\) times including ties and apply the Markov property to the killed Green factors. Uniformly for \(x\in D_r\) or an admissible initial position, the averaged potential bound
\[
       |D_r|^{-1}\sum_{z\in D_r}G_{B_r}(x,z)\le C\log L
\]
follows from \(G_{B_r}(x,z)\le C(1+\log(B_r/(1\vee|x-z|)))\): the average of \(\log(r/(1\vee|x-z|))_+\) is bounded by integrating the lattice-ball cardinality. Conditioning on the terminal exit again introduces a bounded ratio at the last specified time. This proves (10).

Truncate each independent piece at threshold \(u_L=L^{-3/4}\) for its variable in (10). For the vacancy/Laplace test, delete a piece from the test if its visited fraction \(V_E>u_L\); changing a remaining capped piece changes the empirical test by at most \(2u_L\), because outside its old and new ranges the integrands agree. For normalized occupation use the bounded scalar truncation. For \(O(L)\) pieces, (10) shows by Markov that the probability of any truncation, and the difference in the conditional means before and after truncation, are \(O(L^{-H})\) for arbitrary \(H\) by taking \(h\) large. For example bounds are \(C_h L u_L^{-h}(\log L/L)^h\) for the probability and \(C_h L u_L^{-(h-1)}(\log L/L)^h\) for scalar expectation error; the Laplace test is bounded by one. The independent bounded-difference inequality has total squared influences \(O(Lu_L^2)=O(L^{-1/2})\). Taking deviation threshold \(L^{-1/10}\) gives failure probability \(\exp(-c L^{3/10})\). A union bound over all prefixes of the roster, and separately bounding initial and unfinished pieces by (10), therefore makes the realized test equal to (9) plus \(o(1)\) and the realized \(M_N(r,t)\) equal to \(k a_r+o(1)\) **for every \(t\le2N\)** with polynomially small failure of any required fixed order. The unfinished contribution is dominated by that of its containing full piece; times in exterior pieces add none. Union over the permitted pairs and \(q\)'s proves (6). None of these bounds presumes independent pieces after conditioning on the completed count.

## 3. Uniform interpolation and almost sure angular homogeneity

For disks, squares, and sectors of width at least \(L^{-A}\) (or a fixed multiple thereof), choose a mesh of radial log-width \(L^{-A-3}\) and angular mesh-width \(L^{-A-3}\). Use \(A=1\), for example, if no sectors are involved. There are only polynomially many pairs in \(L\), and they meet (5) with a fixed larger \(D\). Lattice area differs from Euclidean area by \(O(r+1)\) for these shapes and their annular or angular cutouts: union of unit grid squares only changes the set within bounded distance of the finitely many circular arcs and straight sides of total length \(O(r+1)\). Rounding radius and endpoints on the chosen meshes changes each normalized test by \(o(1)\) uniformly, because the cardinality of the symmetric difference divided by the smaller cardinality tends to zero (the smallest sector has order \(r^2 L^{-A}\)). For an intermediate radius, nesting of the occupation counts brackets \(M_N\) by the two neighboring mesh values times cardinality ratios \(1+O(L^{-A-3}+r^{-1})\). The mesh maximum is \(O(\log L)\) on the good event of §2. Thus the exponential in (6) is bracketed, up to \(o(1)\), by the two mesh exponentials, also allowing the \(o(1)\) change in \(\theta_r\ge a\). Those two exponentials differ by \(o(1)\) by the disk case of (6) at the mesh and the cardinality comparison for the disk tests. This uses interpolation of the exponential, not an asserted small change of the raw occupation across a spatial shell. This extends (6) to all these shapes within the prescribed radial bounds.

At \(q=\infty\) the same radial \(M_N(r,t)\) controls the disk and every sector, so the two visited densities differ by \(o(1)\) simultaneously. Apply the estimate to \(N=2^j\), with \(P>2\), and use Borel–Cantelli. Because it already holds for every \(t\in[N,2N]\), no estimate of the number of new visits between grid observation times is required. To cover the exact radial and angular bounds of (4), use slightly larger radial bounds (e.g. lower exponent \(a/2\) instead of \(a\)) and half the minimum displayed aperture on each time block. The equality of logarithmic scales on a dyadic time block and the radius upper margin \(b<1\) then give (4).

## 4. The radial occupation field is asymptotically squared complex Brownian motion

We next show
\[
       (M_n(n^{\theta/2},n))_{\theta\in[a,b]}
                    \Longrightarrow (|Z_{1-\theta}|^2)_{\theta\in[a,b]}
          \quad (0<a<b<1)
\tag{11}
\]
uniformly, as well as a uniform upper control near the right endpoint. The diagonal coordinates \(S^1+S^2,S^1-S^2\) are independent simple symmetric walks. Apply independent one-dimensional [Komlós–Major–Tusnády (1975)](https://www.renyi.hu/~major/articles/KMT1.pdf) couplings to them and transform back. We obtain a complex Brownian motion \(W\) with Cartesian coordinate variances \(t/2\); with probability tending to one the walk at integer times through \(n\) and the Brownian path on the following unit time intervals differ by at most \(D_n=L^2\), where now \(L=\log n\). For the unit Brownian intervals use the Gaussian maximal bound and a union bound. Hence the disk occupation counts at time \(n\) are sandwiched, up to one endpoint, by Brownian disk occupation integrals through \(n\) at radii \(r\pm D_n\).

Put \(R_\pm=\sqrt n L^{\pm 20}\). Brownian optional stopping and the maximal bound show \(\tau_{R_-}(W)\le n\le\tau_{R_+}(W)\) with probability tending to one. For all \(r\le n^{b/2}+D_n\) jointly, occupation after exit from \(D_{R_-}\) and before exit from \(D_{R_+}\) is absent with probability \(1-o(1)\): the annular return probability to the largest such radius is
\(\log(R_+/R_-)/\log(R_+/(n^{b/2}+D_n))=o(1)\). It therefore suffices for (11) to study Brownian occupation up to the single outer exit \(\tau_{R_+}\), with radius shifts \(r\pm D_n\). For upper bounds there is no need to exclude any returns; the outer exit dominates all occupations through time \(n\).

Let Brownian motion first reach radius 1; the duration until then is finite, negligible after dividing by \(Lr^2\) uniformly for \(r\ge n^{a/2}\). After that time the logarithm of its radial part is a standard real Brownian motion \(U\) started at zero, under clock \(du=dt/(2|W_t|^2)\); this is Itô for the harmonic log-radius and the continuous-martingale time change. This construction may be stopped at any outer exit. The path after radius 1 does not hit zero before the outer exit, and equivalently the time-changed real Brownian path has finite minimum before its first hit of \(\log R_+\). Write \(A=\log R_+\), \(T_A=\inf\{u:U_u=A\}\) and \(\mathcal L^x_{T_A}\) for real Brownian local time with the occupation density convention. Exact Brownian occupation before outer exit and after hitting radius 1, normalized by \(Lr^2\), is
\[
     \frac{2}{L}\int_0^\infty e^{-2s}\mathcal L^{\log r-s}_{T_A}\,ds .
\tag{12}
\]
The factor 2 comes from \(dt=2 e^{2U}du\). Also \(\pi/|D_r|=(1+o(1))/r^2\) uniformly here. By Brownian scaling the field in (12) has the distribution obtained by replacing \(\mathcal L^{\log r-s}_{T_A}\) by \(A\mathcal L^{(\log r-s)/A}_{T_1}\) for a single real Brownian motion stopped on hitting 1. As \(A/L\to1/2\), the integral is a uniformly convergent approximate identity in \(\log r/A\) in this representation, by continuity and compact support of the stopped local time field; \(\int_0^\infty 2e^{-2s}ds=1\). The same conclusion holds for \(r\pm D_n\) because their relative shifts tend uniformly to zero. The first Ray–Knight theorem [Knight (1963)](https://doi.org/10.1090/S0002-9947-1963-0154337-6) gives \(\mathcal L^{1-v}_{T_1}\) the law of squared Bessel dimension two begun at zero, for \(0\le v\le1\); this is \(2|Z_v|^2\). This proves (11), including tightness through the uniform sandwich rather than just identification of separate marginals.

For the right endpoint let \(n^{(1-\delta)/2}\le r\le\sqrt n L\). For the shifted \(r+D_n\) the ratios \(\log(r+D_n)/A\) lie in \([1-\delta-o(1),1]\) for large \(n\). The outer exit upper bound, (12), continuity and \(\mathcal L^{1}_{T_1}=0\) give
\[
 \lim_{\delta\downarrow0}\limsup_{n\to\infty}
      P\!\left(\sup_{n^{(1-\delta)/2}\le r\le\sqrt n L} M_n(r,n)>\epsilon\right)=0
      \qquad(\epsilon>0).
\tag{13}
\]
In particular (6) with \(q=\infty\), (11), and (13) give (3) and negligible covered fractions at the remaining upper edge. Paths can be linearly interpolated on the meshes of §3 with uniform error \(o_{\mathbb P}(1)\), so uniform topology can be interpreted in the usual continuous-function space.

## 5. Largest-radius law, explicit transform, and the Q19 process

A limiting radius is eligible exactly when \(|Z_{1-\theta}|^2\ge d\theta\). The largest exponent is therefore \(1-t_d\). Almost surely \(0<t_d<1\): the inequality fails strictly at zero, and \(|Z_1|>0\) a.s. It is crossed strictly in every sufficiently short right neighborhood of \(t_d\). Indeed at the hitting point the squared-radius diffusion has strictly positive diffusion coefficient since \(d(1-t_d)>0\); its local martingale part after \(t_d\), conditioned by the strong Markov property, oscillates both ways near zero faster than the bounded drift (by time change and the Brownian LIL at zero, localized in a neighborhood of the hitting point). Before \(t_d\) it stays strictly below the boundary with a uniform gap on compact subintervals not reaching \(t_d\). These strict margins give the continuity of the largest eligible exponent under uniform approximation on compact subintervals covering it. The integer-radius mesh is asymptotically dense there. Radii beyond \(\sqrt n\log n\) cannot be eligible, since at most \(n+1\) sites were visited, while (13) and (6) exclude the remaining upper edge with a probability tending to zero as \(\delta\downarrow0\). The probability that the limiting exponent is below the lower cutoff tends to zero as that cutoff tends to zero. This proves (1); simply inverting the one-radius beta distribution would not have been valid for this nonmonotone problem.

For (2), put \(u=-\log(1-t)\), \(Y_u=e^{u/2}Z_{1-e^{-u}}\). The process \(Y\) has the law of the complex Ornstein–Uhlenbeck diffusion with outward drift \(\tfrac12Y\,du\) and Cartesian Brownian variances \(du/2\). The radial square has generator \(x\,\partial_x^2+(1+x)\partial_x\). If \(\sigma_d\) is its first hit of \(d\) from zero, \(\Theta_p=e^{-\sigma_d}\). The analytic function \(g_s(x)={}_1F_1(-s;1;-x)\) solves
\(xg_s''+(1+x)g_s'=s g_s,\quad g_s(0)=1\).
Itô, or the radial two-dimensional generator at zero, and optional stopping of \(e^{-s(u\wedge\sigma_d)}g_s(|Y_{u\wedge\sigma_d}|^2)\) give \(1=g_s(d)\mathbb E e^{-s\sigma_d}\) by bounded convergence, since \(\sigma_d<\infty\) a.s. The second formula in (2) is Kummer's transform. The same principle gives the known one-radius beta marginal from (3), but that marginal is not being reasserted as new.

Finally, the Q19 process on every compact subinterval of \((0,1]\) follows from the same argument. For \(m=\lfloor n^\theta\rfloor\) let \(E_m\) be the independent future range recentered at the observation point and \(r=\sqrt m\), and let \(S\) for (6) be the reversed past. On a log-exponent mesh of width \(L^{-4}\), take the simultaneous good event \(E_m\subset D_{r L^2}\), \(|E_m|\ge r^2 L^{-2}\); this has probability tending to one by the maximal walk bound and the classical almost-sure planar range law (the marginal future is an ordinary walk). Conditional on this finite family, (6) applies uniformly; the distribution of the radial field retains (11)–(13) since the past walk is independent of the family. Between mesh points, \(\Delta m=O(m L^{-3}+1)\) and the nested ranges differ by at most \(\Delta m\) sites; their normalized tests differ by \(o(1)\), using \(|E_m|\asymp m/\log m\) uniformly on the same good event after strengthening it by the range law. Thus for any fixed finite list of soft Laplace and hard vacancy tests their Q19 empirical profiles converge jointly as processes, to
\(\exp[-|Z_{1-\theta}|^2 f_q(\theta)]\).
This is a logarithmic-exponent bulk process result, not a finer shrinking-\(\theta\) fresh-count fluctuation theorem.