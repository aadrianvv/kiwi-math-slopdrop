# Three walks on a line comb: separate almost-sure and mean thresholds

**Theorem.** On the integer line attach up to two finite path teeth at each root \(\bar x\), and let \(H(x)\) be the longest attached length (zero if there is no tooth). Suppose \(1+H(x)\asymp F(|x|)\) for all sufficiently large \(|x|\), where \(F\ge1\) is nondecreasing and slowly varying. For three independent synchronous discrete-time simple random walks started at any common vertex, write \(C\) for the total number of triple collisions. Then
\[
\begin{aligned}
 C=\infty\text{ almost surely}
   &\quad\Longleftrightarrow\quad
   \sum_{k\ge2}\frac1{kF(k)\log(2+F(k))}=\infty,\\
 \mathbb E C=\infty
   &\quad\Longleftrightarrow\quad
   \sum_{k\ge2}\frac1{kF(k)}=\infty.                        \tag{1}
\end{aligned}
\]
In the convergent case of the first series, \(C<\infty\) almost surely. For example, with \(F(k)\asymp\log k\,(\log\log k)^\gamma\) at infinity, the almost-sure threshold is \(\gamma=0\) (infinite at the boundary), whereas the mean threshold is \(\gamma=1\) (infinite at that boundary). Thus for every \(0<\gamma\le1\) there are finitely many triple collisions almost surely but infinitely many in expectation.

**Priority and scope.** [Chen–Chen (2011), pp. 1341–1342](https://www.kurims.kyoto-u.ac.jp/EMIS/journals/EJP-ECP/article/download/907/907-3087-1-PB.pdf#page=2) ask about three walks and prove infinite triple collisions for i.i.d. finite-mean tooth lengths. [Barlow–Peres–Sousi (2012), §6(1)](https://www.numdam.org/item/10.1214/12-AIHP481.pdf#page=24) give finite expectation for positive polynomial profiles and discuss more than two walks. [Croydon–De Ambroggio, EJP 30 (2025), no. 130, Theorems 1.1–1.2](https://doi.org/10.1214/25-ejp1392) ([author preprint](https://arxiv.org/pdf/2410.04882#page=2)) already prove the pure-logarithmic almost-sure phase transition and substantially stronger count lower bounds there. No new pure-logarithmic transition is claimed. The new part here is the exact series, particularly the almost-sure/mean separation inside the iterated-log regime. Targeted searches for iterated-log and general slowly varying triple-collision criteria did not locate the same result. There is no claim here for i.i.d. heavy-tailed random teeth, the model studied in [De Ambroggio–Ng–Nitzschner–Scali (2026), §5](https://arxiv.org/html/2609.05343v1#S5).

## 1. Heat bounds, now at the triple-collision scale

Use the graph and kernel notation \(h(u),\,\bar x,\,\mu(u),\,q_t\) of the [two-walk companion](chen-chen-wedge-comb-sharp-logarithmic-collision-threshold.md). Put \(r=2^j\), \(T=T_j=\lceil r^2 F(r)\rceil\) and \(a=\exp(-1/T)\). Note \(F(r)=r^{o(1)}\), \(T_{j+1}/T_j\to4\), and \(F(r)=o(\sqrt T)\). Let \(\mathcal G(u,v)=\sum_{t\ge0}a^t q_t(u,v)\). The companion's base-discount argument applies at this \(T\): after eliminating the teeth the line has ground shunt
\[
 v_y\ge \frac cT \min(1+H(y),\sqrt T).                     \tag{2}
\]
Indeed a root is always shunted by its degree times \(a^{-1}-1\), and a tooth of length \(H\) contributes at least \(cT^{-1}\min(H,\sqrt T)\), by the first-segment voltage dichotomy. In particular for \(|y|\ge r\), monotonicity of \(F\) gives \(v_y\ge c/r^2\). The flow sending \(1/r\) to \(r\) successive outside shunts yields \(\sup_{x,y}\mathcal G(\bar x,\bar y)\le Cr\), and summing their outgoing ground currents gives
\[
 \sup_x \sum_y\mathcal G(\bar x,\bar y)\le Cr^2,\qquad
 \sup_x \sum_y v_y\mathcal G(\bar x,\bar y)\le C.         \tag{3}
\]
As in the companion these inequalities can first be proved with a finite grounded base interval and then increased to the whole graph. The second includes the harmless kernel factor \(a^{-1}\).

For \(T\le t\le T_{j+1}\) and all target vertices \(u\),
\[
 \sup_x q_t(\bar x,u)\le Cr/T.                             \tag{4}
\]
Here the companion argument requires no change: even diagonal monotonicity and Cauchy–Schwarz give the estimate for base-to-base kernels at all times comparable to \(T\). Reverse the kernel from \(u\) and split the first hit \(\sigma\) of its root \(\bar y\) at \(t/2\). Late hits have time atom at most \(C/T\) by unfolded interval ballot and multiply a truncated base Green bounded by \(Cr\); earlier hits leave a time comparable to \(T\) for the base kernel. More precisely, for summation in time the untruncated convolution gives the useful additional factor
\[
 \sum_{t\le T_{j+1}} q_t(\bar x,u)
    \le C\mathcal G(\bar x,\bar y)\Pr_u(\sigma\le T_{j+1}). \tag{5}
\]
Each inner time sum after a fixed allowed first-hit time is bounded by the base discounted kernel times \(e^{T_{j+1}/T}\).

For \(u\) at height \(h\) on a tooth of length \(H\), unfolding to the line interval \([0,2H]\) shows
\(\Pr_u(\sigma\le T_{j+1})\le C\exp(-c h^2/T)\): either endpoint is at least \(h\) away, and the maximum of a simple walk through \(O(T)\) steps has that Gaussian bound. Set \(m_y=\min(1+H(y),\sqrt T)\). For either of the weights \(w_0(h)=1\) or \(w_1(h)=1/\log(2+h)\), the sum in the column of the weights times this first-hit bound is at most
\[
 C m_y \quad(w_0),\qquad C m_y/\log(2+m_y)\quad(w_1).
 \tag{6}
\]
For \(m_y\le\sqrt T\) use the ordinary height sum over the actual teeth; if the tooth exceeds \(\sqrt T\), sum additionally over dyadic height bands above \(\sqrt T\) using the Gaussian bound. The base is included in (6). The estimate \(\sum_{h\le M}1/\log(2+h)\le C(1+M)/\log(2+M)\) follows, for example, by separating \(h\le\sqrt M\).

Let \(W_N^{(i)}\) be the triple-collision count up to \(N\) weighted by \(w_i\). From a common base start, use (4) for two out of three factors in \(p_t(\bar x,u)^3\), and sum the third using (5). For \(w_0\), (2)–(3) and (6) bound \(\sum_y m_y\mathcal G(\bar x,\bar y)\) by \(CT\). For \(w_1\), when \(|y|\le r\) the factor in (6) is at most \(CF(r)/\log(2+F(r))\); this part costs \(Cr^2F(r)/\log(2+F(r))\). When \(|y|>r\), \(m_y\ge cF(r)\) and thus the weight in (6) divided by \(v_y\) is at most \(CT/\log(2+F(r))\); apply the second part of (3). Multiplying these bounds by \(C(r/T)^2\) gives
\[
 \begin{split}
 \sup_x\mathbb E_{\bar x,\bar x,\bar x}
   [W^{(0)}_{T_{j+1}-1}-W^{(0)}_{T_j-1}]&\le C/F(r),\\
 \sup_x\mathbb E_{\bar x,\bar x,\bar x}
   [W^{(1)}_{T_{j+1}-1}-W^{(1)}_{T_j-1}]&\le C/[F(r)\log(2+F(r))].
 \end{split}                                             \tag{7}
\]

We also need the weighted estimate uniformly over a start high on a tooth. Decompose the single-walk kernel at its first hit of the base. The cube of the sum is at most four times the sum of the two cubes; Jensen bounds the cube of the first-hit convolution by the mixture of cubes of the base kernels, so the preceding estimates apply to that part after summing up to the observation horizon. To bound the initial killed-tooth part, let the start have height \(h\ge1\) on a tooth of length \(H\). As in the companion, the killed Green to height \(k\) is at most \(C\min(h,k)\), the maximum probability over time is at most \(C/(1+|k-h|)\), and the reflected interval heat bound gives \(\sup_k p_t(h,k)\le C((t+1)^{-1/2}+H^{-1})\). For \(k\notin[h/2,2h]\), bound the time-summed cubes by the squared maximum times the Green. Summing \(C k/h^2\) at low heights and \(C h/k^2\) at high ones is bounded. For the comparable heights and \(t\le h^2\), the cube sum over \(k\) is at most \(C/(t+1)\), by using the squared maximum and total mass at most one. The weight \(C/\log(2+h)\) makes its time sum bounded. For \(t>h^2\), one factor is at most \(C/h\), and the time-sum of the remaining squares is at most \(Ch\) by reversibility and the killed Green diagonal. This bounds the killed part of \(W^{(1)}\) uniformly. For \(W^{(0)}\) from a fixed starting tooth, finite cost \(Ch\) suffices (the cubes are bounded by the squares).

Write \(S_J^{(0)}=\sum_{j\le J}1/F(2^j)\) and \(S_J^{(1)}=\sum_{j\le J}1/[F(2^j)\log(2+F(2^j))]\), omitting finitely many initial indices. For \(N=\lfloor A T_J\rfloor\) with \(A\) fixed, (7) consequently provides a uniform bound \(C_A(1+S_J^{(1)})\) for the weighted mean from any common start, and a bound \(C_{A,z}(1+S_J^{(0)})\) for the unweighted mean from a fixed common \(z\). A fixed \(A\) adds at most a bounded number of comparable blocks.

## 2. Lower expectations and the simultaneous 0–1 law

For \(r\le y<2r\) and \(u\) any vertex in column \(y\), kill on reaching the base at \(\pm4r\). The normalized killed Green from \(o=\bar0\) is \((4r-|y|)/2\ge r\), since the pendant teeth draw no electrical current. Its exit-time expectation from \(o\) is at most \(CT_j\) by the total vertex mass. The diagonal from \(u\) is at most \(Cr\) by a path to the exit, since \(h(u)\le CF(r)=o(r)\). Thus occupation beyond time \(A T_j\) contributes at most \(Cr/A\) by the strong Markov property and the mean exit bound. For fixed large \(A\), the transition sum to \(u\) before \(A T_j\) is at least \(cr\). Jensen bounds the sum of cubed transitions below by \(c r^3/T_j^2\). The \(r\) columns have at least \(cF(r)\) vertices per column, with weight at least \(c/\log(2+F(r))\) for \(w_1\). Their contributions are therefore at least \(c/F(r)\) and \(c/[F(r)\log(2+F(r))]\), respectively. Summing over the disjoint annuli \(r=2^j\), up to a common horizon \(\lfloor A T_J\rfloor\), yields \(c S_J^{(i)}\) for either mean at the origin.

The upper and lower bounds prove the expectation criterion at \(o\), and convergence at every common start. Divergence transfers from \(o\) to every common start \(z\): have all three take the same specified finite path \(z\to o\) in the same number of steps, a positive-probability event, and use the Markov property. In the divergent weighted case the Markov property at the earlier time in each ordered pair bounds
\[
 \mathbb E_{o,o,o}[(W_N^{(1)})^2]\le
 2\mathbb E_{o,o,o}[W_N^{(1)}]\sup_z \mathbb E_{z,z,z}[W_N^{(1)}].
\]
Paley–Zygmund gives a positive probability of infinite weighted mass. The following is the triple version of the argument of [Barlow–Peres–Sousi, Proposition 2.1](https://www.numdam.org/item/10.1214/12-AIHP481.pdf#page=4), not an invocation of their two-walk statement: the tail sigma-field of each recurrent single walk with deterministic start is trivial (Orey's recurrent-chain tail theorem). For the three independent path laws the joint future sigma-field at each time is the tensor product of the three coordinate future sigma-fields. On an elementary product of bounded coordinate functions, its conditional expectation is the product of the individual conditional expectations. As time increases these converge in \(L^2\) to constants by the reverse martingale theorem; finite sums of elementary products are dense, so the joint tail is trivial. Triple collision infinitely often is a joint tail event, hence has probability one at the origin. Having all three follow the same fixed path to \(o\) transfers positive probability to any common deterministic start, then that start's tail triviality gives probability one. This uses synchronous times throughout; no assumption of simultaneous accessibility from starts of mismatched parity is made.

## 3. Finite weighted mass does imply finitely many triple collisions

At any triple collision of height \(h\), the future expected \(w_1\)-weighted mass, including the current time, is uniformly at least \(c>0\). For bounded \(h\) this is provided by the current weight. For larger \(h\) keep only walks before leaving the tooth segment with lower absorbing level \(\lfloor h/2\rfloor\) and upper absorbing level \(2h\) if its tooth reaches that height; otherwise reflect at its actual tip. At each \(1\le t\le c_0 h^2\), a single walk has probability uniformly bounded below to stay in the segment and be in some interval of at most \(C\sqrt{t+1}\) heights. Indeed unfold the possible reflection at the actual tip: the fold is 1-Lipschitz and the underlying simple walk starts at distance at least \(h/3\) from the unfolded nearest absorbing boundary. With \(c_0\) small, the maximum displacement exceeds \(h/3\) with probability at most \(1/4\) by the maximal second-moment inequality, and the endpoint displacement is at most \(C\sqrt{t+1}\) with probability at least \(3/4\) by Chebyshev (increasing \(C\) if necessary). Folding preserves the bound on endpoint displacement. Jensen over the indicated heights shows triple collision probability before killing at time \(t\) at least \(c/(t+1)\). Their time sum is at least \(c\log(2+h)\), while the weights at these heights are uniformly at least \(1/\log(2+2h)\). This proves the claimed cluster bound even if the original collision occurred at the reflecting tip.

When the weighted series converges, the uniform weighted upper bound implies finite expected total weighted mass. At the first triple collision after time \(m\), apply the product strong Markov property and the just-proved cluster bound. The probability of such a collision is at most a fixed multiple of the expected weighted tail at time \(m\), which tends to zero. Hence the actual triple count is finite almost surely. Condensation on dyadic blocks gives (1). For \(F(k)\asymp \log k(\log\log k)^\gamma\), the two dyadic series are equivalent respectively to \(\sum_j[j(\log j)^{\gamma+1}]^{-1}\) and \(\sum_j[j(\log j)^\gamma]^{-1}\); this proves the separation.
