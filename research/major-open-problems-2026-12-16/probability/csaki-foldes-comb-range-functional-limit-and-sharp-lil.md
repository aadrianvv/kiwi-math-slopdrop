# The range of the two-dimensional comb walk: a local-time limit and sharp LIL

Proposed proof, not externally refereed.

Consider the simple random walk \(C_n=(C^1_n,C^2_n)\) on the comb obtained from \(\mathbb Z^2\) by keeping horizontal edges only on the axis \(y=0\). Start at \((0,0)\), and let \(R_n=|\{C_0,\ldots,C_n\}|\). Write \(K_n\) for the number of **completed vertical excursions** away from the backbone by time \(n\), excluding the initial time and not counting the possibly ongoing excursion. Let \(B_1,B_2\) be independent standard Brownian motions and \(L_t^0(B_2)\) its usual occupation-density local time. For every fixed \(T<\infty\), on \([0,T]\) jointly in the Skorokhod topology,
\[
 \left(\frac{C^1_{\lfloor nt\rfloor}}{n^{1/4}},\frac{C^2_{\lfloor nt\rfloor}}{\sqrt n},
       \frac{K_{\lfloor nt\rfloor}}{\sqrt n},\frac{R_{\lfloor nt\rfloor}}{\sqrt n\log n}\right)
 \ \Longrightarrow\
 \left(B_1(L_t^0(B_2)),B_2(t),L_t^0(B_2),\tfrac14L_t^0(B_2)\right).            \tag{1}
\]
In particular the normalized range at \(t=1\) converges to one quarter of a standard half-normal. Moreover, writing \(b_n=\sqrt{n\log\log n}\) for large \(n\), almost surely
\[
 R_n-\tfrac14K_n\log n=o(b_n\log n),\qquad
 \limsup_n\frac{R_n}{b_n\log n}=\frac{\sqrt2}{4},\qquad
 \mathrm{Clust}\left(\frac{R_n}{b_n\log n}\right)=[0,\sqrt2/4].               \tag{2}
\]
This does not assert an almost-sure equivalent on the smaller \(\sqrt n\log n\) scale or a small-envelope lower LIL.

**Question and prior.** [Csáki–Földes, *Some Open Questions About the Anisotropic Random Walks*, §5, Question 11](https://www.mdpi.com/1099-4300/26/12/1082) asks for an exact range result for the comb, after giving the earlier expectation and crude almost-sure bounds (26). [Pach–Tardos, 2013](https://arxiv.org/abs/1309.6360), already settled the 2009 group's question about the mean, proving \(\mathbb E R_n\sim \sqrt n\log n/(2\sqrt{2\pi})\). Their proof uses the reduced walks, geometric horizontal slots and the single-excursion height law. We reuse this representation; the conditional tooth maxima estimate and its strong physical-clock transfer are the new parts. The first two coordinates of (1) are also classical ([Csáki–Csörgő–Földes–Révész 2009](https://arxiv.org/abs/0902.4369)); the joint range law and (2) are not claimed in these sources. The constant in (1) agrees with Pach–Tardos since \(\frac14\mathbb E|N(0,1)|=1/(2\sqrt{2\pi})\). Targeted searches did not locate the same range laws.

## 1. Independent labels and truncated tooth maxima

Use independent simple symmetric walks \(H,V\) on the line. The vertical steps of the comb are those of \(V\). Before each new excursion of \(V\) from zero, execute \(G_i\) horizontal steps of \(H\), with iid \(G_i\) independent of \(H,V\) and \(\mathbb P(G_i=a)=2^{-a-1}\), \(a\ge0\). At the axis this implements the successive independent decisions to move horizontally or vertically, each of probability \(1/2\); away from the axis there are only the vertical moves. The \(i\)-th excursion is assigned to tooth \(Z_i=H_{G_1+\cdots+G_i}\). The sequence \(Z_i\) is a centered one-dimensional random walk with iid increments of variance one and a finite exponential moment. It is aperiodic of span one, since increments \(0,\pm1\) have positive probability. Its entire sequence is independent of the vertical excursions.

Let \(m_x(k)=|\{1\le i\le k:Z_i=x\}|\). The positive and negative heights of one excursion are marks \(A_i^+, A_i^-\), with the mark of the other sign zero. For integer \(r\ge1\),
\[
                  \mathbb P(A_i^\pm\ge r)=\frac{1}{2r},
\]
by the first fair step and gambler's ruin on the corresponding half-line. Marks of different excursions are independent; the two marks of one excursion need not be independent. For a positive integer \(h\) put
\[
 D_k(h)=\sum_x\left(\min(h,\max_{i\le k:Z_i=x}A_i^+)
                  +\min(h,\max_{i\le k:Z_i=x}A_i^-)\right),
\]
with empty maxima zero. This counts the off-axis sites reached in the first \(k\) complete excursions when heights are capped at \(h\). Given all \(Z\), different teeth have independent mark arrays. For a nonempty tooth with \(m\) marks and \(h\ge m\), its expected contribution conditional on \(Z\) is
\[
   2\sum_{r=1}^h[1-(1-1/(2r))^m]=m\log(h/m)+O(m).                        \tag{3}
\]
To see this split at \(r=m\): the initial sum is \(O(m)\); above \(m\) the error from \(m/(2r)\) is \(O(m^2/r^2)\), with total \(O(m)\), and the harmonic sum gives the formula. Its conditional variance is at most \(Cmh\) for every \(m,h\), since a single sign's truncated maximum has second moment at most
\(\sum_{r\le h} (2r-1)\min(1,m/(2r))\le Cmh\), and the square of the sum of two signs is at most twice the sum of the squares. Therefore, whenever \(h\ge\max_x m_x(k)\),
\[
 \mathbb E[D_k(h)\mid Z]=k\log h-\sum_xm_x(k)\log m_x(k)+O(k),\qquad
 \operatorname{Var}(D_k(h)\mid Z)\le Ckh.                                   \tag{4}
\]
The variance bound holds without the displayed restriction.

Almost surely the entropy term in (4) is \((1/2+o(1))k\log k\). For the proof, the number of teeth visited is at most \(1+2\max_{i\le k}|Z_i|\le k^{1/2+\eta}\) eventually for each \(\eta>0\), by the \(L^2\) maximal inequality on dyadic blocks. The occupation maximum is eventually at most \(C\sqrt k\log(2+k)\). In fact Fourier inversion of the aperiodic finite-variance increment characteristic function gives transition point probabilities \(\le C/\sqrt{j+1}\) at step \(j\): use the quadratic bound near zero and a strict bound below one elsewhere. Thus the expected number of visits to a given point up to step \(k\) is \(\le C\sqrt k\) uniformly in the initial position. Batch visits in groups of \(\lceil2C\sqrt k\rceil\), restarting after the last visit of each group; Markov and the strong Markov property give a geometric tail on this batch scale. Conditional on the walk through any time \(i\le k\), apply the estimate to the future visits to the point \(Z_i\). A union bound over these anchors, including the first visit to every relevant tooth, gives summable failure probabilities after choosing a sufficiently large multiple of \(\log(2+k)\) batches. This proves the claimed maximum bound. Jensen gives the entropy lower bound \(k\log(k/\#\{x:m_x(k)>0\})\), and the upper bound is \(k\log\max_x m_x(k)\). Let \(\eta\downarrow0\) to conclude.

## 2. A deterministic mesh before substitution of the random clock

Take either \(s_n=\sqrt n\) or \(s_n=b_n\), and put \(h_n=\lceil A s_n\rceil\) with any fixed \(A>0\). For every fixed \(M<\infty\),
\[
 \sup_{0\le k\le M s_n}\frac{|D_k(h_n)-k\log n/4|}{s_n\log n}\longrightarrow0   \tag{5}
\]
in probability in the first regime, and almost surely along \(n_j=\lfloor\exp(j^{3/4})\rfloor\) in the second. To prove this, fix a finite deterministic mesh \(k=\lfloor u s_n\rfloor\) with constants \(u>0\) subdividing the bounded \(u\)-range, also including zero and a mesh point above \(M\). On each positive mesh point, the occupation maximum is \(o(h_n)\) almost surely; (4) and the entropy law give the conditional mean \(k\log n/4+o(s_n\log n)\). Here \(\log h_n=(1/2+o(1))\log n\) and \(\log k=(1/2+o(1))\log n\). The conditional variance is \(O(s_n^2)\), with deterministic constant independent of the label sequence. At each mesh point Chebyshev thus gives an unconditional error probability \(O((\log n)^{-2})\) for any fixed positive error tolerance relative to \(s_n\log n\). This is summable along \(n_j\). Monotonicity in \(k\) at fixed \(h_n\), then mesh widths tending to zero through a countable sequence, yield (5), including \(k=o(s_n)\). This uniform statement requires no independence between the number of excursions selected by the time clock and their heights.

Let \(A_n\) be the number of horizontal moves and \(v_n=n-A_n\) the number of vertical moves by comb time \(n\). With \(\ell_m=\sum_{i=1}^m{\bf1}_{\{V_i=0\}}\), we have exactly \(K_n=\ell_{v_n}\) and
\[
   \sum_{i\le K_n}G_i\le A_n\le \sum_{i\le K_n+1}G_i.
\]
The axis range is at most \(1+A_n\). On \(\max_{i\le v_n}|V_i|\le h\), the process is sandwiched by
\[
                   D_{K_n}(h)\le R_n\le D_{K_n+1}(h)+1+A_n.                \tag{6}
\]
The lower bound simply counts completed excursions. For the upper bound any off-axis site not yet counted belongs to the single current excursion, and when the walk is moving horizontally no such additional excursion has yet begun. The upper bound works even if the future continuation of the current excursion will exceed \(h\).

The reduced vertical walk and its local time satisfy the usual joint functional invariance principle, for instance by Révész's simultaneous strong coupling as stated in [Csáki–Földes, Lemma H](https://www.math.csi.cuny.edu/~foldes/pdf/95.pdf#page=7). Thus \(\max_{i\le nT}|V_i|=O_{\mathbb P}(\sqrt n)\), \(\ell_{\lfloor nT\rfloor}=O_{\mathbb P}(\sqrt n)\). The geometric strong law and the bounds on \(A_n\) give \(A_{\lfloor nT\rfloor}=O_{\mathbb P}(\sqrt n)\) and \(\sup_{j\le nT}|A_j-K_j|=o_{\mathbb P}(\sqrt n)\): the centered geometric sums are \(o(k)\) a.s., uniformly after division by the enclosing maximum prefix length. At fixed \(A,M\) sufficiently large the cap and cutoff in (5)–(6) cover all \(j\le nT\) with probability arbitrarily close to one. Hence uniformly in \(0\le t\le T\),
\[
  \frac{R_{\lfloor nt\rfloor}-K_{\lfloor nt\rfloor}\log n/4}{\sqrt n\log n}
                             \longrightarrow0\quad\text{in probability}.
\]
The map \(v_{\lfloor nt\rfloor}/n\) tends uniformly in probability to \(t\), and \(C^2_j=V_{v_j}\). Apply the joint reduced-vertical invariance principle at this clock to get the second and third coordinates of (1). Independently \(H_{\lfloor\sqrt n\,u\rfloor}/n^{1/4}\) has its own Brownian limit; then use \(C^1_j=H_{A_j}\), \(\sup|A_j-K_j|=o_{\mathbb P}(\sqrt n)\), and continuity of the limiting time change. This proves (1).

## 3. Almost-sure interpolation and the exact LIL

By the ordinary vertical LIL and the return-local-time LIL ([Kesten's result, stated as Theorem B here](https://acta.bibl.u-szeged.hu/15007/1/math_048_085-096.pdf#page=1)), almost surely the vertical maximum through deterministic time \(n\) and \(\ell_n\) are eventually \(\le C b_n\) with a deterministic \(C\). In fact \(\limsup\ell_n/b_n=\sqrt2\). Consequently \(K_n\le C b_n\) and \(A_n=O(b_n)\) a.s. by the geometric strong law. In particular \(v_n/n\to1\), and as \(v_n\) increases by zero or one and tends to infinity it takes every integer value. Thus
\(\limsup K_n/b_n=\sqrt2\), with the same constant. Apply (5) along \(n_j\) with a deterministic cap \(h_{n_j}\ge C b_{n_j}\) and fixed cutoff above \(C\). By (6), the extra one excursion in the upper bound and the axis range do not change the leading term at scale \(b_{n_j}\log n_j\). This proves the first assertion of (2) along \(n_j\).

For interpolation, the visits to zero by a simple walk in at most \(d\) steps from any initial position have an upper tail \(C\exp(-c k^2/(d+1))\) for \(k\ge2\). Indeed, after the first visit, \(k-1\) independent first returns must be completed; their Laplace transform is \(1-\sqrt{1-e^{-2u}}\le e^{-c\sqrt{u}}\) for \(0<u\le1\), from the binomial return generating function and the renewal equation. Exponential Markov with \(u\) a sufficiently small multiple of \(((k-1)/(d+1))^2\) proves the bound when the event is possible, and otherwise it is zero. Conditional on the comb past at \(n_j\), \(K_{n_{j+1}}-K_{n_j}\) is bounded by the visits to zero of the fresh reduced vertical walk of at most \(\Delta_j=n_{j+1}-n_j\) steps, up to a harmless unit convention. The reduced walk from the current vertical coordinate has the ordinary symmetric step law; horizontal holding only shortens the vertical duration. Since \(\Delta_j=O(n_j j^{-1/4})\), the probability this excursion increase exceeds \(\epsilon b_{n_j}\) is summable for every fixed \(\epsilon>0\). Consequently \(K_{n_{j+1}}-K_{n_j}=o(b_{n_j})\) almost surely. Because \(n_{j+1}/n_j\to1\), the monotonicity of both \(R_n\) and \(K_n\log n\), together with \(K_n=O(b_n)\), now extends the first assertion of (2) to all times: the change in \(K_n\log n\) across each interpolation interval is \(o(b_{n_j}\log n_j)\). The exact limsup follows from that of \(K_n/b_n\).

Finally (1) makes \(R_n/(b_n\log n)\to0\) in probability, since \(\sqrt{\log\log n}\to\infty\); select a deterministic subsequence with summable failure probabilities to obtain almost-sure liminf zero. The normalized ratios are eventually bounded by their finite limsup, and their successive differences tend to zero because \(0\le R_{n+1}-R_n\le1\) and \((b_{n+1}\log(n+1))/(b_n\log n)\to1\). Crossing every intermediate value between a subsequential low and a subsequential high therefore gives the entire claimed cluster interval. This lower-end argument does not use or improve the smaller-scale Chung-type lower bound in the survey.
