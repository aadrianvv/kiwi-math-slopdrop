# The range of every fixed weighted K-comb: local-time limit, moments and functional LIL

Proposed proof, not externally refereed.

Take any nonempty finite set \(B=\{a_1<\cdots<a_K\}\subset\mathbb Z\). At height \(a\in B\) give the two individual vertical steps probability \(p_a\in(0,1/2)\) each and the two individual horizontal steps probability \(1/2-p_a\) each. Off \(B\) take just the two fair vertical steps. Write \(R_n\) for the number of sites seen by time \(n\), \(C_n=(C^1_n,C^2_n)\) for the walk from the origin, \(J_n\) for the number of completed outward vertical excursions (from \(a_K\) upwards, or from \(a_1\) downwards), and \(A_B=\sum_{a\in B}((2p_a)^{-1}-1)\). If \(K=1\), both first-step directions from its sole gate count. Let \(B_1,B_2\) be independent standard Brownian motions and \(L_t=L_t^0(B_2)\) the occupation-density local time. On every fixed finite time interval, jointly in the Skorokhod topology,
\[
 \left(\frac{C^1_{\lfloor nt\rfloor}}{n^{1/4}},\frac{C^2_{\lfloor nt\rfloor}}{\sqrt n},
 \frac{J_{\lfloor nt\rfloor}}{\sqrt n},\frac{R_{\lfloor nt\rfloor}}{\sqrt n\log n}\right)
 \ \Longrightarrow\ \bigl(B_1(A_B L_t),\,B_2(t),\,L_t,\,L_t/4\bigr).
\tag{1}
\]
The scalar range convergence at \(t=1\) also holds in moments of every fixed positive order. In particular \(\mathbb E R_n\sim \sqrt n\log n/(2\sqrt{2\pi})\). Neither the leading constant nor the range limit depends on the fixed gates or on their weights, although the horizontal limit does.

With \(b_n=\sqrt{n\log\log n}\), almost surely \(R_n-J_n\log n/4=o(b_n\log n)\). The paths \(R_{\lfloor nt\rfloor}/(b_n\log n)\), \(0\le t\le1\), with linear interpolation, are almost surely relatively compact in the uniform topology and have exact cluster set
\[
 \left\{g\in AC[0,1]:g(0)=0,\quad g'\ge0\ {\rm a.e.},\quad
                     \int_0^1(g'(t))^2\,dt\le1/8\right\}.                 \tag{2}
\]
In particular the scalar cluster interval is \([0,\sqrt2/4]\). This asserts neither a smaller a.s. equivalent nor a uniform result for gate locations, weights or counts that vary with \(n\).

**Question and prior.** This is the finite K-comb part of [Csáki–Földes, *Some Open Questions About the Anisotropic Random Walks*, 2024, §5, Question 12](https://www.mdpi.com/1099-4300/26/12/1082), whose exact weighted model appears in (18)–(19) and in [their 2023 paper, (1.2)–(1.3)](https://real.mtak.hu/191399/1/314-article-p29.pdf). The 2023 Theorem 1.1 already proves the coordinate limits and more; it does not address the range. [Pach–Tardos, 2013](https://arxiv.org/abs/1309.6360) gives the displayed mean for the ordinary single-gate comb. The [ordinary comb companion](csaki-foldes-comb-range-functional-limit-and-sharp-lil.md) supplies the tooth-maximum/occupation approach. The changes here are conditioning on the embedded gate types, uniform heat kernels for the resulting nonidentical tooth increments, identification of exactly the two outward fluxes, and a moment and functional-LIL transfer. The HPHC case of Question 12 is a different regime.

## 1. Gate skeleton and conditional tooth occupations

Take two independent simple symmetric walks \(H,V\) on \(\mathbb Z\). Let \(\tau_1<\tau_2<\cdots\) be all the successive integer times of \(V\) in \(B\) (allow \(\tau_1=0\)); put \(Y_i=V_{\tau_i}\). Independent auxiliary randomness supplies, conditional on \(V\), independent geometric counts \(G_i\) with \(\Pr(G_i=u\mid V)=2p_{Y_i}(1-2p_{Y_i})^u\) for \(u\ge0\). Insert those \(G_i\) horizontal steps of \(H\) just before step \(\tau_i+1\) of \(V\). The geometric memoryless property gives exactly the prescribed nearest-neighbor transition probabilities. The \(i\)-th gate excursion \([\tau_i,\tau_{i+1}]\) uses vertical column \(Z_i=H_{G_1+\cdots+G_i}\). A finite initial segment before the first gate, if needed, occupies just the initial column.

A gate excursion is upper-outward if \(Y_i=a_K\) and its first vertical step is up, and lower-outward if \(Y_i=a_1\) and its first step is down. Let \(\sigma_i\in\{+,-,0\}\) specify these flags. Once an outward direction is chosen, the next gate is deterministically the same one; the outward height \(W_i\) above the top gate or below the bottom gate has tail \(\Pr(W_i\ge r\mid \sigma_i\ne0)=1/r\), \(r\in\mathbb N\), by gambler's ruin conditional on the initial step. Conditional on the entire sequences \((Y_i),(\sigma_i),(Z_i)\), the flagged heights are mutually independent with that tail. Indeed the consecutive vertical passages factor by the strong Markov property as a transition kernel from \(Y_i\) to \(Y_{i+1}\) with a passage mark; exposing just the gate endpoints and flags leaves the product of the corresponding conditional passage laws for each finite prefix, and future endpoints or flags depend on such a prefix only through its last gate. The horizontal data have conditional law determined by \((Y_i)\) using independent randomness, so the additional conditioning on \((Z_i)\) does not change this. The terminal physical times and the excursion durations are deliberately not included in this conditioning.

The finite gate chain is irreducible and symmetric: the transition probability across consecutive gates at distance \(d\) is \(1/(2d)\) in either direction, and no gate can be jumped over. Thus each gate appears with limiting frequency \(1/K\). The conditional flag probabilities given the start gate and previous passages are \(1/2\) at each extreme, counted twice at a single gate if \(K=1\). The corresponding bounded martingale differences have vanishing empirical average, for example by Azuma and Borel–Cantelli. Thus
\[
       j(k):=\#\{i\le k:\sigma_i\ne0\}\sim k/K\qquad\text{a.s.}          \tag{3}
\]

Conditional on \((Y_i)\), the \(Z\)-increments are independent (first condition on the geometric lengths, then integrate them), centered, and drawn from a fixed finite collection of span-one integer laws of bounded positive variance. For one passage type its characteristic function is that of \(H_{G_i}\); it puts positive mass at \(0,\pm1\), and has a positive variance and an exponential moment. Fourier inversion of products gives, for any starting column and any \(u\) successive increments, point masses bounded by \(C/\sqrt{u+1}\) uniformly in the gate sequence: near zero use \(|\phi_a(\theta)|\le e^{-c\theta^2}\) and away from zero use a common strict bound \(<1\). Thus every fixed tooth has expected visits at most \(C\sqrt k\) in the next \(k\) trials, uniformly in the initial state, index and gate sequence. Restart successive batches of \(\lceil 2C\sqrt k\rceil\) visits immediately after the final visit of the previous batch. Conditional independent increments and Markov's inequality give a geometric batch-count tail; a union bound anchored at each first possible tooth visit gives
\[
       \max_x\#\{i\le k:Z_i=x\}=O(\sqrt k\log(2+k))\quad\text{a.s.}
\]
with a summable failure probability. The \(L^2\) maximal inequality conditional on the gates, followed by dyadic Borel–Cantelli, also bounds the number of visited teeth by \(k^{1/2+\eta}\) eventually for every \(\eta>0\). These estimates do not require \((Z_i)\) to be independent of gate types.

Let \(m_{x,\sigma}(k)\) count the first \(k\) flags of sign \(\sigma\in\{+,-\}\) in column \(x\). The number of nonempty ray groups is at most twice the number of visited teeth and their maximum size is at most the maximum tooth occupation. By Jensen and (3),
\[
       \sum_{x,\sigma}m_{x,\sigma}(k)\log m_{x,\sigma}(k)
                                  =(1/2+o(1))j(k)\log k\quad\text{a.s.} \tag{4}
\]

## 2. Capped range before using the physical clock

For integer \(h\ge1\) put \(D_k(h)=\sum_{x,\sigma}\min(h,\max W_i)\), with the maximum taken over the first \(k\) indices of that ray group, and empty maxima zero. Count only the sites strictly beyond the corresponding gate. With \(\mathcal F=\sigma((Y_i),(\sigma_i),(Z_i))\), (conditional) independence holds across all ray groups. A group of \(m>0\) marks has mean truncated maximum
\[
 \sum_{r=1}^h[1-(1-1/r)^m]=m\log(h/m)+O(m)\quad(h\ge m).
\]
The terms below \(m\) cost \(O(m)\), and expansion above \(m\) loses at most \(C\sum_{r\ge m}m^2/r^2=O(m)\). Its conditional second moment is at most \(Cmh\) by summing \( (2r-1)\min(1,m/r)\) up to \(h\). Hence for \(h\ge\max m_{x,\sigma}(k)\),
\[
  \mathbb E[D_k(h)\mid\mathcal F]=j(k)\log h-\sum_{x,\sigma}m_{x,\sigma}\log m_{x,\sigma}+O(j(k)),
  \qquad \operatorname{Var}(D_k(h)\mid\mathcal F)\le Ckh,              \tag{5}
\]
with the variance bound valid for all \(h\).

Let \(s_n=\sqrt n\) or \(s_n=b_n\) and \(h_n=\lceil A s_n\rceil\) for any fixed \(A>0\). For any fixed \(M\), on each deterministic positive mesh point \(k=\lfloor u s_n\rfloor\) in \([0,(M+1)s_n]\), eventually \(h_n\ge\max m_{x,\sigma}\). By (4)–(5) the conditional center differs from \(j(k)\log n/4\) by \(o(s_n\log n)\) a.s., since \(\log h_n\sim\log k\sim(\log n)/2\). The centered fluctuation exceeds any fixed tolerance times \(s_n\log n\) with probability \(O((\log n)^{-2})\) by conditional Chebyshev and averaging. Mesh bracketing uses \(D_k(h)\) increasing in \(k\) and \(j(k')-j(k)\le k'-k\); take mesh widths tending to zero through a countable family. We obtain
\[
        \sup_{0\le k\le M s_n}
        \frac{|D_k(h_n)-j(k)\log n/4|}{s_n\log n}\longrightarrow0        \tag{6}
\]
in probability in the first regime, and almost surely along \(n_l=\lfloor e^{l^{3/4}}\rfloor\) in the second.

Write \(A_n\) for the number of horizontal moves and \(v_n=n-A_n\). Let \(N_n\) be the number of gate passages already completed, those \(i\) with \(\tau_{i+1}\le v_n\); hence \(J_n=j(N_n)\). We have \(C_n^2=V_{v_n}\), \(C_n^1=H_{A_n}\), and \(\sum_{i\le N_n}G_i\le A_n\le \sum_{i\le N_n+1}G_i\). Take a cap larger than the maximum observed vertical displacement from either extreme gate. Then
\[
 D_{N_n}(h)\le R_n\le D_{N_n+1}(h)+(a_K-a_1+1)(1+A_n)+R_n^{\rm init}, \tag{7}
\]
where \(R_n^{\rm init}\) counts the sites seen before the first gate, is eventually finite a.s., and on the cap event is at most \(2h+O_B(1)\). The strip contains at most \(1+A_n\) columns, and outside it the only incomplete contributing passage can be the current one. Bounding that passage by its min with \(h\) requires no constraint on its future behavior. In particular (6) can be used at the dependent \(N_n,N_n+1\), without conditioning on them.

For the clocks let \(\ell_m(z)=\sum_{u=0}^{m-1}{\bf1}_{\{V_u=z\}}\). The first-step outward count up to vertical time \(m\) is
\[
        \tfrac12(\ell_m(a_1)+\ell_m(a_K))+M_m
\]
where \(M_m\) is a martingale with increments bounded by one and conditional variances supported on the extreme-level visits. Completing the passages rather than counting starts loses at most one. For each fixed \(z\), the discrete Tanaka formula gives \(\ell_m(z)-\ell_m(0)\) as a bounded term plus a martingale whose conditional variances are bounded by a constant times visits to the finite interval between \(z\) and \(0\): subtract the two sign-increment formulas for \(|V_m-z|\) and \(|V_m|\). The expected visits to each level are \(O(\sqrt m)\). Therefore Doob's inequality on dyadic blocks gives, a.s., for all these martingales \(\sup_{u\le m}|M_u|=o(\sqrt m)\), with the same bound for the local-time differences. It follows uniformly through physical time \(n\) that
\[
          J_j=\ell_{v_j}(0)+o(\sqrt n),\qquad
          N_j=\sum_{a\in B}\ell_{v_j}(a)+O(1) \quad (j\le n).          \tag{8}
\]
For \(A_j\), conditional on \(V\) the centered \(G_i-\mathbb E[G_i\mid V]\) have bounded variances; the \(L^2\) maximal inequality on dyadics gives partial sums \(o(k^{3/4})\) a.s., and their maximum uncentered count is \(O(\log(2+k))\) a.s. by the common exponential tail. By the return local-time LIL \(N_n=O(b_n)\) a.s. Hence uniformly through \(n\),
\[
                     A_j=A_B\ell_{v_j}(0)+o(\sqrt n),\qquad j\le n.  \tag{9}
\]
Here the weighted departure means sum to \(\sum_{a\in B}((2p_a)^{-1}-1)\ell_{v_j}(a)\) up to at most one gate term. In particular \(v_{\lfloor nt\rfloor}/n\to t\) uniformly a.s. on compact time intervals, and \(A_{\lfloor nT\rfloor},N_{\lfloor nT\rfloor}=O_{\mathbb P}(\sqrt n)\).

The joint invariance principle for \(V\) and its return local time follows from Révész's simultaneous coupling, as stated in [Csáki–Földes, Lemma H](https://www.math.csi.cuny.edu/~foldes/pdf/95.pdf#page=7). Independently \(H\) satisfies Donsker's principle, and the continuous time-change theorem applies in (8)–(9). For any fixed \(T\), taking \(A,M\) sufficiently large in (6) the event that the cap and cutoff in (7) cover every time through \(nT\) has probability arbitrarily close to one. The strip term, initial segment and at most one extra flag in (7) are negligible at scale \(\sqrt n\log n\), so the range differs uniformly from \(J_{\lfloor nt\rfloor}\log n/4\) by \(o_{\mathbb P}(\sqrt n\log n)\). This proves (1).

## 3. Moment convergence and the functional LIL

For uniform integrability, for \(u\ge1,n\ge3\) set \(k=h=\lceil C u\sqrt n\rceil\) with a sufficiently large constant depending on the fixed model. The event that the vertical maximum through \(n\) is too high for the cap or that \(N_n+1>k\) has probability \(\le C'e^{-c u^2}\). The first bound follows from the exponential maximal inequality for the fair walk; the second is a union bound on the gate local times. In detail the at most \(d\)-step visit count to a level, uniformly in the starting point, has tail \(\Pr(\text{visits}\ge q)\le C e^{-c q^2/(d+1)}\) for \(q\ge2\): after the first visit there must be \(q-1\) independent returns, whose time transform is \(1-\sqrt{1-e^{-2s}}\le e^{-c\sqrt s}\) for \(0<s\le1\). Optimize exponential Markov in \(s\) of order \(q^2/(d+1)^2\); impossible events above \(d+1\) are zero.

On the good event bound \(D_{N_n+1}(h)\) by the sum of the first \(k\) single capped flagged heights; also \(A_n\le\sum_{i\le k}G_i\). Conditional on \(\mathcal F\), the height sum has \(q\)-th moment at most \(C_q(u\sqrt n)^q(1+\log h)^q\) for any positive integer \(q\): each positive mark has first moment \(O(1+\log h)\) and \(r\)-th moment \(O_r(h^{r-1})\) for integer \(r>1\), and a term involving \(s\) distinct indices in the multinomial expansion is bounded after summing indices by \(C_q k^s h^{q-s}(1+\log h)^s\). The geometrical sum has \(q\)-th moment \(O_q(k^q)\) by uniformly bounded single-slot \(q\)-th moments and convexity. The initial cap term is \(O(h)\). Use \(u=x^{1/4}\) and Markov in (7) to get
\[
   \Pr(R_n>x\sqrt n\log n)\le Ce^{-c x^{1/2}}+C_q x^{-3q/4}(1+\log x)^q,\qquad x\ge1.
\]
Choose \(q\) arbitrarily large. This proves convergence of all fixed positive moments to those of \(L_1/4\), and \(L_1\) is half-normal by Lévy's identity.

For the a.s. statement use (6) at \(n_l\) with \(s_n=b_n\): the ordinary vertical LIL and the return-local-time LIL give deterministic eventual cap and cutoff constants by (8), and (9) makes the strip term \(O(b_n)\). Thus \(R_{n_l}-J_{n_l}\log n_l/4=o(b_{n_l}\log n_l)\) a.s. Between mesh times the completed count increases by at most the visits to all the gates during the fresh reduced vertical walk of at most \(\Delta_l=n_{l+1}-n_l\) steps, plus a bounded endpoint convention. Conditional on the past, future reduced vertical increments are those of a fresh fair walk from the current vertical coordinate; horizontal slots only shorten the duration. The preceding return bound, summed over the finite gate set and with \(\Delta_l=O(n_l l^{-1/4})\), gives summable tails for an increase exceeding \(\epsilon b_{n_l}\). Monotonicity of both \(R_n\) and \(J_n\log n\), and \(n_{l+1}/n_l\to1\), yield the claim for every \(n\).

This comparison also holds uniformly for the paths at scale \(b_n\log n\): the pointwise error \(o(b_j\log j)\) is uniform for \(j\le n\) after normalization by \(b_n\log n\), by monotonicity of the normalizer and separation of any fixed initial segment. Replacing \(\log j\) by \(\log n\) is negligible uniformly for \(j\ge\eta n\) for each \(\eta>0\), and smaller times contribute \(O(b_{\lfloor\eta n\rfloor}/b_n)\) since \(J_j=O(b_j)\) a.s. Révész's coupling transfers the functional LIL of \(L^0\) to \(\ell_m(0)\); its uniform integer-time error is \(O(n^{1/4+\epsilon})=o(b_n)\) for \(\epsilon<1/4\). By Lévy's identity as a process, the local-time path has the law of the running maximum of standard Brownian motion. Apply Strassen's functional LIL and the continuous running-maximum map in the uniform norm. The running maximum of an absolutely continuous \(f\) starting at zero is nondecreasing and absolutely continuous, with derivative magnitude at most \(|f'|\) a.e.; every nondecreasing candidate of this energy is obtained by taking \(f\) to be that candidate. Thus at scale \(b_n\) its exact cluster set has energy bound \(2\). Relative compactness also gives equicontinuity, so the physical clock \(v_{\lfloor nt\rfloor}/n\to t\) does not change that limit set in (8). Finally the factor \(1/4\) divides the energy by \(16\), giving (2).
