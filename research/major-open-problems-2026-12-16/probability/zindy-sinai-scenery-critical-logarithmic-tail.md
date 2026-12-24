# Sinai's walk in scenery at the critical logarithmic tail

**Research draft, 19 December 2026.** [Zindy, *Upper limits of Sinai's walk in random scenery*, SPA 118 (2008), 981–1003, Theorem 1.1 and the paragraph after it](https://arxiv.org/pdf/math/0610326#page=5) proved that scenery averaging tends to \(-\infty\) for negative tails at least \((\log \lambda)^{-2+\epsilon}\), and gave the opposite limsup for tails at most \((\log \lambda)^{-2-\epsilon}\); he [left the exponent \(2\) open](https://arxiv.org/pdf/math/0610326#page=6). We prove that the exactly critical tail \(c(\log \lambda)^{-2}\), for every \(c>0\), is on the \(-\infty\) side. We give more generally a one-sided range with an additional logarithm, and the sharp double-logarithmic divergence rate for two-sided critical tails. The question for arbitrary thinner negative tails at the boundary, and Zindy's separate general limsup dichotomy, are not asserted here.

## 1. Model and result

Use Zindy's i.i.d. environment \(\omega=(\omega_x)_{x\in\mathbb Z}\), with \(\delta\le\omega_x\le1-\delta\) almost surely for some \(\delta>0\),
\[
 \mathbb E\log\frac{1-\omega_0}{\omega_0}=0,\qquad
 0<\operatorname{Var}\log\frac{1-\omega_0}{\omega_0}<\infty .
\]
Conditionally on \(\omega\), let \(S\) start at 0 and move to \(x+1\) from \(x\) with probability \(\omega_x\), otherwise to \(x-1\). Take an independent i.i.d. scenery \((\xi_x)_{x\in\mathbb Z}\) with finite essential supremum, and \(Z_n=\sum_{t=0}^n \xi_{S_t}\). Set \(F(u)=\Pr(\xi_0^->e^u)\), where \(\xi^-=\max(-\xi,0)\).

**Theorem.** If for some \(c>0\), \(0\le\alpha<1\) and all sufficiently large \(u\),
\[
 F(u)\ge \frac{c}{u^2(\log u)^\alpha}, \tag{1}
\]
then \(Z_n/n\to-\infty\) almost surely, and for **each** \(\gamma<1\) with \(\gamma>0\), eventually almost surely
\[
             -Z_n/n\ \ge\ \exp((\log n)^\gamma).
 \tag{2}
\]
If also \(F(u)\le C u^{-2}(\log u)^B\) for some finite \(B\ge0\) and all sufficiently large \(u\), then almost surely
\[
          \lim_{n\to\infty}\frac{\log\log(-Z_n/n)}{\log\log n}=1.
 \tag{3}
\]
In particular (3) holds whenever \(F(u)\asymp u^{-2}\). These are joint-almost-sure statements and hence also almost sure under the conditional walk law for almost every environment and scenery.

## 2. Uniform range and local-time comparisons

Write \(V(0)=0\), \(V(x)-V(x-1)=\log((1-\omega_x)/\omega_x)\). Its spatial increments are independent, centered and bounded by a deterministic \(L\). The walk has edge conductances \(c_x=e^{-V(x)}\) on \([x,x+1]\) and reversible weights \(\pi_x=c_{x-1}+c_x\asymp e^{-V(x)}\), where juxtaposed upper and lower constants depend only on \(\delta\). It is recurrent almost surely by the usual centered i.i.d. one-dimensional RWRE criterion, or by the resistance sums given these increments, which are unbounded above in each direction.

For \(h=2^m\) put \(R_h=\lceil h^2(\log h)^6\rceil\). Almost surely eventually all walk positions by time \(\lfloor e^{2h}\rfloor\) are in \([-R_h,R_h]\). For proof, a centered bounded-increment walk with variance \(v>0\), started at distance \(y>0\) on the opposite side of a real crossing level, has crossing-time tail at most \(C(y+1)/\sqrt t\). Orient its distance to be positive, stop on leaving \((0,\sqrt t)\), and let \(b=\sqrt t\); if \(y\ge b\) the bound is trivial. Bounded overshoots and the first stopped martingale give upper-exit probability \(O((y+1)/(b+1))\), while the stopped square martingale gives expected exit time \(O((b+1)(y+1))\). The identities follow first at bounded stops and then by bounded stopped positions. Markov's inequality and the upper exit bound prove the tail. Apply this to \(V(j)\) and \(V(-j)\) with level \(5h\) by time \(R_h-1\); the environment exceptions are \(O((\log h)^{-3})\), summable across \(h=2^m\). Thus the resistance sums from zero to either spatial endpoint are at least \(e^{5h}\) eventually. On this environment event the conditional probability of hitting an endpoint within a single excursion from zero is at most \(C e^{-5h}\) by the one-dimensional resistance identity; \(\pi_0\) is bounded above and below by deterministic constants. There are at most \(\lfloor e^{2h}\rfloor+1\) excursions in the time range. Conditional multiplication is not needed, just the union bound at their starts. Summability proves the range claim.

Partition a deterministic interval covering \([-R_h,R_h]\) by full consecutive spatial integer blocks \(I\) of common length \(w_h=\lfloor h^2/(\log h)^2\rfloor\) (use a few extra vertices at the ends), so that the number of blocks is \(O((\log h)^8)\). The bounded-step maximal exponential bound for the potential, unioned over these blocks, makes the event that any block has oscillation exceeding \(h/4\) summable in \(m\): its probability is at most \(C(\log h)^8\exp[-c h^2/w_h]\). It is not necessary that these events or different blocks be independent.

Let \(\ell_n(x)=\sum_{t=0}^n\mathbf1_{\{S_t=x\}}\). On the good environment, almost surely eventually the following comparison holds simultaneously for each \(h=2^m\), all integer \(n\in[e^h,e^{2h}]\) and all \(x,y\) in the same one of the specified blocks:
\[
 \ell_n(x)\ge e^h/(4R_h)
 \quad\Longrightarrow\quad
 \ell_n(y)\ \ge\ c_0\ell_n(x)e^{V(x)-V(y)} .
 \tag{4}
\]
For \(x=y\) this is automatic with \(c_0\le1\). For distinct \(x,y\), let \(\mathcal R_{xy}=\sum_{\min(x,y)\le z<\max(x,y)}e^{V(z)}\). The probability \(p=\Pr_x(T_y<T_x^+)\) is \(1/(\pi_x\mathcal R_{xy})\), and \(q=\Pr_y(T_x<T_y^+)=1/(\pi_y\mathcal R_{xy})\). Indeed, on the finite interval the harmonic voltage has constant edge current and the edge resistances add in series; multiply the current by \(1/\pi_x\) at the initial step from \(x\), and similarly at \(y\). Thus
\[
  p/q=\pi_y/\pi_x\asymp e^{V(x)-V(y)},\qquad
  p\ge c w_h^{-1}e^{-h/4}.
\]
After the first hit of \(x\), successive full \(x\)-excursions are independent under the quenched law. In each, visits to \(y\) are either zero or, on a hit (probability \(p\)), geometric on \(\{1,2,\ldots\}\) with success parameter \(q\), by the strong Markov property. The chance of at least \(\lfloor1/q\rfloor\ge1/(2q)\) visits is at least \(c p\) uniformly in \(0<q\le1\). A binomial lower-tail bound therefore gives
\[
 \Pr_\omega\!\left(\text{first \(j\) full \(x\)-excursions give fewer than \(c j p/q\) visits to \(y\)}\right)
 \le e^{-c'jp}.
\]
Use all integers \(e^h/(5R_h)\le j\le e^{2h}+1\) and all eligible pairs. Given the good environment, the resulting union costs only \((e^{2h}+1)O(R_h^2)\), whereas \(jp\ge c e^{3h/4}/(R_hw_h)\). This quenched exception bound is summable uniformly, and the environment exceptions were summable. At any actual time \(n\) with \(\ell_n(x)\ge e^h/(4R_h)\), there are \(\ell_n(x)-1\ge e^h/(5R_h)\) completed excursions since the first visit to \(x\), with all their \(y\)-visits included in \(\ell_n(y)\). This yields (4), without conditioning on a horizon chosen by the walk or scenery.

## 3. Good potential scales from every site, hence also the random minimum

For every fixed \(0<\theta<1\), we show that almost surely eventually each block has many disjoint shells on one side of its potential minimum in which the potential stays within \(K\sqrt r\) of the minimum. The estimate is obtained **uniformly from every site**, not by conditioning a potential walk to start at a random minimum.

Set \(J_h=\lfloor\log_2(w_h/3)\rfloor\). For any deterministic \(x\) in the spatial interval of the blocks and either direction \(e\in\{-1,+1\}\), follow \(W_i=V(x+ei)-V(x)\), \(0\le i\le2^{J_h}\). For a fixed \((x,e)\) its increments are independent centered bounded random variables. Split them into the first step and disjoint consecutive blocks of indices \((2^{i-1},2^i]\), \(1\le i\le J_h\). Let \(B_i\) be the maximum absolute partial sum from the start of its block, and \(b_i=2^{-i/2}B_i\), with \(b_0=|W_1|\). The \(b_i\) are independent for this fixed \((x,e)\), with uniformly bounded \(\mathbb E e^{a b_i^2}\) for some \(a>0\), by the bounded-increment maximal exponential inequality. If
\[
 P_j=2^{-j/2}\max_{0\le s\le2^j}|W_s|,
\]
then
\[
  P_j\le\sum_{i=0}^j 2^{-(j-i)/2} b_i,\qquad
  \sum_{j=0}^{J_h}P_j^2\le C_3 \sum_{i=0}^{J_h} b_i^2.
 \tag{5}
\]
The second inequality is the \(\ell^2\) convolution bound with the summable kernel \(2^{-i/2}\). Exponential Markov using the common quadratic moment gives
\[
 \Pr\!\left(\sum_{j=0}^{J_h}P_j^2>B_0(J_h+1)\right)
     \le e^{-C_4(J_h+1)}
\]
with \(C_4\) arbitrarily large by increasing \(B_0\). Since \(J_h\sim 2\log_2 h\), we can union over both directions from each of \(O(R_h)\) deterministic sites and still have a summable failure probability in \(m\). Thus (5) with \(\sum P_j^2\le B_0(J_h+1)\) holds eventually **simultaneously** for those sites and directions.

In each block choose its leftmost potential minimum \(v\), and a side with at least \(2^{J_h}\) vertices before leaving the block, which exists by its length. Among \(j=\lceil 2\theta\log_2 h\rceil,\ldots,J_h\) there are at least \(c_\theta\log h\) indices with \(P_j\le K_\theta\), for large \(h\) and a sufficiently large fixed \(K_\theta\). Indeed the indicated range itself has \((2(1-\theta)+o(1))\log_2 h\) indices, whereas the number with \(P_j>K_\theta\) is at most \(B_0(J_h+1)/K_\theta^2\). For each good \(j\), all the \(2^{j-1}\) sites \(y=v+ei\), \(2^{j-1}<i\le2^j\), belong to the block and satisfy
\[
                      0\le V(y)-V(v)\le K_\theta\, 2^{j/2}.
 \tag{6}
\]

## 4. A negative site in every block and the divergence

Condition on an environment with these shell bounds. In each good shell the sites' sceneries are independent and each has probability at least
\[
         F(2K_\theta\,2^{j/2})
            \ \ge\ c_\theta'\,[2^j(\log h)^\alpha]^{-1}
\]
of exceeding \(\exp(2K_\theta\,2^{j/2})\) in negative magnitude, by (1) and \(j=O(\log h)\). The shells in one block are disjoint. Thus the conditional probability that a given block fails to contain such a site in any good shell is at most \(\exp[-c_\theta''(\log h)^{1-\alpha}]\). Union over \(O((\log h)^8)\) blocks gives summability across dyadic \(h\), because \(1-\alpha>0\). This estimate uses independence only of the distinct scenery sites in a fixed block after conditioning on the whole environment; no independence between the potentials of different blocks or different values of \(h\) is assumed. By Borel–Cantelli and §3, eventually every block contains some site \(y\) satisfying (6) for a scale \(2^{j/2}\ge h^\theta\) and
\[
                       \xi_y^->\exp(2K_\theta\,2^{j/2}).
 \tag{7}
\]

Now take any actual integer \(n\in[e^h,e^{2h}]\) and a site \(x\) maximizing \(\ell_n(x)\); by the range claim it has \(\ell_n(x)\ge(n+1)/(2R_h+1)\). In its block let \(v\) be the minimum and \(y\) a site as in (6)–(7). Then \(V(x)\ge V(v)\). By (4), (6), and (7), the single negative contribution from \(y\) obeys
\[
 \frac{\xi_y^-\ell_n(y)}{n}
 \ \ge\ \frac{c_5}{R_h}\exp(K_\theta\, 2^{j/2})
 \ \ge\ \frac{c_5}{R_h}\exp(K_\theta h^\theta).
\]
All other contributions together are bounded above by \((n+1)\max(0,\mathrm{ess\,sup}\,\xi_0)\), deterministically on the probability-one event of the scenery upper bound. Consequently for every \(0<\gamma<\theta\) the last display implies (2) eventually, since \(\log n\le2h\) and \(R_h\) is polynomial up to logarithms. The windows \(h=2^m\) cover every sufficiently large physical \(n\), and countably many \(\theta\uparrow1\) prove the claimed range of \(\gamma\).

Under the additional upper tail in the theorem, for every \(\varepsilon>0\) the probability of some \(\xi_y^->\exp(h^{1+\varepsilon})\) among \(|y|\le R_h\) is at most \(C h^{-2\varepsilon}(\log h)^{B+6}\), again summable in \(m\). Hence for any horizon in the window, \(-Z_n/n\le(1+1/n)\exp(h^{1+\varepsilon})\) eventually by the range claim. Combine with (2) and send \(\gamma\uparrow1,\varepsilon\downarrow0\) through countably many choices for (3). The proof at the critical exponent relies on repeatedly visited negative sites at mesoscopic potential distances, rather than trying to find a single site whose scenery already outweighs the entire horizon on its first visit. Zindy's separate [Remark 3.5](https://arxiv.org/pdf/math/0610326#page=14) gives a power-rate refinement under a strictly heavier log-tail exponent below 2.
