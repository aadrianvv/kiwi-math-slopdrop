# The half-plane half-comb range has an occupation-clock limit
## Csáki–Földes Question 12, half-plane half-comb clause

Proposed proof, 19 December 2026. Not externally refereed. [Csáki–Földes, *Entropy* 26 (2024), 1082, §5, Question 12](https://www.mdpi.com/1099-4300/26/12/1082#sec5-entropy-26-01082) asks for the range of the K-comb and half-plane half-comb (HPHC) walks. This note treats HPHC only. The finite K-comb is a different regime. The [2011 original HPHC paper](https://ami.uni-eszterhazy.hu/uploads/papers/finalpdf/AMI_39_from29to44.pdf) and the survey's Theorem 9 already give the Brownian occupation clock in a stronger coordinate approximation. The [2022 HPHC local-time paper](https://arxiv.org/abs/2009.11767) treats local times and return probabilities, not the range. The one-dimensional occupation distribution below is the classical [Keilson–Wellner oscillating Brownian formula, Theorem 3](https://faculty.washington.edu/jonw/JAW-papers/jaw-keilson.JAP-78.pdf#page=6), also derived briefly below. The new assertion is the range law, not that clock or occupation distribution in isolation. A targeted search for the range in this model did not find the following theorem.

### 1. Statement

The graph has all vertical nearest-neighbor edges of \(\mathbb Z^2\) and its horizontal edges at levels \(y\ge0\), with no horizontal edges at \(y<0\). Let \(C_j=(X_j,Y_j)\) be discrete-time simple random walk started at \((0,0)\), and let \(R_n=|\{C_0,\dots,C_n\}|\). From a standard Brownian motion \(B\) started at zero define
\[
 A_+(u)=\int_0^u{\bf1}_{\{B_v\ge0\}}\,dv,\qquad
 a(u)=u+A_+(u),\qquad \tau=a^{-1},\qquad O(t)=2A_+(\tau(t)).
\]
Then, with the local \(J_1\) topology and continuous limit (or locally uniform convergence in distribution after interpolation),
\[
 \left(\frac{\log n}{n}R_{\lfloor nt\rfloor}\right)_{t\ge0}
       \ \Longrightarrow\ \big(\pi O(t)\big)_{t\ge0}.                    \tag{1}
\]
In particular, for \(A\sim{\rm Beta}(1/2,1/2)\),
\[
 \frac{\log n}{\pi n}R_n\Longrightarrow
 \frac{2A}{1+A},\qquad
 {\mathbb E} R_n\sim \pi(2-\sqrt2)\frac n{\log n}.                         \tag{2}
\]
The limit in the first part of (2) has density \(\sqrt2/[\pi(2-z)\sqrt{z(1-z)}]\) on \(0<z<1\). The distributional limit is nondegenerate. In particular no deterministic law of large numbers holds at this normalization. No almost-sure cluster set is asserted.

### 2. Trace folding and the planar range comparison

Write \(Q_n=\sum_{j=0}^{n-1}{\bf1}_{\{Y_j\ge0\}}\). Compress physical time by retaining only the steps starting at nonnegative height. A step from \((x,0)\) into the lower half-plane is recorded as an immediate self-loop, and the rest of that excursion is omitted. The walk in a negative tooth returns to the same \((x,0)\) almost surely. By the strong Markov property the upper trace is a Markov chain: away from the boundary it takes ordinary square-lattice steps, and at \((x,0)\) it moves left, right, or up, or holds, each with probability \(1/4\). It is thus equal in law to ordinary square-lattice simple random walk \(S\) folded by the map
\[
 \rho(x,y)=\begin{cases}(x,y),&y\ge0,\\(x,-1-y),&y<0.\end{cases}
\]
Indeed both lifts of each upper state have the same probabilities to move to each folded state. Let \(F_k\) be the range of the actual upper trace through its \(k\)-th step. Exactly
\[
 R_n^+:=|\{C_j:0\le j\le n,\ Y_j\ge0\}|=F_{Q_n}.                         \tag{3}
\]
This holds also during a lower excursion that has not finished by \(n\), since its initial self-loop adds no site. The clock \(Q\) and the actual upper trace need not be independent.

For the comparison in law, let \(D_k\) be the ordinary planar range of \(S\), and \(\widehat F_k\) its range after applying \(\rho\). The loss \(D_n-\widehat F_n\) is the number of pairs of reflected sites both visited. Put \(\ell=\lceil \sqrt n/(\log n)^2\rceil\). For pairs within distance \(\ell\) of the reflection line \(y=-1/2\), the loss is bounded by the number of visits to that strip, whose expectation is \(O(\ell\sqrt n)=O(n/(\log n)^2)\). Here the vertical coordinate of \(S\) is a lazy one-dimensional walk with uniformly bounded point probabilities \(C/\sqrt{j+1}\) at time \(j\).

For a pair outside the strip, at the first visit to either member the probability of hitting its partner within the remaining horizon is bounded by
\[
 \sup_{|w|\ge2\ell} {\mathbb P}_w(T_0\le n)
 \ \le\ \sup_{|w|\ge2\ell}
    \frac{\sum_{j=0}^{2n}{\mathbb P}_w(S_j=0)}
         {\sum_{j=0}^{n}{\mathbb P}_0(S_j=0)}
 \ \le\ C\frac{1+\log\log n}{\log n}.                                      \tag{4}
\]
The first bound follows by the strong Markov property: each hit by \(n\) produces the denominator in expected visits up to \(2n\). The denominator is of order \(\log n\) by the central binomial estimate on the allowed parity. The planar bound \(C(j+1)^{-1}\exp[-c|w|^2/(j+1)]\) follows from the one-dimensional binomial estimates for \(S^1+S^2\) and \(S^1-S^2\), which are independent simple walks in the diagonal coordinates. The sum for \(j+1<\ell^2\) is bounded by a constant by dyadic subdivision, and the rest is at most \(C(1+\log(n/\ell^2))\). Each visited pair outside the strip is charged to its chronologically earlier new site. Namely, at the first visit to any given site apply (4) and discard the condition that the other has not already been visited when taking the upper bound. Summing over sites gives \(C(1+\log\log n){\mathbb E}D_n/\log n\).

The [Dvoretzky–Erdős planar range law, §§2–5](https://digicoll.lib.berkeley.edu/record/112766/files/math_s2_article-25.pdf) gives \(D_n\log n/n\to\pi\) almost surely and \({\mathbb E}D_n\log n/n\to\pi\). Thus the loss bounds imply \(\widehat F_n\log n/n\to\pi\) in probability and in \(L^1\), hence the same for \(F_n\). For every fixed \(T<\infty\), testing first on a finite mesh of deterministic times in \([0,T]\) and then using monotonicity of \(F\) gives
\[
 \sup_{0\le k\le\lfloor nT\rfloor}\left|
          \frac{\log n}{n}F_k-\pi\frac{k}{n}\right|\longrightarrow0
               \quad\text{in probability}.                             \tag{5}
\]
For \(t>0\) each fixed mesh point uses \(\log n/\log\lfloor nt\rfloor\to1\), and \(F_0=1\) handles zero. Equation (5), not independence, permits the substitution of the **dependent** clock in (3).

### 3. The lower range and the actual occupation clock

The \(r\)-th start of a negative excursion, counted at its first step from height \(0\) to \(-1\), is a stopping time \(\sigma_r\). Given that start, its full height \(H_r\) has \({\mathbb P}(H_r\ge h)=1/h\), \(h=1,2,\ldots\), by gambler's ruin. The sites of any such excursion belong to one tooth and the number seen up to time \(n\) is at most \(\min(H_r,n)\). The number of starts by \(n\) is bounded by one plus the number of zero visits in the first \(n\) moves of the reduced vertical simple symmetric random walk, obtained by deleting horizontal steps. The expectation of this last count is \(O(\sqrt n)\). Consequently, using conditional expectation at each \(\sigma_r\) before summing over \(r\),
\[
 {\mathbb E}R_n^-
 \le \sum_{r\ge1}{\mathbb E}[{\bf1}_{\{\sigma_r\le n\}}\min(H_r,n)]
 \le C\log(n+1)\,{\mathbb E}\sum_{r\ge1}{\bf1}_{\{\sigma_r\le n\}}
 =O(\sqrt n\log(n+1)).                                                    \tag{6}
\]
No conditioning on the total excursion count is used. Monotonicity gives the uniform negligible-range assertion on compact intervals after multiplication by \(\log n/n\).

For the occupation clock, construct the walk from the reduced vertical simple walk \(V_m\) and independent mean-one geometric variables \(G_j\) on \(\{0,1,\dots\}\) counting the horizontal steps before the \(j\)-th vertical step when \(V_{j-1}\ge0\). Below zero set that number to zero. The physical time of the \(m\)-th vertical step and upper occupation up to that point are exactly
\[
 T_m=m+\sum_{j=1}^m G_j{\bf1}_{\{V_{j-1}\ge0\}},\qquad
 Q_{T_m}=\sum_{j=1}^m(1+G_j){\bf1}_{\{V_{j-1}\ge0\}} .
\]
Conditional on \(V\), Doob's \(L^2\) inequality bounds the square of the maximum centered geometric sum over \(m\le nT+1\) by \(C(nT+1)\) in expectation. Donsker's theorem and zero Lebesgue measure of Brownian zero times give convergence, jointly and locally uniformly in distribution, of the reduced vertical occupation sums divided by \(n\) to \(A_+\). For instance use a Skorokhod representation with local uniform convergence of the rescaled walk, then integrate indicators; the \(L^1\) error of the indicators bounds the supremum of the cumulative-integral error. So the two displayed clocks divided by \(n\) tend jointly to \(a\) and \(2A_+\). The inverse reduced-epoch clock tends to \(\tau\), since \(a\) is continuous and satisfies \(a(v)-a(u)\ge v-u\) for \(v\ge u\). Between successive vertical epochs the upper clock differs from its value at the earlier epoch by at most \(1+\max_{j\le nT+1}G_j=o_{\mathbb P}(n)\) on physical time \([0,nT]\). Hence \(n^{-1}Q_{\lfloor nt\rfloor}\Rightarrow O(t)\). Combining (3), (5), and (6) proves (1).

### 4. One-time distribution and expectation

For completeness the oscillating Brownian occupation formula in this normalization follows directly. Brownian scaling gives \(O(t)/t\stackrel d=O(1)\). For \(\lambda\ge0\), therefore,
\[
 {\mathbb E}(1+\lambda O(1))^{-1}
 ={\mathbb E}\int_0^\infty e^{-t-\lambda O(t)}\,dt .
\]
Substitute \(t=a(u)\). The time integral becomes the Brownian resolvent with killing rates \(c_+=2(1+\lambda)\), \(c_-=1\) and reward rates \(g_+=2\), \(g_-=1\). Let \(f\) solve \(\tfrac12 f''-c_\pm f=-g_\pm\) on the two open half-lines, be bounded, and have continuous value and derivative at zero. Its restrictions are
\[
 \begin{split}
 f(x)&=(1+\lambda)^{-1}+(f(0)-(1+\lambda)^{-1})e^{-2\sqrt{1+\lambda}\,x},
                       &&x>0,\\
 f(x)&=1+(f(0)-1)e^{\sqrt2 x}, &&x<0.
 \end{split}
\]
Itô's formula has no interface local-time term since \(f'\) is continuous, and the killed terminal expectation tends to zero since the killing rate is at least one. Thus matching derivatives gives the transform
\[
 f(0)=\frac{1+\sqrt2/\sqrt{1+\lambda}}{1+\sqrt{2(1+\lambda)}} .
\]
For an ordinary arcsine variable \(A\), \({\mathbb E}(1+s A)^{-1}=(1+s)^{-1/2}\) (substitute \(A=\sin^2\theta\) in the arcsine integral). Applying this identity to \((1+A)/(1+(1+2\lambda)A)\) gives the same transform. Compact support makes the transform determine the law. This yields the density in (2) by change of variables, and \({\mathbb E}O(1)=2-2{\mathbb E}(1+A)^{-1}=2-\sqrt2\).

Finally \(F_{Q_n}\le F_n\) in the actual trace, and \(F_n\log n/n\) is uniformly integrable (in law bounded by \(D_n\log n/n\), which converges to \(\pi\) in \(L^1\) by the planar range law). Equation (6) removes the lower range in \(L^1\). Thus (1) at \(t=1\) also gives the expectation equivalent in (2).