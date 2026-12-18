# Exact hitting asymptotics for the sum of independent random walks

Let \(N\ge1,\ d>2N\), and \(S^1,\ldots,S^N\) be independent nearest-neighbor symmetric simple random walks on \(\mathbb Z^d\), started at zero. Write \(R^i_n=\{S^i_0,\ldots,S^i_n\}\), \(R^i_\infty=\bigcup_n R^i_n\), \(G(z)=\sum_{m\ge0}\Pr(S^1_m=z)\), and \(G_k=G^{*k}\), with \(G_0=\mathbf1_{\{0\}}\). Define the almost-sure sausage rate \(f_N(A)\) of [Asselah–Okada–Schapira–Sousi, Theorem 1.3](https://math.univ-lyon1.fr/~schapira/articlespdf/Spitzer.PTRF.pdf#page=7) for a finite nonempty set \(A\):
\[
f_N(A)=\lim_{n\to\infty}\frac{|A+R^1_n+\cdots+R^N_n|}{n^N}.
\]

**Theorem.** With all these parameters fixed and \(|x|\to\infty\),
\[
\frac{\Pr((x+R^1_\infty+\cdots+R^N_\infty)\cap A\ne\varnothing)}
{G_N(x)}
\longrightarrow f_N(A)
 =\sum_{a\in A}\mathbb E\!\left[\frac1{\#\{t\in\mathbb Z^N:
           a+\sum_{i=1}^N\widetilde S^i_{t_i}\in A\}}\right].
\tag{1}
\]
Here the \(\widetilde S^i\) are independent two-sided symmetric walks rooted at zero, with independent halves. The limiting full centered set of hit tuples conditional on hitting, when rooted at a uniformly selected hit tuple, is the two-sided law rooted at uniform \(a\in A\), tilted by the reciprocal of its number of hits. This convergence is in total variation on finite marked configurations, not merely that of a bounded index window.

This answers the first question under “Hitting Times” in [Asselah–Okada–Schapira–Sousi, §7](https://math.univ-lyon1.fr/~schapira/articlespdf/Spitzer.PTRF.pdf#page=32), DOI [10.1007/s00440-024-01352-7](https://doi.org/10.1007/s00440-024-01352-7), first preprint [arXiv:2308.12948](https://arxiv.org/abs/2308.12948). Their Theorem 1.5 and Proposition 1.6 give comparability, and their Lemma 2.4 already identifies \(f_N\) by a lexicographic escape event involving two-sided walks. Their Lemma 3.3 and Claim 3.4 already use the related untruncated three-leg Green convolution; the proof here keeps the time-separation restriction for tightness. The new claim is exact asymptotic equality with \(f_N\) and the centered cluster law. The case \(N=1\) in (1) is classical (last exit). The second question in the same paragraph, for a sum of invariant tree ranges, is not addressed. Fitzsimmons–Salisbury's earlier potential-theoretic comparison and the 2024/25 [Minkowski sums of fractal percolations and random sets](https://arxiv.org/abs/2412.16415) are not exact far-asymptotic statements in this scope.

## 1. Green facts and an exact size bias

The standard bipartite local CLT for simple walk ([Lawler–Limic, Chapter 2](https://www.cambridge.org/core/books/abs/random-walk-a-modern-introduction/local-central-limit-theorem/2D2908A7742FFBEF09AFDA3E1F314582)) gives
\[
G_k(z)\sim c_{d,k}|z|^{2k-d},\qquad
c_{d,k}=\frac{(d/2)^k\Gamma(d/2-k)}{\pi^{d/2}\Gamma(k)},\qquad
G_k(z)\le C_{d,k}(1+|z|)^{2k-d}
\tag{2}
\]
for \(1\le k\le N\). Indeed \(G_k(z)=\sum_{m\ge0}\binom{m+k-1}{k-1}p_m(z)\). The local CLT on the matching parity gives \(p_m(z)\sim 2(d/(2\pi m))^{d/2}e^{-d|z|^2/(2m)}\), uniformly on fixed compact ranges of \(m/|z|^2\) in \((0,\infty)\); the factor \(2\) cancels the parity mesh. The bound \(p_m(z)\le C m^{-d/2}e^{-c|z|^2/m}\) for \(m\ge1\) follows by splitting the walk into two near-halves, at least one displaced by \(|z|/2\), using the uniform LLT bound on the other and the coordinate Hoeffding tail on the first. This controls both ends of the Riemann integral (and treats finitely many small \(m\) separately). The given constant follows by integrating \(s^{k-1-d/2}e^{-d/(2s)}\) over \(s>0\). In particular \(G_k(z+e)/G_k(z)\to1\) for each fixed lattice shift \(e\).

Put \(X_t=\sum_i S^i_{t_i}\) for \(t\in\mathbb N_0^N\), and \(L=L_x=\#\{t:x+X_t\in A\}\), counting tuples (not distinct sites). Then
\[
M_x=\mathbb E L=\sum_{a\in A}G_N(a-x)\sim |A|G_N(x).
\]
In particular \(L<\infty\) a.s. Define \(\mathbb P_x^*\) on paths together with a marked hit \((t,a)\) by summing the original path law restricted to \(x+X_t=a\) over \((t,a)\) and normalizing by \(M_x\). Its path marginal is \(L\)-size-biased, and conditional on the paths the mark is uniform among hit tuples. Therefore
\[
\Pr(L>0)=M_x\,\mathbb E_x^*[1/L].
\tag{3}
\]
For each marked hit record \(a\) and the full configuration \(\mathcal C_x=\{(v-t,x+X_v):v\in\mathbb N_0^N,\ x+X_v\in A\}\subset\mathbb Z^N\times A\).

## 2. Palm limit on every fixed window

Fix an integer \(R\ge1\). Under \(\mathbb P_x^*\), the probability that some \(t_i<R\) tends to zero. Fixing this coordinate and summing over the others in the defining mass gives a finite sum of \(G_{N-1}\) at fixed shifts of \(a-x\), averaged over at most \(R\) increments of the \(i\)-th walk. This is \(O_R((1+|x|)^{2(N-1)-d})\) if \(N\ge2\), by (2), and is eventually zero for \(N=1\).

On \(t_i\ge R\) for all \(i\), prescribe all increments from \(t_i-R+1\) through \(t_i+R\) in each walk. Let \(D\) be the sum of the prescribed increments before the marked time, including the step to \(t_i\). By independence of increments, summing over \(t\ge(R,\ldots,R)\) gives exactly the ordinary probability of those prescribed increments multiplied by \(G_N(a-x-D)\). There are finitely many patterns, all with bounded \(D\); divide by \(M_x\) and use (2). Thus \(a\) tends to uniform in \(A\), independently of the window of all recentered walks. The backward halves use reflected increments, which have the same law by symmetry. The centered hit configurations in \([-R,R]^N\times A\) consequently converge in total variation to
\[
\mathcal C(a)=\{(v,a+\widetilde X_v):v\in\mathbb Z^N,\ a+\widetilde X_v\in A\},
\qquad \widetilde X_v=\sum_i\widetilde S^i_{v_i}.
\]
The two-sided limit has finitely many hits a.s., since splitting into the \(2^N\) orthants and summing gives expected number at most \(2^N\sum_{b\in A}G_N(b-a)\). It has at least one hit.

## 3. Remote hits are negligible under the Palm law

We prove
\[
\lim_{R\to\infty}\limsup_{|x|\to\infty}
\mathbb E_x^*\#\{(z,b)\in\mathcal C_x:\|z\|_\infty>R\}=0.
\tag{4}
\]
For each fixed \(a,b\in A\) sum joint probabilities over pairs \((t,v)\) with \(\|v-t\|_\infty>R\) and \(x+X_t=a,\ x+X_v=b\). For each pair let \(m_i=\min(t_i,v_i)\), and let \(J\) be the indices where \(t_i>v_i\), assigning equal times to its complement. The base sum \(X_m\), the \(t\)-branch increments in \(J\), and the \(v\)-branch increments outside \(J\) use disjoint increments. Put \(j=|J|\), \(y=a-x\), \(e=b-a\). Removing the strict-time requirements from \(J\) only increases the sum. Summing \(m\), then the branch durations, bounds the joint sum for this \(J\) by
\[
\sum_{w\in\mathbb Z^d}G_N(y-w)\,H_{j,R,e}(w),\qquad
H_{j,R,e}(w)=
\sum_{\substack{r\in\mathbb N_0^j,\;s\in\mathbb N_0^{N-j}\\
                 \max(\|r\|_\infty,\|s\|_\infty)>R}}
p_{|r|_1}(w)p_{|s|_1}(w+e).
\tag{5}
\]
An empty branch has total duration zero and maximum zero. For \(j=0\) or \(N\), the factor \(p_0\) pins \(w\) to \(0\) or \(-e\); its coefficient tends to zero as \(R\to\infty\) by finiteness of \(G_N\) at that site. The ratio of the other \(G_N\) factor to \(G_N(y)\) tends to one.

For \(1\le j<N\), \(0\le H_{j,R,e}(w)\le G_j(w)G_{N-j}(w+e)\le C_e(1+|w|)^{2N-2d}\), a summable bound because \(d>2N\), and each \(H_{j,R,e}(w)\to0\) as \(R\to\infty\). On \(|w|\le |y|/2\), the Green ratio \(G_N(y-w)/G_N(y)\) is bounded by (2), so this part divided by \(G_N(y)\) has \(\limsup\) bounded by \(C\sum_w H_{j,R,e}(w)\), tending to zero. On \(|w|>|y|/2\), \(|y-w|\le |y|/2\), the product bound is \(O_e(|y|^{2N-2d})\), and summing \(G_N(y-w)\) on this ball is \(O(|y|^{2N})\), giving \(O_e(|y|^{4N-2d})=o(G_N(y))\). On the rest, \(|y-w|>|y|/2\) gives a bounded Green ratio and the \(|w|>|y|/2\) tail of the same summable bound tends to zero. Summing over sign subsets and \(a,b\), then dividing by \(M_x\), proves (4).

Now truncate both finite configurations to \([-R,R]^N\). Their window laws converge in total variation by §2. Under the original Palm law the chance of any outside point obeys (4) by Markov; in the limiting two-sided law it tends to zero by finiteness. This proves total variation convergence of \((a,\mathcal C_x)\) to \((a,\mathcal C(a))\), with \(a\) uniform. Applying the bounded function \(1/|\mathcal C_x|=1/L\) in (3) yields the normalized hitting limit as the sum in (1). The same identity with any bounded configuration test, divided by \(\mathbb E_x^*[1/L]\), gives the stated reciprocal bias for the conditional configuration with a uniform hit mark. The limiting denominator is positive since each two-sided \(L\) is finite and at least one.

## 4. Equality with the existing sausage growth rate

For \(I_n=\{0,\ldots,n\}^N\), let \(m_n(z)=\#\{(t,a):t\in I_n,\ a\in A,\ X_t+a=z\}\). Exactly,
\[
|A+R^1_n+\cdots+R^N_n|
=\sum_{t\in I_n}\sum_{a\in A}m_n(X_t+a)^{-1}.
\tag{6}
\]
For fixed \(t,a\), by recentering increments the law of this multiplicity is that of \(\#\{v\in I_n-t:a-\widetilde X_v\in A\}\). By joint sign symmetry it also equals the law with \(+\widetilde X_v\). When every coordinate of \(t\) is at least \(R\) from the two time faces, its count on the same two-sided sample is between the count on \([-R,R]^N\) and its full count on \(\mathbb Z^N\). Both reciprocal bounds converge in expectation to the latter reciprocal as \(R\to\infty\). The fraction of exceptional \(t\)'s tends to zero for each fixed \(R\), and all reciprocal terms are at most one. Average (6) by \((n+1)^N\), let \(n\to\infty\), then \(R\to\infty\). The limit in expectation is precisely the sum in (1). Since the normalized sausage is bounded by \(|A|\) and converges almost surely to deterministic \(f_N(A)\) by the original authors' Theorem 1.3 (and using \(n^N\) or \((n+1)^N\) makes no difference), this proves the identification.
