# The sharp return-time rate for multiple covering of a random-walk range

Let \(S\) be simple symmetric random walk on \(\mathbb Z\) from \(0\), \(\tau_m\) its \(m\)-th positive return to \(0\), and \(L_n(x)=\#\{0\le j\le n:S_j=x\}\). Then
\[
 \boxed{\displaystyle
 \limsup_{m\to\infty}
 \frac{\min_{x:L_{\tau_m}(x)>0}L_{\tau_m}(x)}
      {\log\log \tau_m}
 =\frac{1}{2\log 2}\quad\text{almost surely}.}
 \tag{1}
\]
This is a quantitative theorem **at returns to the origin**, not a claim about the sharp limsup over all times.

[Erdős–Révész (1987), §2.4 Problem 12](https://renyi.hu/~p_erdos/1987-26.pdf#page=4) asks whether for fixed \(r\) there can be infinitely many times at which every visited site has been visited at least \(r+1\) times. The affirmative all-\(r\) answer is prior: [Bálint Tóth, *Multiple covering of the range of a random walk on Z*, Studia Sci. Math. Hungar. 31 (1996), 355–359](https://research-information.bris.ac.uk/en/publications/multiple-covering-of-the-range-of-a-random-walk-on-z/), as explained with its Ray–Knight context in [Shi–Tóth (2000), §4.1](https://arxiv.org/pdf/math/0006173#page=11). The new claim here is the exact rate and constant (1), not that qualitative answer. [Tóth's publication list](https://math.bme.hu/~balint/elemek/tbpubl.htm) says the 1996 electronic version is unavailable, and I did not verify its full quantitative contents directly. Targeted searches did not locate (1); this is not an exhaustive priority claim.


The distinct unrestricted-time rate \(1/\log 2\) was already proved by [Feng–Hao, *Exact Limsup Growth of Rarely Visited Sites for One-Dimensional Simple Random Walk*, Theorem 1.1 (September 2025)](https://arxiv.org/abs/2509.19809). The novelty claim here is solely for the restriction to returns and its smaller constant.

### 1. The excursion profile and a uniform good-height estimate

Positive and negative excursions from zero are independent samples of a sign (fair) and a reflected positive excursion. In a positive excursion of height \(h\), let \(Z_j\) be the number of upcrossings of the edge \((j,j+1)\), \(j\ge0\). Here \(Z_0=1\), and \((Z_j)\) is the critical branching process with offspring law \(2^{-k-1}\), \(k\ge0\). For each entrance at one level from below, independent fair trials give its number of up-excursions from that level before the down-exit, yielding the geometric offspring; the strong Markov property gives the branching diagram. The height \(H\) is the extinction index: \(Z_{h-1}>0,Z_h=0\) when \(H=h\). The excursion local time at site \(x\ge1\) is \(Z_{x-1}+Z_x\), by counting entrances from either direction.

Writing \(p_b(x,y)\) for the \(b\)-generation transition probability from \(x\) ancestors, iteration of \(s\mapsto(2-s)^{-1}\) gives
\[
 \mathbb P_1(Z_b=0)=\frac b{b+1},\qquad
 p_b(1,y)=\frac1{(b+1)^2}\left(\frac b{b+1}\right)^{y-1}\quad(y\ge1),
 \qquad \mathbb P(H=h)=\frac1{h(h+1)} .
 \tag{2}
\]
In particular \(\mathbb P(H\ge h)=1/h\). Also, for \(x,y\ge1\) and \(b\ge1\),
\[
 \frac{x}{(b+1)^2}\left(\frac b{b+1}\right)^{x+y-2}
 \ \le p_b(x,y)\ \le\ \frac{xy}{(b+1)^2}.
 \tag{3}
\]
For the lower bound keep only the event that one family survives with size \(y\) and all other families are extinct. For the upper bound at least one family has size in \([1,y]\), whose probability is at most \(y/(b+1)^2\).

We show the following quantitative claim, with absolute constants \(c,C>0\): for integer \(R\ge4\), conditionally on \(H=h\ge C R^3\), with probability at least \(c2^{-R}\) the site local time of the excursion is at least \(R\) throughout \([R+1,h]\). In fact we arrange \(Z_{h-1}=R\) and \(Z_j\ge r=\lceil R/2\rceil\) for \(R\le j\le h-1\). Notice that nothing is required at \(Z_0=1\) or at the low sites, which will already be covered by earlier excursions.

For the process killed at zero let \(p=p_1\). For positive \(x,y\),
\[
 p(x,y)=2^{-x-y}\binom{x+y-1}{y},\qquad
 q(x,y)=\frac yx p(x,y)=p(y,x).
 \tag{4}
\]
The \(q\) process is Markov, by the critical mean, and its conditional next mean from \(x\) is \(x+2\), by the offspring variance \(2\). Moreover \(1/Z_j\) is a nonnegative supermartingale under \(q\), because the expected reciprocal after one step is \(\mathbb P_x(Z_1>0)/x\). Optional stopping therefore gives probability at most \(r/x\) of ever falling below \(r\) from \(x\ge r\).

Take \(J=\lceil C_0 R^3\rceil\), with an absolute constant to be fixed, and \(U=100(J+R)\). The initial window of a \(q\) process from 1 has an absolute positive probability that \(Z_R\in[2R,4R]\), all \(Z_j\ge r\) for \(R\le j\le J\), and \(Z_J\le U\). Indeed \(q^R(1,x)=x p_R(1,x)\) gives the first event uniformly by (2); conditional on it, use the reciprocal supermartingale to avoid the lower set, and Markov's inequality for the endpoint (its mean is at most \(4R+2J\)). Independently, a \(q\) process from \(R\), run for \(J\) steps, has absolute positive probability to stay at least \(r\) and end at most \(U\), by the same two estimates.

To splice these windows into the original excursion given \(H=h\), use the first window forward from generation zero and the second window backward from generation \(h-1\), with \(Z_{h-1}=R\). Let \(x,y\) be the two internal endpoints and \(b=h-1-2J\) their separation. By (4), the weight of the original initial transitions equals that of the first \(q\) window divided by \(x\), and the original terminal transitions read backward equal those of the second \(q\) window. The extinction step from \(R\) contributes \(2^{-R}\). Thus their density relative to the two independent \(q\) windows is
\[
 2^{-R}\frac{p_b(x,y)}{x\,\mathbb P(H=h)} .
\]
Uniformly for \(x,y\le U\), (2)–(3) give that this is at least \(c_1 2^{-R}\) if \(h\ge C R^3\) and \(C\) is chosen sufficiently large relative to \(C_0\) (so \(b\ge4U\)). Therefore the good-window event conditioned on \(H=h\), including the terminal value \(R\), has probability \(\ge c_2 2^{-R}\), with \(c_2\) independent of \(C_0,R\).

For any intermediate \(J<j<h-1-J\), the probability that \(1\le Z_j<r\) and \(Z_{h-1}=R\) given \(H=h\) is bounded using (2)–(3) by
\[
 \frac{2^{-R}}{\mathbb P(H=h)}
 \sum_{z=1}^{r-1}p_j(1,z)p_{h-1-j}(z,R)
 \ \le C_1 R^3\,2^{-R}\left(\frac1{(j+1)^2}+\frac1{(h-j)^2}\right).
\]
We used \(h(h+1)/[(j+1)^2(h-j)^2]\le2[(j+1)^{-2}+(h-j)^{-2}]\). Summing gives at most \(C_2 R^3 2^{-R}/J\), which is \(\le (c_2/2)2^{-R}\) for fixed sufficiently large \(C_0\). Subtract it from the good-window lower bound. All remaining interior sites in \([R+1,h-1]\) have \(Z_{x-1}+Z_x\ge2r\ge R\), and the top site \(h\) has exactly \(R+0\). This proves the claim with absolute polynomial height threshold.

### 2. Upper bound at returns

In the positive-excursion height sequence, and independently in the negative sequence, consider successive strict records. From height \(h\) the next record has the height law conditional on exceeding \(h\), hence is at least \(2h\) with probability \((h+1)/(2h)\ge1/2\). In particular the expectation of the reciprocal of the \(j\)-th record height is at most \((3/4)^{j-1}\). Markov and Borel–Cantelli show that these heights grow at least as \((5/4)^j\) eventually. The maximum of the first \(m\) excursions is at most \(m^3\) eventually (use the \(1/h\) tail, a union bound on dyadic \(m\), then monotonicity). Consequently both record counts up to excursion number \(m\) are \(O(\log m)\) almost surely, with a deterministic eventual constant.

At record height \(h\) the probability of a tie before the next strict record on the same side is the probability that the first following height \(\ge h\) equals \(h\), namely \(1/(h+1)\) by (2). The sum of the expectations over record indices is finite by the reciprocal estimate. Thus only finitely many strict records ever tie. Eventually, at every return, each current extremal site on each side has been visited **only in the unique current record excursion of that sign**. Conditionally on height \(h\), its local time has law \(Z_{h-1}\), and (2) and the final extinction probability give
\[
 \mathbb P(Z_{h-1}\ge R\mid H=h)\le 4\,2^{-R}
 \quad(R\ge1).
\]
Indeed \(\mathbb P(Z_{h-1}=w\mid H=h)\le2\,2^{-w}\) for \(w\ge1\), also when \(h=1\). Conditional on the entire signs and heights, the shapes of distinct excursions are independent. Hence for each current pair of untied opposite-sign records the probability both top sites have local time at least \(R\) is \(\le16\,2^{-2R}\).

On the excursion-index interval \([e^{2^k},e^{2^{k+1}}]\), for almost every signs-and-heights environment and all sufficiently large \(k\), there are at most \(C 2^{k+1}\) current record pairs in total, all untied. For \(R=\lceil(1+\epsilon)k/2\rceil\), the sum over such log-dyadic intervals of the conditional bad-event probabilities is finite. Conditional Borel–Cantelli and \(\log_2\log m\ge k\) prove that the limsup of the minimum divided by \(\log_2\log m\) is at most \(1/2\).

### 3. Matching lower bound at returns

Use successive independent blocks of \(N_j=(j!)^2\) full excursions, and \(M_j=\sum_{i\le j}N_i\). Almost surely eventually all excursions preceding block \(j\) have height \(<N_j\): by the \(1/h\) tail the failure probability is at most \(M_{j-1}/N_j=O(j^{-2})\). Let \(R_j=\lfloor \tfrac12(1-\epsilon)\log_2 j\rfloor\) for \(0<\epsilon<1\). On each side the count of preceding excursions of that sign and height \(\ge R_j\) is binomial with mean \(M_{j-1}/(2R_j)\); Chernoff bounds and Borel–Cantelli show this count is eventually at least \(R_j\). Thus all sites \(1\le |x|\le R_j\) are already covered that many times.

For sufficiently large \(j\), the probability that a single excursion has a prescribed sign, height \(\ge N_j\), and the good profile of §1 at \(R_j\) is at least \(c2^{-R_j}/(2N_j)\). The probability in block \(j\) of exactly two excursions of height \(\ge N_j\), one of each sign and both good, is then at least
\[
 N_j(N_j-1)\left(\frac{c2^{-R_j}}{2N_j}\right)^2
                   (1-1/N_j)^{N_j-2}
 \ \ge c_3\,2^{-2R_j}.
\]
The events are independent across blocks and the sum of their probabilities diverges, so infinitely many occur. At the return at the end of such a block, the two good excursions give the current extremes of each sign, cover every visited site outside \([-R_j,R_j]\) at least \(R_j\) times, and all sites inside were already covered (zero by returns). Thus the minimum is at least \(R_j\) infinitely often. Since \(\log\log M_j\sim \log j\), this gives the lower constant \(1/2\) in base-two units after taking \(\epsilon\downarrow0\).

Finally \(\tau_m\ge2m\) and is at most a fixed power of \(m\) eventually: a return excursion length has finite moment of any order \(\theta<1/2\) by the classical \(O(t^{-1/2})\) first-return tail, and subadditivity of \(x^\theta\), Markov and Borel–Cantelli along dyadic \(m\) give \(\tau_m\le C(\omega)m^q\) for any fixed \(q>1/\theta\). Monotonicity extends from dyadics. Hence \(\log\log \tau_m=\log\log m+O(1)\), giving (1).
