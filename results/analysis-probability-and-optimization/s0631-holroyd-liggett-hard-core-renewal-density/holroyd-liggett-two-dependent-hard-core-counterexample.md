# A stationary two-dependent hard-core process above density one third

Research proof draft, 17 December 2026. Independently checked; targeted literature search found no prior answer to the proposed value.

**Theorem.** There is a stationary \(2\)-dependent process \(X\in\{0,1\}^{\mathbb Z}\) with \(X_iX_{i+1}=0\) almost surely for every \(i\) and \(\mathbb P(X_i=1)=7/20>1/3\). Consequently the answer to the proposed numerical value \(1/3\) in [Holroyd–Liggett, Finitely dependent coloring, Open Problems (iii), p. 39](https://arxiv.org/pdf/1403.2448#page=39) is negative. The true maximal density is not determined here. This process is a stationary renewal process; it is not asserted to extend to a 3-coloring. In particular this does not answer the distinct 2-dependent 3-coloring uniqueness question.

## 1. A positive first-return distribution

We seek a discrete-time renewal process whose return probabilities started at a renewal are
\[
 u_0=1,\quad u_1=0,\quad u_2=q=\frac9{20},\quad
 u_n=p=\frac7{20}\quad(n\ge3).
\]
Its desired renewal generating function is \(U(z)=1+qz^2+pz^3/(1-z)=D(z)/(1-z)\), with
\[
 D(z)=1-z+\frac9{20}z^2-\frac1{10}z^3
     =(1-z/2)(1-z/2+z^2/5).
\]
Thus define \(F(z)=1-(1-z)/D(z)\). This is indeed the generating function of a probability distribution \((f_n)\) on gaps \(n\ge2\). The first coefficients are
\[
 f_0=f_1=0,\quad f_2=\frac9{20},\quad f_3=\frac7{20},\quad
 f_4=\frac{59}{400},\quad f_5=\frac7{200}.
\]
For \(n\ge6\), decompose
\[
 \frac{1-z}{D(z)}
       =-\frac{5/4}{1-z/2}+
        \frac{9/4-z/2}{1-z/2+z^2/5}.
\]
Writing \(g_n\) for the Taylor coefficients of the second fraction, \(g_0=9/4,\ g_1=5/8\) and the recurrence has roots \(1/4\pm i\sqrt{11/80}\), of absolute value \(1/\sqrt5\). Set \(\cos\theta=\sqrt5/4\) and \(\sin\theta=\sqrt{11}/4\); then
\[
 g_n=5^{-n/2}\left(\frac94\cos(n\theta)
                  +\frac14\sqrt{\frac5{11}}\sin(n\theta)\right),
 \qquad |g_n|\le \sqrt{\frac{56}{11}}\,5^{-n/2}.
\]
For \(n\ge6\), the square of the amplitude after dividing by \(2^{-n}\) is at most \((56/11)(4/5)^6<(5/4)^2\). Therefore \(f_n=(5/4)2^{-n}-g_n>0\). All poles of \(F\) have absolute value \(>1\), so summing the generating function at 1 gives \(F(1)=1\) and the finite mean is \(F'(1)=1/D(1)=20/7\).

## 2. Stationarity and full setwise two-dependence

Use the stationary version of the countdown Markov chain on \(\mathbb Z_{\ge0}\): from state 0 draw \(J\) with \(\mathbb P(J=n)=f_n\), then move to \(J-1\); from state \(k\ge1\) deterministically move to \(k-1\). The stationary law is
\[
 \pi(k)=\frac{\mathbb P(J>k)}{\mathbb E J}\quad(k\ge0),
\]
since \(\pi(k+1)+\pi(0)f_{k+1}=\pi(k)\) with \(f_1=0\). Use this law to obtain the stationary two-sided chain, and let \(X_i\) indicate state 0 at time \(i\). There is no gap of length one and \(\pi(0)=p\).

Starting at state 0, the renewal equation for the probabilities of a return at exact time \(n\) (whether or not it is the first return) has generating function \(1/(1-F)=U\), so their values are the stipulated \(u_n\). The renewal property then gives, for any nonempty finite set \(S=\{i_1<\cdots<i_s\}\),
\[
 \mathbb E\prod_{i\in S}X_i
       = p\prod_{\ell=1}^{s-1} u_{i_{\ell+1}-i_\ell}.
\]
Equivalently, cut \(S\) at each consecutive gap of at least three. Each resulting component gets its own factor \(p\); within it each gap is either one (making the product zero) or two (giving \(q\)). If two finite sets have mutual distance greater than two, each such component of their union lies entirely in one of them, including when their locations interlace. The components computed in each set separately are unchanged: inserting points of the other set cannot split an internal gap of at most two and cannot connect across a gap of at least three. Thus the product moments factor between the two sets, also for arbitrary subsets of those sets. Inclusion–exclusion expresses patterns with zero entries in these product moments, giving independence of the full restrictions. This is \(2\)-dependence in the strong setwise sense, not merely pairwise independence.

## 3. Exact target and remaining issue

Holroyd and Liggett's question asks separately for the largest stationary \(k\)-dependent hard-core one-site marginal and whether it is \(1/3\) for \(k=2\), the density of local maxima in an i.i.d. continuous sequence. The displayed example settles the latter in the negative and gives the lower bound \(p_2\ge7/20\); it does not identify \(p_2\) or establish its critical law. Targeted searches for this exact question, two-dependent hard-core processes, finitely dependent renewal sequences, and this value found the original question but nothing proving the same negative answer. The renewal generating-function identity is classical; priority of its particular positive realization is provisional.
