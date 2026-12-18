# Cameron's Stirling-transform asymptotic ratio question

Let \(a_n\) be an eventually positive real sequence and \(b_n=\sum_{k=0}^n S(n,k)a_k\), with \(S(n,k)\) the Stirling numbers of the second kind. For any \(c>1\),
\[
\boxed{\quad \frac{b_n}{a_n}\longrightarrow c
\quad\Longleftrightarrow\quad
\frac{a_n}{n^2 a_{n-1}}\longrightarrow \frac1{2\log c}.\quad}               \tag{1}
\]
Equivalently the sequences in question are exactly \(a_n=(n!)^2(2\log c)^{-n}e^{h_n}\) eventually, for real \(h_n\) with \(h_n-h_{n-1}\to 0\). The endpoint \(b_n/a_n\to 1\) also has an exact criterion: \(a_n/(n^2a_{n-1})\to+\infty\).

This answers the asymptotic question for positive sequences in [Peter J. Cameron's old problem list, Problem 47 (list dated 2013)](https://cameroncounts.github.io/web/QM/oldprob.html). The wording does not expressly require positivity; a real sign-changing warning is given below. For one exact motivating example, [Cameron, Prellberg and Stark, *Asymptotic enumeration of incidence matrices*, Proposition 2](https://arxiv.org/pdf/math/0511008#page=5) identifies the Stirling transform of \(n!F(n)\), with \(F(n)\) the incidence-matrix count, as the square of the total-preorder count. They prove the two separate asymptotics, which give \(c=\exp((\log 2)^2/2)\). This is a known example, not an input to the classification. Searches for the exact question and converse under Stirling-transform and ratio-asymptotics terminology found the incidence-matrix/partition examples but not the general equivalence.

## 1. The normalized kernel

Put \(u_n=a_n/(n!)^2\) and
\[
 K_{n,j}=S(n,n-j)\frac{((n-j)!)^2}{(n!)^2},\qquad 0\le j\le n,
\]
and extend \(K_{n,j}\) by zero for \(j>n\). For every fixed \(j\), \(K_{n,j}\to (2^j j!)^{-1}\). Indeed the partitions with \(j\) nonsingleton blocks, each a pair, give \((n)_{2j}/(2^j j!)\). All other partitions of \(n\) points into \(n-j\) blocks have at most \(2j-1\) nonsingleton vertices, and number \(O_j(n^{2j-1})\). Here \((n)_i\) denotes the falling factorial. Uniformly,
\[
 0\le K_{n,j}\le\frac{(e^2/2)^j}{j!}.                                    \tag{2}
\]
Map a partition to the graph formed by joining the least label of each block to every other element of that block. This is an injection into the \(j\)-edge graphs on \([n]\), as the components recover the partition. Also \((n)_j\ge(n/e)^j\): the geometric mean of the largest \(j\) of \(1,\ldots,n\) is at least \((n!)^{1/n}\), and \(\log(n!)\ge\int_1^n\log x\,dx\). These give (2).

The exact equation is
\[
 (b_n/a_n-1)u_n=\sum_{j\ge1}K_{n,j}u_{n-j},                               \tag{3}
\]
with zero summands for \(j>n\). Suppose the left coefficient tends to \(c-1>0\). For large \(n\) the right side is at least its \(j=1\) term. Indeed, if finitely many \(a_k\) are not positive, group all terms with \(k\le K\) for a fixed index \(K\ge 1\) above those exceptions, with \(a_K>0\). Their unnormalized sum is eventually positive since \(S(n,k)\sim k^n/k!\) at fixed \(k\ge1\), \(S(n,0)=0\) for \(n>0\), and \(K\) is the largest such index. All other terms apart from the diagonal are positive. Since \(K_{n,1}\to1/2\), we obtain \(u_{n-1}/u_n\le A\) eventually, where \(A\ge1\) is fixed. Iteration, absorbing the finitely many initial \(u_k\) in one constant, gives
\[
 |u_{n-j}|/u_n\le C A^j\qquad(0\le j\le n,\ n\text{ large}).
\tag{4}
\]
Now (3), using (4) referenced to \(n-1\) on its right side and summing (2), gives \(u_n/u_{n-1}\le B\) eventually. Hence the local ratios are bounded away from zero and infinity.

## 2. The positive two-sided limit is constant

Write \(\alpha=\log c\) and \(v_n=(2\alpha)^n u_n\). From any sequence \(n_i\to\infty\), a diagonal subsequence gives \(v_{n_i+t}/v_{n_i}\to w_t\in(0,\infty)\) for every \(t\in\mathbb Z\). The two ratio bounds ensure the positivity and finiteness, and (2) and (4) allow dominated convergence in (3), giving
\[
 w_t=\sum_{j\ge1}q_jw_{t-j},\qquad
 q_j=\frac{\alpha^j}{j!(e^\alpha-1)}.                                    \tag{5}
\]
This is a probability on the positive integers. In particular \(w_{t-j}\le q_1^{-j}w_t\).

Here is a renewal proof that every such positive two-sided sequence is constant. Take independent jumps with law \(q\); their partial sums are strictly increasing. Write \(U_r\) for the probability of hitting \(r\), including \(U_0=1\), and \(\mu=\sum j q_j\). The elementary generating function \(\sum_{r\ge0}U_r z^r=1/(1-Q(z))\) has \(Q(z)=(e^{\alpha z}-1)/(e^\alpha-1)\). Subtract \(1/(\mu(1-z))\) to remove its only pole in a disk strictly larger than the unit disk (the other roots of \(1-Q\) are \(1+2\pi i k/\alpha\), \(k\ne0\)). Thus \(U_r\to1/\mu\). If \(\pi_b(s)\) is the probability of overshoot \(s\ge0\) at the first jump crossing or hitting the integer \(b\ge1\), then
\[
 \pi_b(s)=\sum_{d=1}^b U_{b-d}q_{d+s}\ \longrightarrow\
             \frac1\mu\sum_{d\ge1}q_{d+s}.
\]
Indeed the last renewal before \(b\) is at \(b-d\); the summands are bounded by \(q_{d+s}\), since \(U_r\le1\). This same bound, and the factorial tail of \(q\), give
\(\sum_{s\ge0}q_1^{-s}|\pi_b(s)-\pi_{b+1}(s)|\to0\).

Fix \(t\) and take a cutoff \(-M<t\). Repeatedly apply (5), stopping when the backwards walk first hits or passes \(-M\). The number of steps is at most \(t+M\), and all terms are nonnegative and integrable by (5), so
\[
 w_t=\sum_{s\ge0}\pi_{t+M}(s) w_{-M-s}.
\]
The probability \(\pi_{t+M}(0)=U_{t+M}\to1/\mu>0\) gives \(w_{-M}\le 2\mu w_t\) for all large \(M\). Compare the formula for \(t+1\), bounding \(w_{-M-s}\le q_1^{-s}w_{-M}\), and let \(M\to\infty\). The weighted overshoot convergence proves \(w_{t+1}=w_t\). This holds for every \(t\).

Since \(w_0=1\) and all subsequential limits are constant, \(v_n/v_{n-1}\to1\), yielding the necessity in (1).

## 3. Converse, endpoint and sign restriction

If \(a_n/(n^2a_{n-1})\to\lambda>0\), then \(u_n/u_{n-1}\to\lambda\). For each fixed \(j\), \(u_{n-j}/u_n\to\lambda^{-j}\); the bound (4) follows directly from the ratio assumption. Equations (2)–(3) then give \(b_n/a_n\to e^{1/(2\lambda)}\). If \(u_n/u_{n-1}\to+\infty\), the same argument replaces \(\lambda^{-j}\) by zero for \(j\ge1\), giving \(b_n/a_n\to1\). Conversely if \(b_n/a_n\to1\), the eventual lower bound by the \(j=1\) term of (3) implies \(u_{n-1}/u_n\to0\). The grouping of exceptional initial terms in §1 applies unchanged.

Positivity cannot be removed from this conclusion. Set \(\alpha=2\pi/\sqrt3,\ c=e^\alpha,\ z=1/[2(\alpha+2\pi i)]\). For the complex sequence \(A_n=(n!)^2z^n\), (2) gives \((SA)_n/A_n\to\exp(1/(2z))=c\) directly by dominated convergence, where \(S\) denotes Stirling transformation. Its real part \(a_n=\Re A_n\) satisfies \(|a_n|\ge|A_n|/2\) because \(\arg z=-\pi/3\). Thus \(b_n/a_n\to c\) also for this real sign-changing sequence, while \(a_n/(n^2a_{n-1})=|z|\cos(n\pi/3)/\cos((n-1)\pi/3)\) does not converge.
