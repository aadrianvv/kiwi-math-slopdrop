# Explicit two-sided analytic brackets for the online-MST limit

For the Poisson online minimum spanning tree model of [Aldous–Angel–Berestycki (2008), Theorem 3 and §2.2](https://www.stat.berkeley.edu/~aldous/Research/OP/Beres2008.pdf#page=4), let \(C_n\) be the optimal expected cost from \(n\) singleton blocks on a unit time horizon. The companion limit and model-equivalence theorems make its limit \(C_*\) also the optimal once-per-edge model's limit.

**Proposition.** For \(n\ge16\),
\[
 \frac{16}{9}(1-n^{-2})\le C_n\le
 16\,\operatorname{arsinh}^{\,2}\sqrt{\frac{1+(8n-9)/n^2}{8}}.
\]
Consequently \(16/9\le C_*\le 4(\log 2)^2\), i.e. \(1.7777\ldots\le C_*\le1.9218\ldots\). The original draft proves the wider \(1.368\ldots\) and \(4\) bounds. The inequalities here do not evaluate the exact constant.

## 1. Bellman verification

For a state with component sizes \(x_1,\ldots,x_q\), write \(\Pi_{ij}\) for merger of blocks \(i,j\). Let a nonnegative potential \(F\), zero at one block, strictly decrease upon any merge, and put
\[
 \mathcal A(F;\Pi)=\frac12\sum_{i<j}x_i x_j\,[F(\Pi)-F(\Pi_{ij})]^2 .
\]
If \(F\le\mathcal A(F)\) at every state, then \(F\) upper-bounds the value. In fact, at remaining time \(r=1-t\) use the weight threshold \((F(\Pi)-F(\Pi_{ij}))/r\) for type \(i,j\). The drift of accumulated cost plus \(F(\Pi_t)/r\) is exactly \([F-\mathcal A(F)]/r^2\le0\). The policy finishes almost surely: at any nonterminal state the total next-merger hazard is a strictly positive state constant divided by \(r\), so it cannot hold to the deadline. There are at most \(n-1\) merges. Apply the drift bound up to \(t<1\) and let \(t\uparrow1\), using nonnegativity of the potential and monotone convergence of accumulated cost.

If \(F\ge\mathcal A(F)\) at every state, it lower-bounds the value. Under any online policy the contribution from contacts between a pair of blocks to the drift of cost plus \(F(\Pi_t)/r\) is bounded below by the threshold's contribution, as acceptance of a mark \(w\) contributes \(w-(F(\Pi)-F(\Pi_{ij}))/r\) and the threshold takes exactly the negative terms. Thus the potential plus cost is a submartingale on every interval \(t<1\). Its boundary potential tends to zero in expectation for any completing finite-mean policy. Indeed, conditional on being incomplete at time \(t\), at least one more offer must be purchased, and its price is no smaller than the minimum weight among *all* future offers. That minimum has mean \(1/[\binom n2 r]\) independently of the past. Hence \(\mathbb EF(\Pi_t)/r\) is at most \(\max_\Pi F(\Pi)\binom n2\) times the expected remaining paid cost, which tends to zero. Taking \(t\uparrow1\) proves the lower verification without assuming uniqueness of the Bellman recursion.

## 2. The two potentials

Let \(S=\sum_i 1/x_i\), \(s=S/n\), and
\[
 D_{ij}=\frac1{x_i}+\frac1{x_j}-\frac1{x_i+x_j},\qquad
 T_2=\sum_{i<j}\frac{x_i x_j}{(x_i+x_j)^2}.
\]
Direct expansion and \(\sum_i x_i=n\) give
\[
 \begin{aligned}
 \sum_{i<j}x_i x_j D_{ij}^2&=nS-q+T_2,\\
 \sum_{i<j}x_i x_j D_{ij}
 &=n(q-1)-\sum_{i<j}x_i x_j/(x_i+x_j)\ge \tfrac34 n(q-1).
 \end{aligned}
\]
For the latter inequality \(xy/(x+y)\le(x+y)/4\). Also
\[
 \frac{S^2-\sum_i x_i^{-2}}{8}\le T_2\le\frac{q(q-1)}8\le\frac{n S}{8}.
\]
The first bound uses \(xy/(x+y)^2\ge1/(4xy)\) for positive integers \(x,y\), and the last uses \(q^2\le nS\) by Cauchy–Schwarz.

For the lower bound take \(U_-=(S-1/n)/n\). Its merge decrement is \(D_{ij}/n\), and therefore \(\sum_{i<j}x_i x_j(\Delta U_-)^2\le(9/8)s-q/n^2\le(9/8)U_-\) at \(q\ge2\). The subsolution is \(F=(16/9)U_-\); the one-block state is zero.

For the upper bound take \(U_+=s+[8(q-1)-1]/n^2\), zero at \(q=1\), with decrement \((D_{ij}+8/n)/n\). With \(q\ge2\), the preceding bounds give
\[
 \sum_{i<j}x_i x_j(\Delta U_+)^2
 \ge U_+ + s^2/8 + [3(q-1)-q/8]/n^2.
\]
Since \(s\le1\), \(U_+\le1+8/n\), and \(0\le U_+-s\le 8(q-1)/n^2\), we have \((U_+^2-s^2)/8\le(2+8/n)(q-1)/n^2\). For \(n\ge16\) and \(q\ge2\) this is at most the remaining slack. Thus the last displayed left-hand side is at least \(U_+ +U_+^2/8\).

Now \(f(u)=16\,\operatorname{arsinh}^2\sqrt{u/8}\) is increasing and concave, with \(f(0)=0\) and \(f(u)=\tfrac12 f'(u)^2(u+u^2/8)\). Indeed, writing \(u=8\sinh^2 a\) gives \(f'(u)=4a/\sinh(2a)\), decreasing for \(a>0\). Concavity implies \(f(U_+)-f(U_+-d)\ge f'(U_+)d\) for each merge decrement \(d\). The supersolution \(F=f(U_+)\) follows by the last energy bound. At the singleton state \(S=q=n\), the two potentials give the claimed finite bounds. Finally \(f(1)=4(\log2)^2\) since \(\sinh((\log2)/2)=1/\sqrt8\).
