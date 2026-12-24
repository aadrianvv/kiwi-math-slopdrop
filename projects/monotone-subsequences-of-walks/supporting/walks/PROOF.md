# A polylogarithmic bound for increasing subsequences of centered random walks

**Proposed answer to Angel–Balka–Peres, [Question 5.1](https://arxiv.org/pdf/1407.2860), p. 17.** Let $S_0=0$ and $S_t=X_1+\dots+X_t$, where the increments are independent and identically distributed real random variables of mean zero and finite positive variance. Let $L_n$ be the length of the longest weakly increasing subsequence of $S_0,\ldots,S_{n-1}$. Then
$$
 \mathbb E L_n = O_X(\sqrt n\,\log^3 n).
$$
In particular $L_n\le\sqrt n\,\log^a n$ with probability tending to one for any fixed $a>3$. This includes the simple random walk and does not settle the gap to its known $\Omega(\sqrt n\log n)$ expectation lower bound.

The [refinement](extra.md) reduces the exponent of the logarithm to two. See the [source notes](PRIOR.md) for the historical questions and literature search.

The idea is to move a monotone sequence of target levels up a dyadic tree. We compare occupations in the two halves of each block by a martingale inequality. The variance cost summed at one scale is controlled by the original optimization, because a common shift of all targets preserves monotonicity and span. This lets us absorb the cost across all scales.

## 1. Comparing two smoothed occupation counts

Let $P$ be the transition operator $Pg(x)=\mathbb E g(x+X_1)$. Choose a nonnegative function $K$ with $K\ge1$ on $[0,1]$, $K(x)\le C/(1+x^2)$ and bounded Fourier transform supported in $[-b,b]$. A sufficiently large constant times $(\sin(bx/2)/(bx/2))^2$ works for small $b>0$. We use angular Fourier frequencies and write $\phi(\xi)=\mathbb E e^{i\xi X_1}$. By the variance assumption and centering, choose $0<b<1$ so that
$$
 c\xi^2\le 1-\mathrm{Re}\,\phi(\xi)\le C\xi^2 \qquad(|\xi|\le b).
$$
Constants below may depend on the increment law. For $n$ sufficiently large and $h\ge1$, define a real function $g_h$ by
$$
 \widehat g_h(\xi)=\mathbf1_{n^{-2}\le|\xi|\le b}
 \frac{\widehat K(\xi)(1-e^{-ih\xi})}{1-\phi(\xi)} .
$$
This bounded compactly supported transform is conjugate symmetric. Inverting, with $f_h=K-K(\cdot-h)$,
$$
 \|g_h\|_\infty\le Ch\log n,\qquad
 \|f_h-(I-P)g_h\|_\infty\le Ch n^{-4}.                            \tag{1}
$$
Indeed, the first integral is bounded by a constant times $\int_{n^{-2}}^b h\,d\xi/\xi$, and the second by the integral of $Ch|\xi|$ on the omitted interval.

Write $V_h(x)=\operatorname{Var}(g_h(x+X_1))$. The essential spatial bound is
$$
 \sum_{z\in\mathbb Z} v_{h,z}\le Ch,\qquad v_{h,z}=\sup_{z\le x\le z+1}V_h(x).       \tag{2}
$$
To prove it set $D(x)=g_h(x+X_1)-g_h(x)$. By Plancherel,
$$
 \mathbb E\int_{\mathbb R}(|D|^2+|D'|^2)\,dx
 =\frac1{2\pi}\int (1+\xi^2)|\widehat g_h(\xi)|^2\,2(1-\mathrm{Re}\,\phi(\xi))\,d\xi
 \le C\int_0^b\frac{\min(1,h^2\xi^2)}{\xi^2}\,d\xi\le Ch .
$$
On each unit interval the squared supremum of $D$ is at most twice the integral there of $|D|^2+|D'|^2$, by the fundamental theorem of calculus and Cauchy–Schwarz. Now $V_h(x)\le\mathbb E |D(x)|^2$, proving (2).

Fix a sufficiently small constant $\gamma>0$ and set $\lambda_h=\gamma/(h\log n)$. With probability $1-O(n^{-6})$, for every dyadic integer $1\le h\le n^2$, integer $|a|\le 2n^2$ and interval $I$ of consecutive integers in $[0,n)$, we have
$$
 \left|\sum_{t\in I}f_h(S_t-a)\right|
 \le C_\gamma h\log^2 n +\lambda_h\sum_{t\in I}V_h(S_t-a).             \tag{3}
$$
Indeed, the differences
$$
 Z_{t+1}=g_h(S_{t+1}-a)-Pg_h(S_t-a)
$$
are martingale differences with conditional variances $V_h(S_t-a)$, and $|\lambda_h Z_{t+1}|\le1$ by (1). From $e^x\le1+x+x^2$ on $[-1,1]$, conditional expectation and iteration give
$$
 \mathbb E\exp\left(\pm\lambda_h\sum_{t\in I}Z_{t+1}
       -\lambda_h^2\sum_{t\in I}V_h(S_t-a)\right)\le1.
$$
Apply Markov's inequality at $n^{12}$ and take a union bound over the $O(n^4\log n)$ choices and both signs. The passage from $Z$ to $f_h$ costs two endpoint values of $g_h$ and $O(hn^{-3})$ by (1).

## 2. A monotone target absorbs the variance

Let $D_n=\max_{0\le t\le n}|S_t|$. Work on the event in (3) and $D_n\le n^2/100$. Let $H$ be the least power of two at least $2D_n+\sqrt n+2$, so $H\le n^2/4$ for large $n$. Define
$$
 F_H=\sup_{k_0\le\cdots\le k_{n-1},\ k_{n-1}-k_0<H}
                \sum_{t=0}^{n-1} K(S_t-k_t),
$$
where targets are arbitrary integers. Taking the floors of selected values and extending them monotonically to the skipped times shows $L_n\le F_H$. Any targets including a value outside $[-n^2,n^2]$ have score $O(n^{-3})$ by the span condition and decay of $K$. Thus we can maximize over targets within these bounds, since $F_H\ge1$.

Fix a maximizer. Place its targets in the block $[k_0,k_0+H)$, repeatedly divided into equal half-open children down to singletons. Let $A_h$ be the score with each $K(S_t-k_t)$ replaced by the average of $K(S_t-a)$ over integer $a$ in the size-$h$ block containing $k_t$. In particular $A_1=F_H$ and $A_H\le Cn/H$ by summability of the kernel on translates of the integers.

At each scale $h<H$, for each child block $B$ of size $h$ let $I_B$ be the times whose target belongs to $B$, an interval by monotonicity. Write $a_B$ for the left endpoint of its **parent**. The contribution from these times to $A_h-A_{2h}$ is
$$
 \pm\frac1{2h}\sum_{r=0}^{h-1}\sum_{t\in I_B}f_h(S_t-a_B-r)
$$
with sign according to the child. Applying (3) and summing over the $H/h$ children gives a deterministic cost at most $C_\gamma H\log^2 n$. For the variance terms fix $r$. Write $a(t)=a_B$ for $t\in I_B$. Since $a(t)$ is nondecreasing and has span less than $H$, so does $a(t)+r+z$ for **every** integer $z$. Consequently
$$
 \begin{aligned}
 \sum_t V_h(S_t-a(t)-r)
 &\le \sum_z v_{h,z}\sum_t K(S_t-a(t)-r-z)\\
 &\le Ch F_H
 \end{aligned}
$$
by $K\ge1$ on $[0,1]$ and (2). Here we use the unrestricted spatial location in the definition of $F_H$. Inserting $\lambda_h$ gives
$$
 A_h-A_{2h}\le C_\gamma H\log^2 n+ C\gamma F_H/\log n .
$$
There are at most $2\log_2 n$ scales. Choosing $\gamma$ small enough independently of $n$ and summing yields
$$
 F_H\le Cn/H+C_\gamma H\log^3 n+F_H/2 .
$$
This proves $L_n\le C(\sqrt n+D_n)\log^3 n$ on the stated event. Doob's maximal inequality gives $\mathbb E D_n^2\le 4n\mathbb E X_1^2$, so the excluded event has probability $O(n^{-3})$. Using $L_n\le n$ there proves the assertion.
