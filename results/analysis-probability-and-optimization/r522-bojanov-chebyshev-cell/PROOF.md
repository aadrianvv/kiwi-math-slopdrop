# The Chebyshev cell comparison fails for every power greater than two

> **Verification campaign (2026-12):** VERIFIED (internal review) — [report](../../../review/reports/r522.md). This is not peer review or formal verification.

Research draft, 14 December 2026. This is a proposed negative answer to Bojanov's question recorded by N. Naidenov in [Some Problems Posed by Borislav Bojanov, Problem 2, p. 408](https://www.math.bas.bg/mathmod/Proceedings_CTF/CTF-2010/files_CTF-2010/Open_problems.pdf#page=8). The question is about one interval between successive extremal points of $T_n(\cos\theta)=\cos(n\theta)$, not the integral on the whole interval $[-1,1]$.

**Theorem.** For each fixed real $p>2$ there is an open interval $J$ with closure in $(0,\pi/2)$ such that for all sufficiently large $n$ and every $j$ with $a=j\pi/n\in J$, one can find a real polynomial $P$ of degree at most $n$, $\|P\|_{\infty,[-1,1]}\le 1$, for which
$$
\int_{\cos(a+\pi/n)}^{\cos a} |P'(x)|^p\,dx
>
\int_{\cos(a+\pi/n)}^{\cos a} |T_n'(x)|^p\,dx .
$$
In particular the proposed comparison for every strictly increasing convex function fails with the fixed choice $\varphi(s)=s^p$. The polynomial may depend on the cell. We make no assertion here for $1\le p\le 2$ or about the higher-derivative whole-interval problem.

## 1. A polynomial with a prescribed phase

Fix $0<\delta<\pi/2$. For $0<a<\pi/2$ choose $0<r<1$ so that
$$
\frac{1+r}{1-r}\tan(a/2)=\cot(\delta/2).
$$
Use the real Blaschke factor
$$
B_r(z)=\frac{z-r}{1-rz}=-r+(1-r^2)\sum_{m\ge1} r^{m-1}z^m.
$$
On $0<\theta<\pi$ one has $B_r(e^{-i\theta})=e^{-i\alpha(\theta)}$, where
$$
\alpha(\theta)=2\arctan\left(\frac{1+r}{1-r}\tan(\theta/2)\right),\qquad
\alpha(a)=\pi-\delta,\qquad A:=\alpha'(a)=\frac{\sin\delta}{\sin a}.
$$
The comparison function
$$
q(\theta)=\operatorname{Re}(e^{in\theta} B_r(e^{-i\theta}))
          =\cos(n\theta-\alpha(\theta))
$$
has absolute value at most one. Keeping terms $m\le 2n$ gives cosines of frequencies $|n-m|\le n$, hence the real algebraic polynomial
$$
P(\cos\theta)=
\frac{-r\cos(n\theta)+(1-r^2)\sum_{m=1}^{2n}r^{m-1}\cos((n-m)\theta)}
     {1+(1+r)r^{2n}} .
$$
The discarded absolute coefficient sum is $(1+r)r^{2n}$, proving the required norm bound. On any fixed compact subinterval for $a$ in $(0,\pi/2)$, $r\le r_*<1$ uniformly. The discarded differentiated tail is $O(nr_*^{2n})$ by the geometric-series formula, so the same bound holds for the derivative in $\theta$ of $P(\cos\theta)-q(\theta)$, including the effect of the normalization.

## 2. The first-order gain

Set $f(u)=|\sin u|^p$, $B=\int_0^\pi f(u)\,du$ and $D=\int_0^\delta f(u)\,du$. For a polynomial $R$ denote the cell integral in the theorem by $I(R)$. Substitute $u=n(\theta-a)$. Since $na=j\pi$ and $dx=-\sin\theta\,d\theta$, we have
$$
\frac{I(P)}{n^{p-1}\sin^{1-p}a}=
\int_0^\pi
\left(\frac{\sin(a+u/n)}{\sin a}\right)^{1-p}
\left(1-\frac{\alpha'(a+u/n)}n\right)^p
 f(u-\alpha(a+u/n))\,du+O(r_*^{2n}).
$$
Here $n$ is large enough for the second parenthesis to be positive. For $T_n$ the same formula holds exactly with $\alpha=0$. All expansions below are uniform in $u$ and on fixed compact ranges of $a$ as above. The function $f$ is $C^2$ for $p>2$ and $\pi$-periodic. Thus the three factors in the integrand for $P$ are
$$
1-(p-1)u\cot(a)/n+O(n^{-2}),\qquad
1-p A/n+O(n^{-2}),\qquad
f(u+\delta)-\frac{Au}{n} f'(u+\delta)+O(n^{-2}).
$$
The leading integrals agree by periodicity. To evaluate the next term, use
$$
\int_0^\pi u(f(u+\delta)-f(u))\,du=\pi D-\delta B,\qquad
\int_0^\pi u f'(u+\delta)\,du=\pi\sin^p\delta-B.
$$
It follows that
$$
\frac{I(P)-I(T_n)}{n^{p-1}\sin^{1-p}a}
=
\frac{p-1}{n\sin a}
\left[B(\delta\cos a-\sin\delta)
-\pi D\cos a-\frac{\pi}{p-1}\sin^{p+1}\delta\right]+O(n^{-2}).
$$
At $a=0$ the continuous bracket is $B\delta^3/6+O(\delta^5+\delta^{p+1})$, positive for sufficiently small fixed $\delta>0$. Now choose a closed nondegenerate interval **strictly inside** $(0,\pi/2)$ on which the bracket has a positive minimum, and let $J$ be its interior. The uniform expansion on this interval proves the theorem. No estimate on a cell touching the endpoint is needed.

**Scope.** Bojanov's whole-interval first-derivative result is not contradicted. The trigonometric comparison problems in [V. Kofanov, Ukrainian Math. J. 75 (2023), §§5–7](https://umj.imath.kiev.ua/index.php/umj/article/download/7259/9363/18112#page=13) concern a different class and metric: the weight $\sin^{1-p}\theta$ from the change of variables is essential here. [G. Zavalani's quartic result](https://arxiv.org/abs/2606.23020) addresses Problem 1, on higher derivatives on the whole interval.
