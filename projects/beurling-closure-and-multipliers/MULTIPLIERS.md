# Proper converting multipliers on logarithmic subsequences

> **Verification campaign (2026-12):** VERIFIED (internal review) — [report](../../review/reports/r443.md). This is not peer review or formal verification.

Proposed proof, pending independent review. This uses the [separation example](CLOSURE.md) only in the final application.

## 1. A second question of Beurling

Use the notation of [Beurling, *A critical topology in harmonic analysis on semigroups* (1964), pp.220–221](https://archive.ymsc.tsinghua.edu.cn/pacm_download/117/5985-11511_2006_Article_BF02391771.pdf#page=6). Write $J(f)=f*A$ for the algebraic convolution ideal. A **proper converting multiplier** is a sequence $\rho\in A$ such that pointwise multiplication $D_\rho h=\rho\cdot h$ preserves $J(f)$ for every $f\in A$ with nowhere-zero transform on the character set. Write $M_0$ for this class. The class $M$ of converting multipliers uses the corresponding closed-ideal condition; in particular $M=A$ if the closure theorem holds. Beurling asks on p.221 whether $\overline{M_0}=M$ always.

**Theorem.** On $\mathbb Z_{\ge0}$ assume Beurling's (3), (4), i.e. $\omega>0$,
$$
 m\le2n\ \Longrightarrow\ \omega(m)\le2\omega(n),\qquad
 \sum_{n\ge0} e^{-\lambda_0\omega(n)}\le1
$$
for some $\lambda_0>0$. If $\omega(N)\le C\log N$ along an unbounded sequence of indices $N$, then
$$
 M_0=P_A=\{(P(n))_{n\ge0}:P\ \text{a polynomial}\}.
$$
Consequently the answer to the question is **no**: for the weight in the [main note](CLOSURE.md), $\overline{M_0}\ne M=A$.

Recall that $A$ consists of sequences of size $O(e^{\lambda\omega(n)})$ for some $\lambda>0$. Counting $m\le n$ gives $\log(n+1)\le 2\lambda_0\omega(n)$. For $m\ge n\ge1$, repeated doubling gives $\omega(m)\le 2(m/n)\omega(n)$. Taking $n=N$ on the given sequence gives $\omega(m)=o(m)$. Hence the transform is the power series on the open unit disk, whose points correspond exactly to the continuous characters. Convolution becomes multiplication of power series, and the algebra property follows from the two displayed weight conditions by bounding each of the $n+1$ summands. In particular every polynomial sequence belongs to $A$.

## 2. The polynomial inclusion

This part also follows by Beurling's logarithm and multiplier method (pp.222–225). For clarity let $R=\widehat f$ have no zeros. Choose any analytic logarithm $h$ of $R$. On $|z|=\exp(-C\omega(n)/n)$ for $n\ge1$ and $C$ sufficiently large depending on $f$, one has $\Re h(z)\le C'\omega(n)$. Indeed for $m\le n$ bound the first $n+1$ coefficients by $O(e^{2\lambda\omega(n)})$, and for $m>n$ use $\omega(m)\le2(m/n)\omega(n)$ and $C\ge 2(\lambda+\lambda_0)$ to bound the tail by a constant times $\sum e^{-\lambda_0\omega(m)}$. The nonnegative harmonic function $C'\omega(n)-\Re h$ on that disk bounds the $n$th coefficient of $h$ by $2(C'\omega(n)-\Re h(0))e^{C\omega(n)}$, by integrating on the circle. Thus $zh'$ has coefficients in $A$. Since
$$
 z(RG)'=R\big(zh'G+zG'\big),
$$
multiplication by $n$ preserves each $J(f)$ under consideration, and so do polynomials.

## 3. A right shift and a uniform polynomial bound

We use Laguerre functions
$$
 \ell_n(x)=e^{-x/2}L_n(x),\qquad
 L_n(x)=\sum_{j=0}^n(-1)^j\binom nj\frac{x^j}{j!},\qquad x\ge0.
$$
They form a real orthonormal basis of $L^2(0,\infty)$. Indeed their generating function is
$$
 \sum_{n\ge0}\ell_n(x)z^n=(1-z)^{-1}\exp\!\left(-x\,\frac{1+z}{2(1-z)}\right).
$$
Integrating the product at $z,w$ near zero gives $(1-zw)^{-1}$. Orthogonality to all these functions forces the Laplace transform of a vector to vanish near $1/2$, hence on the right half-plane and so the vector vanishes by Fourier uniqueness. In this basis the correspondence $u\mapsto\sum u_n z^n$ with $u_n=\int u(x)\ell_n(x)\,dx$ is unitary onto $H^2$. By the generating function, the right shift by $t>0$ with zero extension on $[0,t)$ corresponds to multiplication by
$$
 F_t(z)=\exp\!\left(-t\,\frac{1+z}{2(1-z)}\right).
$$
In particular this multiplication is isometric and its range is orthogonal to functions supported in $[0,t]$. Also $F_t$ is bounded and zero-free.

Fix $\rho\in M_0$ and $t>0$. For each $g\in H^2$, the formal quotient
$$
 K(g)=\frac{D_\rho(F_t g)}{F_t}
$$
has coefficients in $A$ by properness; here $D_\rho$ acts on Taylor coefficients. Each coefficient $K_n(g)$ is a continuous linear functional on $H^2$ because it uses finitely many coefficients and $F_t(0)\ne0$. Since $\omega(n)\le 2\omega(N)\le 2C\log N$ for $n\le N$ on the indicated subsequence (take $N\ge2$), there are constants $B,C_t$ such that
$$
 \max_{0\le n\le N}|K_n(g)|\le C_t N^B\|g\|_2
 \qquad\text{for every such }N\text{ and all }g\in H^2.             \tag{1}
$$
Indeed the closed sets imposing the bound $bN^b$ for every $N$ cover $H^2$ as the integer $b$ increases. Some one has interior by Baire; subtracting two vectors in a ball and scaling gives (1). The exponent is independent of the test polynomial degrees below.

## 4. Cutting polynomial test vectors

Write $P_t$ for projection onto $[0,t]$ in the real-variable model, $Q_t=I-P_t$. Choose an integer $r>B+1$ and any integer $k\ge 2r+1$. Take
$$
 q(x)=(x-t)^k P(x)e^{-x/2},\qquad
 v(x)=(x-t)^k V(x)e^{-x/2}
$$
with arbitrary real polynomials $P,V$. Each full vector has finite coefficient support. The cut vector $u=P_t q$ satisfies
$$
 \bigg(\sum_{n>N}|u_n|^2\bigg)^{1/2}=O_{q,t,r}(N^{-r}).
$$
To check this, the differential expression $\mathcal L a=-(xa')'+xa/4$ satisfies $\mathcal L\ell_n=(n+1/2)\ell_n$ by the displayed polynomial formula. Integrate by parts $r$ times with this operator on $[0,t]$: at each step the boundary terms vanish at zero by the factor $x$, and at $t$ by the order-$k$ zero, since derivatives of $q$ of order at most $2r-1$ enter. Thus $(n+1/2)^r u_n$ are coefficients of $1_{[0,t]}\mathcal L^r q$, an $L^2$ vector.

Now $Q_t v$ corresponds to $F_t g$ for some $g\in H^2$. Put $K_{\le N}(g)=\sum_{j\le N} K_j(g)z^j$. The first $N+1$ coefficients of $D_\rho(Q_t v)$ agree with those of $F_t K_{\le N}(g)$. Pair bilinearly, using that the test vectors are real. The full pairing of $P_t q$ with $F_t K_{\le N}(g)$ is zero by disjoint supports. Therefore
$$
 \left|\sum_{n=0}^N \rho_n(P_t q)_n(Q_t v)_n\right|
 \le O(N^{-r})\|F_t K_{\le N}(g)\|_2
 \ll_{q,v,t} N^{-r+B+1/2}=o(1)
$$
along the subsequence by (1). Subtract the same assertion with $q,v$ interchanged. The terms involving both $P_t q$ and $P_t v$ cancel identically, leaving two sums each with a full finite vector. Thus, exactly,
$$
 \int_0^t q(x)(D_\rho v)(x)\,dx
 =\int_0^t v(x)(D_\rho q)(x)\,dx.                                  \tag{2}
$$
There is no assumption that $D_\rho$ sends arbitrary cut vectors to $L^2$.

## 5. From the boundary to finite differences

For each $t\in[1,2]$ some integer $k$ makes (2) hold for all $P,V$. A single $k$ therefore works on an uncountable subset of that interval. With this fixed $k$ and each fixed pair of polynomials the two sides are real-analytic in $t$ (the full vectors in a fixed finite basis have polynomial coefficients in $t$). Hence (2) holds for every $t>0$.

Put $x=ty$ in (2), divide by $t^{k+1}$ and let $t\downarrow0$. Cancelling the nonzero common factor $\int_0^1(y-1)^k\,dy$ gives
$$
 P(0)\big(D_\rho[x^k V(x)e^{-x/2}]\big)(0)
 =
 V(0)\big(D_\rho[x^k P(x)e^{-x/2}]\big)(0).
$$
Set $P=1$ and $V(x)=x^{d-k}$ for any $d>k$. Binomial inversion gives
$x^d=d!\sum_{j=0}^d(-1)^j\binom dj L_j(x)$ and $L_j(0)=1$. Thus
$$
 \sum_{j=0}^d(-1)^j\binom dj \rho_j=0\qquad(d>k).
$$
A second binomial inversion expresses $\rho_n$ as a polynomial in $n$ of degree at most $k$. This proves the theorem. Finally the subsequence $m_j$ of the [main note](CLOSURE.md) satisfies its hypothesis, whereas $e\notin\overline{P_A}$ and $M=A$ there. Thus the same example separates the two multiplier classes after closure.
