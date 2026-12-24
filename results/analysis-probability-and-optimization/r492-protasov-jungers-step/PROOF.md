# The Protasov–Jungers Euler step without a real-spectrum restriction

> **Verification campaign (2026-12):** VERIFIED (internal review) — [report](../../../review/reports/r492.md). This is not peer review or formal verification.

The key bound is on a **combination** of the second and first derivatives, not on the second derivative alone. A Hankel operator controls its representing kernel, and a rank-one decomposition gives the required dimension constant.

## 1. Statement

Let $\mathcal A$ be a nonempty compact family of real $d\times d$ matrices, and suppose every $A\in\mathcal A$ has spectral radius at most $r>0$. Write $\sigma(\mathcal A)$ for the maximal Lyapunov exponent of the continuous switching system $\dot x=A(t)x$, and $\rho_{\rm joint}$ for the joint spectral radius. For every $\varepsilon>0$,
$$
 \boxed{\displaystyle
 0<\tau\le\frac{6\varepsilon}{(16d^2-24d+11)r^2},\qquad
 \rho_{\rm joint}(\{I+\tau A:A\in\mathcal A\})\ge1
 \quad\Longrightarrow\quad
 \sigma(\mathcal A)\ge-\varepsilon .}
 \tag{1}
$$

This is [Protasov–Jungers, *Stability of linear switching systems and Markov-Bernstein inequalities for exponents*, Conjecture 1](https://arxiv.org/pdf/1407.3927#page=10): their Theorem 4 and Corollary 2, with no assumption of real spectra. In particular their Definition 3 parameter $K(r,\varepsilon)$ has the claimed lower bound. No optimality of this step is asserted. [Protasov's later Conjecture 1](https://arxiv.org/pdf/2209.12250#page=5), equality of two sharp constants for derivatives of all orders, is a different statement and is not used. His Theorem 5 already gives the general-spectrum step in terms of the unknown complex second-derivative constant $M_{2,d}$; the new statement here gives the explicit coefficient prescribed in 2014, without needing that sharp derivative constant.

By dividing matrices and $\varepsilon$ by $r$ and multiplying the step by $r$, we take $r=1$. Set
$$
 C_d=\frac{16d^2-24d+11}{3}.
$$
Assume $\sigma(\mathcal A)<-\varepsilon$. In particular every individual eigenvalue $\lambda$ satisfies $\operatorname{Re}\lambda<-\varepsilon$, by constant switching, so $0<\varepsilon<1$. For $d=1$, $\lambda\in[-1,-\varepsilon)$ and $\tau\le 2\varepsilon<2$ imply $\sup |1+\tau\lambda|<1$. We take $d\ge2$ henceforth.

## 2. A scalar differential bound

For one $A\in\mathcal A$, let $-h_j$ be the eigenvalues of $A+\varepsilon I$ with algebraic multiplicities. Then
$$
 a_j:=\operatorname{Re}h_j>0,\qquad |h_j|\le1,\qquad
 S:=\sum_{j=1}^d a_j\le d(1-\varepsilon).
 \tag{2}
$$
Indeed $|h_j+\varepsilon|\le1$. The multiset is closed under conjugation.

Let $V$ be the complex span of $t^k e^{-h t}$ on the positive half-line, one block $0\le k<$ multiplicity for each distinct $h$. For every real-valued $p\in V$ bounded by one in absolute value there, we claim that there are $\gamma,C\ge0$, depending only on the multiset, such that
$$
 p''+\gamma p'\ge -C,\qquad
 C+2\varepsilon(\gamma+\varepsilon)<C_d .
 \tag{3}
$$
Sections 3 and 4 prove this claim. Here is its use.

There is a norm $\|\cdot\|_*$ in which all $e^{(A+\varepsilon I)t}$, $t\ge0$, are contractions in the non-strict sense. Indeed take the supremum of $e^{\varepsilon t}|\Phi(t)x|$ over times and switching propagators $\Phi(t)$, including $t=0$, using any fixed starting norm. This is finite by the strict Lyapunov exponent assumption (equivalently use any uniform exponential bound with rate strictly below $-\varepsilon$) and gives the claim by concatenation.

For $\|x\|_*\le1$ and a real dual functional $l$ of norm at most one, apply (3) to $p(t)=l(e^{(A+\varepsilon I)t}x)$, in $V$ by Jordan form. Put $\alpha(t)=(1-e^{-\gamma t})/\gamma$ for $\gamma>0$, and $\alpha(t)=t$ if $\gamma=0$. Integration of the differential inequality gives
$$
 p(t)\ge p(0)+\alpha(t)p'(0)-C\int_0^t\alpha(s)\,ds .
$$
For $0<\tau\le2\varepsilon/C_d$, (3) ensures $(\gamma+\varepsilon)\tau<1$. Take $t$ with $\alpha(t)=u:=\tau/(1-\varepsilon\tau)$. Then
$$
 \int_0^t\alpha(s)\,ds=\int_0^u\frac{v\,dv}{1-\gamma v}
 \le\frac{u^2}{2(1-\gamma u)} .
$$
Since $p(t)\le1$,
$$
 \begin{aligned}
 l((I+\tau A)x)
 &=(1-\varepsilon\tau)\big(p(0)+u p'(0)\big)\\
 &\le 1-\varepsilon\tau+
 \frac{C\tau^2}{2(1-(\gamma+\varepsilon)\tau)}<1,
 \end{aligned}
$$
where the last inequality follows from (3). Thus $\|I+\tau A\|_*<1$ for each matrix, and uniformly by compactness. Products contract geometrically, proving (1).

## 3. The Hankel kernel

Use the complex $L^2(0,\infty)$ norm on $V$, and write $D$ for differentiation restricted to $V$. Define
$$
 B(s)=\prod_{j=1}^d\frac{s-\bar h_j}{s+h_j}
     =1+\int_0^\infty b(t)e^{-st}\,dt,\qquad b\in V .
$$
This representation follows by partial fractions, and $b$ is real by conjugation symmetry. Expansion at infinity gives
$$
 B(s)=1-\frac{2S}{s}+\frac{2S^2}{s^2}+O(s^{-3}),
 \qquad b(0)=-2S,\quad b'(0)=2S^2 .
$$
The quadratic term in the expansion of $\log B$ vanishes because $\sum(h_j^2-\bar h_j^2)=0$.

For a real constant $c$ the following identity holds:
$$
 p''(t)+(2S-c)p'(t)+(2S^2-2Sc)p(t)
 =-\int_0^\infty (b''+c b')(v)\,p(t+v)\,dv .
 \tag{4}
$$
Indeed, the Laplace transform of $b''+c b'$ is
$$
 (s^2+cs)(B(s)-1)+2S(s+c)-2S^2.
$$
At each $h_j$, this agrees with $-s^2+(2S-c)s-(2S^2-2Sc)$ through all orders strictly below its multiplicity, since conjugation symmetry makes these precisely the zeros of $B$. Testing on exponentials and differentiating in the parameter proves (4), including all confluent cases.

The operator $\mathcal H_b f(t)=\int_0^\infty b(t+v) f(v)\,dv$ has range in $V$ and norm at most one. To see the bound, extend $b$ by zero to negative times and reflect $f$ onto the negative half-line. Convolution thereon, viewed on the full line, by $\delta_0+b$ has Fourier multiplier $B(i\xi)$ of modulus one. Restricting the output to positive times gives precisely $\mathcal H_b f$.

With $\|\cdot\|_1$ on matrices denoting the sum of singular values,
$$
 \int_0^\infty |b''+c b'|\le 2\|D^2+cD\|_1.
 \tag{5}
$$
Indeed $\mathcal H_{b''+c b'}=(D^2+cD)\mathcal H_b$ has trace norm at most $\|D^2+cD\|_1$. The integral of the absolute value of its diagonal kernel is bounded by the trace norm, by the singular value decomposition and Cauchy–Schwarz on each rank-one term. Here the kernel and all singular functions for nonzero singular values are continuous exponential polynomials, so equality of kernels a.e. extends to the diagonal. Change variables from $2t$ to $t$ to get (5).

For any ordering of the parameters, the matrix of $D$ in a suitable orthonormal basis is upper triangular:
$$
 D_{jj}=-h_j,\qquad D_{ij}=-2\sqrt{a_i a_j}\quad(i<j).
 \tag{6}
$$
For completeness use the functions with Laplace transforms
$$
 F_j(s)=\frac{\sqrt{2a_j}}{s+h_j}
       \prod_{k<j}\frac{s-\bar h_k}{s+h_k}.
$$
Their norms are one by Plancherel. For $i<j$, in $F_j(s)\overline{F_i(s)}$ on the imaginary axis the earlier factors cancel and the factor $s-\bar h_i$ removes the remaining possible right-half-plane pole. The resulting rational function is $O(|s|^{-2})$, so its integral is zero by closing to the right. These functions form an orthonormal basis adapted to the nested spaces of successive parameter lists. Each such space is differentiation-invariant, with the new diagonal value $-h_j$ by the elementary exponential basis. The time-zero values of the basis functions are $\lim_{s\to+\infty}sF_j(s)=\sqrt{2a_j}$, so integration by parts gives the off-diagonal entries in (6).

## 4. The constants in (3)

**Dimension two.** Here $p''+S p'+h_1h_2 p=0$ and $|h_1h_2|\le1$. Take $\gamma=S$, $C=1$; then $C+2\varepsilon(\gamma+\varepsilon)\le 1+2\varepsilon(2-\varepsilon)\le3<9=C_2$.

**Dimensions $d\ge3$, $S<2$.** Use (4)–(5) with $c=0$. The Hilbert–Schmidt norm in (6) satisfies
$$
 \|D^2\|_1\le\|D\|_{\rm HS}^2
 =\sum |h_j|^2+2S^2-2\sum a_j^2
 \le d+(2-2/d)S^2 .
$$
Thus we can take $\gamma=2S$, $C=2d+(6-4/d)S^2$. For $d\ge4$, $C+2\varepsilon(\gamma+\varepsilon)\le 2d+34<C_d$. For $d=3$ use $\varepsilon\le1-S/3$ to obtain
$$
 C+2\varepsilon(\gamma+\varepsilon)
 \le 6+\tfrac{14}{3}S^2+2(1-S/3)(1+5S/3)
 \le 248/9<249/9=C_3,
$$
by monotonicity in $0\le S\le2$.

**Dimensions $d\ge3$, $S\ge2$.** Take $c=2$, so (4)–(5) give (3)'s differential inequality with
$$
 \gamma=2S-2,\qquad C=2S^2-4S+2\|D^2+2D\|_1 .
$$
Place the two largest $a_j$ at the first and last indices in (6). Write $E=D+I$ and $\delta=d-S$. By decomposing $E^2$ as a sum of column-times-row products,
$$
 \|D^2+2D\|_1\le d+\sum_{j=1}^d \|\mathrm{col}_j(E)\|_2\|\mathrm{row}_j(E)\|_2 .
$$
Put $v_j=|1-h_j|^2\le2(1-a_j)$. For $j>1$ the column norm squared is at most $4a_j(j-1)+v_j\le4(j-1)$, and for $j<d$ the row norm squared is at most $4(d-j)$. At the two endpoints the remaining norms squared are $v_1,v_d$. Since $(1-a_1)+(1-a_d)\le2\delta/d$, Cauchy–Schwarz yields
$$
 C\le 2S^2-4S+2d+8\sum_{k=1}^{d-2}\sqrt{k(d-1-k)}
             +8\sqrt{2(d-1)\delta/d}.
$$
Using $\varepsilon\le\delta/d$ and $S\ge2$ gives
$$
 2S^2-4S+2\varepsilon(2S-2+\varepsilon)
 \le 2d^2-4d-2(d-3/d)\delta ,
$$
because $d+S-2-(2S-2+\varepsilon)/d\ge d-3/d$. Maximizing the remaining square-root term minus this linear loss over $\delta\ge0$ gives
$$
 C+2\varepsilon(\gamma+\varepsilon)\le
 2d^2-2d+8\sum_{k=1}^{d-2}\sqrt{k(d-1-k)}
 +\frac{16(d-1)}{d^2-3}.
 \tag{7}
$$
For $d=3$ the right side is $20+16/3<83/3$. For $d\ge4$, concavity bounds the sum by the integral $\pi(d-1)^2/8$ using the trapezoidal rule. Finally
$$
 C_d-2d^2+2d-\pi(d-1)^2
 =(10/3-\pi)(d-1)^2+\tfrac23(d-1)+1
 > \frac{16(d-1)}{d^2-3}.
$$
The last comparison holds at $4$ even with $\pi$ replaced by $22/7$, and the left side increases while the right side decreases. This proves (3) in every case and completes the theorem.
