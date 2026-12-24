# Equal Fourier moduli and opposite degrees by translated waves

> **Verification campaign (2026-12):** VERIFIED (internal review) — [report](../../../review/reports/r464.md). This is not peer review or formal verification.

Write $\mathbb T=\mathbb R/(2\pi\mathbb Z)$ and $\widehat f(n)=\int_{\mathbb T}f(t)e^{-int}\,dt/(2\pi)$.

**Theorem.** For $\alpha_*=3-2\sqrt2$ there exists $f\in C^{0,\alpha_*}(\mathbb T;S^1)$ with winding number one and
$$
 |\widehat f(n)|=|\widehat f(-n)|\qquad(n\in\mathbb Z).
$$
Thus $f,\overline f$ have identical Fourier moduli and winding numbers $1,-1$. Both belong to $W^{1/p,p}$ for every $p>3+2\sqrt2$, including $p=6$, by integrability of $|x-y|^{p\alpha_*-2}$ near the diagonal.

[Bourgain and Kozma (2007)](https://ems.press/content/serial-article-files/31604#page=3) proved non-determination of winding for continuous circle maps. Like them we correct the modulus of polynomials by high frequencies while preserving a spectral constraint. Here the essential device is to make the instantaneous frequency encode the angle of the old polynomial. A small translation of a conjugate wave then implements the required angular factor without *any* error in the Fourier moduli. This gives negative answers to the same-regularity part of [Brezis, Open Problem 5.5](https://ems.press/content/serial-article-files/40170#page=17) for $0<\alpha\le\alpha_*$ and $p>3+2\sqrt2$. It does not cover the whole open range, the mixed-regularity question or the coefficientwise sign question of Bourgain–Kozma. [Cieszyński](https://arxiv.org/abs/2607.23598) and [Frank–Ivanisvili](https://arxiv.org/pdf/2607.25862#page=3) treat the distinct universal summation question, No. 5.6.

## 1. Setup

Call a trigonometric polynomial **balanced** if its coefficients at opposite frequencies have equal modulus. All frequency bounds refer to bandwidth, not winding number. Set
$$
 a=1+1/\sqrt2,\qquad a^2-a=a-\tfrac12,\qquad \alpha_*=\frac1{2a^2}.
$$
Suppose $0<\delta\ll1$ and a balanced polynomial $F$ satisfies
$$
 \deg F\le M=\delta^{-a},\qquad
 \delta\le1-|F|^2\le4\delta .
 \tag{1}
$$
For a frequency scale $L\ge M$ we will find a balanced polynomial $P$ of bandwidth $\le C_0 L$ such that
$$
 \|P-F\|_\infty\le C\sqrt\delta+E,\qquad
 \big\|\,|P|-1\,\big\|_\infty\le E,\qquad
 E=C\left(\delta^2+\sqrt\delta\,M/L+\sqrt\delta\,L(M/L)^6\right).
 \tag{2}
$$
All constants here are absolute.

Put $Z=F/|F|$ and $s=-\log |F|$, so $s\asymp\delta$. By Bernstein's inequality applied to $F$ and to the bandwidth-$2M$ polynomial $1-|F|^2$, differentiation gives, for each fixed $j\ge0$,
$$
 \|Z^{(j)}\|_\infty\le C_j M^j,\qquad
 \|s^{(j)}\|_\infty\le C_j\delta M^j .
$$
Choose three open arcs $I_i$ of angular radius $2\pi/5$ with center angles $0,2\pi/3,4\pi/3$, respectively, covering $S^1$. Fix smooth real functions $\chi_i$ supported compactly inside them with $\sum_i\chi_i^2=1$, and smooth real functions $\lambda_i$ on $S^1$ agreeing with the local argument on $\operatorname{supp}\chi_i$. The arguments are taken on the lifts centered at $2\pi i/3$. Each nonempty intersection of these arcs is connected, so on a simultaneous support the lifts differ by fixed multiples of $2\pi$.

Use the real Fourier coefficients
$$
 e^{\mathrm i b\sin u}=\sum_{m\in\mathbb Z}J_m(b)e^{\mathrm i m u}
$$
for real $b$. The exponential series gives $J_{-m}=(-1)^m J_m$, $J_m(b)=O(b^{|m|})$ at zero and $J_0(b)=1-b^2/4+O(b^4)$. Inverting the odd analytic square root of $-\log J_0(b)$ with derivative $1/2$ at zero gives an odd real analytic $B$ near zero such that $-\log J_0(B(v))=v^2$. Set
$$
 b_i=B(\chi_i(Z)\sqrt s).
$$
Then $\prod_i J_0(b_i)=|F|$ and $\|b_i^{(j)}\|_\infty\le C_j\sqrt\delta\,M^j$.

For real phases $\Phi_i$ periodic modulo $2\pi$ to be chosen below, consider the unimodular function
$$
 V=Z\exp\left(\mathrm i\sum_i b_i\sin\Phi_i\right)
   = F+\sum_{0<|k|_1\le3}A_k e^{\mathrm i\Psi_k}+O(\delta^2),
 \quad A_k=Z\prod_i J_{k_i}(b_i),\quad \Psi_k=\sum_i k_i\Phi_i .
 \tag{3}
$$
Here $k\in\mathbb Z^3$. The error is uniform since Fourier indices with $|k|_1\ge4$ need total Taylor order at least four, and the order-$r$ terms have total absolute Fourier mass in the three phase variables at most $(\sum |b_i|)^r/r!$. Also $\|V-F\|_\infty\le C\sqrt\delta$. For every nonzero index in (3),
$$
 A_{-k}=(-1)^{\sum_i k_i}A_k,\qquad
 A_k=Z^2\overline{A_k},\qquad
 \|A_k^{(j)}\|_\infty\le C_j\sqrt\delta\, M^j .
 \tag{4}
$$
Indeed the multiplier of $Z$ is real and has at least one factor $J_m(b_i)$ with $m\ne0$, vanishing at $b_i=0$.

## 2. Encoding the angle

Take $a_i=10^i$ for $i=0,1,2$. The integers $\gamma_k=\sum_i k_i a_i$ for $|k|_1\le3$ are all distinct by reduction of differences successively modulo 10. Choose the derivative of the phase by
$$
 \Phi_i'(t)=q_i+L a_i \lambda_i(Z(t)),
$$
where $q_i$ is a real constant within $1/2$ of $LH a_i$, chosen so that the mean of $\Phi_i'$ is integral. This gives the required periodicity modulo $2\pi$. Here $H$ is a sufficiently large absolute constant. There is an absolute $D\ge1$ independent of $H$ such that
$$
 |\Psi_k'-LH\gamma_k|\le D L,\qquad
 \|\Psi_k^{(j+1)}\|_\infty\le C_j L M^j\quad (j\ge1).
 \tag{5}
$$
Choose $H>4D+4$. The bands
$$
 I_k^*=[LH\gamma_k-2DL,LH\gamma_k+2DL],\qquad 0<|k|_1\le3,
$$
are disjoint, miss $[-M,M]$ and are in $[-C_0L,C_0L]$ for an absolute $C_0$.

For each $k$ with $\gamma_k>0$ let $P_k$ be the Fourier projection of $A_k e^{\mathrm i\Psi_k}$ to $I_k^*$. Then
$$
 \|P_k-A_k e^{\mathrm i\Psi_k}\|_\infty\le C\sqrt\delta\, L(M/L)^6 .
 \tag{6}
$$
Indeed for an integer $n$ outside the band, $|\Psi_k'-n|\ge cR$, $R=L+|n-LH\gamma_k|$. By (5) the $j$th derivative of $1/(\Psi_k'-n)$ is bounded by $C_j M^j/R$. Six integrations by parts, with no boundary terms by periodicity, bound that coefficient by $C\sqrt\delta(M/R)^6$. Summation proves (6).

For any nonvanishing term on this positive side, on $\{A_k\ne0\}$ all the $\lambda_i$ with $k_i\ne0$ are local lifts of $\arg Z$ differing by fixed multiples of $2\pi$. Thus there is a real constant $d_k$ such that there
$$
 \Psi_k'(t)=d_k+L\gamma_k\,\theta(t),
 \qquad e^{\mathrm i\theta(t)}=Z(t),
$$
by taking one of those lifts for $\theta$. The constant is independent of $t$, including across separate visits to the arcs. Put $h_k=2/(L\gamma_k)$. By (5) and Taylor's estimate,
$$
 \left|e^{\mathrm i(\Psi_k(t)-\Psi_k(t-h_k)-h_kd_k)}-Z(t)^2\right|
 \le C M/L\qquad (A_k(t)\ne0).
 \tag{7}
$$
In particular we do **not** need the shifted point in the same arc.

Define the partner polynomial by
$$
 P_{-k}(t)=(-1)^{\sum_i k_i}e^{-\mathrm i h_k d_k}
                 \overline{P_k(t-h_k)}.
 \tag{8}
$$
For identically zero terms take both polynomials zero. The coefficients of the partners agree in modulus at opposite frequencies exactly, and their bands are opposite. Moreover (4), (6) and (7) imply
$$
 \|P_{-k}-A_{-k} e^{-\mathrm i\Psi_k}\|_\infty
 \le C\sqrt\delta\left(L(M/L)^6+M/L\right).
$$
In fact after replacing the positive projection by its original wave we can replace $\overline{A_k(t-h_k)}$ by $\overline{A_k(t)}$ with error $O(\sqrt\delta\,M/L)$. The required phase correction is then exactly $Z^2$ up to (7), and is immaterial where the unshifted amplitude vanishes. Therefore
$$
 P=F+\sum_{0<|k|_1\le3}P_k
$$
is balanced by band separation and (8), and comparison with (3) proves (2).

## 3. Seed and iteration

Let $m$ be a large integer. On the $2m$ consecutive half-periods of $\sin(mt)$ choose signs $\sigma_j$ summing to two. With the corresponding step function $\sigma(t)$, the continuous map
$$
 W(t)=\cos(mt)+\mathrm i\sigma(t)\sin(mt)
$$
has modulus one, Lipschitz constant at most $m$, and winding one, since each half-period contributes $\sigma_j\pi$ to the change of argument. The frequency-$m$ portion of the real function $\sigma(t)\sin(mt)$ is $m^{-1}\sin(mt)$, by integrating against sine and cosine on each half-period. Thus $W_*=W-\mathrm i m^{-1}\sin(mt)$ has real and imaginary parts with disjoint Fourier supports. In particular its Fourier moduli are symmetric.

Use the nonnegative integral-one multiple $K_R$ of $(\sin(Rt/2)/\sin(t/2))^4$, $R=\lceil m^{5/3}\rceil$. It has bandwidth $2(R-1)$ and $\int t^2 K_R(t)\,dt/(2\pi)\le C/R^2$ on $[-\pi,\pi]$, by bounding the unnormalized kernel by $C\min(R^4,|t|^{-4})$ and its integral below by $cR^3$. Then $P_0=K_R*W_*$ is balanced. The map $K_R*W$ is within $C m/R$ of $W$ and its modulus is at least $1-Cm^2/R^2$, by taking the real projection onto $W(t)$ and using $\operatorname{Re}(\overline{W(t)}W(t-y))=1-|W(t-y)-W(t)|^2/2$. Thus $P_0$ has winding one and $\big\|\,|P_0|-1\,\big\|_\infty\le m^{-1}+C m^2/R^2$. For $\delta_0=20/m$ and $m$ sufficiently large this error is $\le\delta_0/10$, and $F_0=(1-\delta_0)P_0$ satisfies (1) since $5/3<a$.

At a general step take $\delta'=A\delta^a$ and $L=(\delta')^{-a}/C_0$, where $A>0$ is small and fixed. Since $a^2-a=a-1/2$,
$$
 \sqrt\delta\,M/L=C_0 A^a\delta^a,\qquad L(M/L)^5\longrightarrow0
$$
as $\delta\downarrow0$ (the exponent $5(a^2-a)-a^2$ is positive). As $a>1$ and $a<2$, first fixing $A$ sufficiently small and then $\delta_0$ sufficiently small makes $L\ge M$ and $E\le\delta'/10$ in (2). Consequently $F_{\rm new}=(1-\delta')P$ satisfies (1) with $\delta'$ in place of $\delta$: its modulus lies between $1-1.1\delta'$ and $1-0.9\delta'$ and its bandwidth is at most $(\delta')^{-a}$. It is balanced, within $C\sqrt\delta$ of $F$, and has the same winding by straight-line homotopy.

Iteration with $\delta_{j+1}=A\delta_j^a$ converges uniformly to a unimodular $f$ of winding one. Coefficientwise convergence preserves the exact Fourier modulus identities. For $X_j=\delta_j^{-a^2}$, the increment has bandwidth $\le A^{-a}X_j$ and sup norm at most $C X_j^{-\alpha_*}$. Hence by Bernstein its oscillation over distance $u$ is bounded by $C_A X_j^{-\alpha_*}\min(1,X_j u)$. Since $X_{j+1}\ge2X_j$, summing separately below and above $1/u$ gives the asserted $C^{0,\alpha_*}$ bound. $\square$
