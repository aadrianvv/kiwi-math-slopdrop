# A sharp logarithmic border for shift-kernel synthesis

Research draft. Proposed proof, pending independent review. This accompanies the [counterexample and elementary square-root result](PROOF.md). The sharper positive argument here is independent of that proof.

**Prior result, retained as an alternative proof.** The positive regular-weight synthesis statements follow from [F. A. Shamoyan, *Division theorems and closed ideals in algebras of analytic functions with a majorant of finite growth* (1980), pp. 328, 330, Theorem 2.2](https://arar.sci.am/Content/111318/file_0.pdf#page=6); see also [S. A. Apresjan, Theorem C](https://www.mathnet.ru/links/90883f106e0397bda25ddf9bf2a577ad/sm2550_eng.pdf#page=5). For decay with denominator $L_d$, use the inductive growth algebra with majorant $\varphi(x)=x/L_{d+1}(x)^2$, adjusted on a bounded interval. Its closed ideals are determined by zero multiplicities since $\int_1^\infty dx/(xL_{d+1}(x))=\infty$. Bounded-coefficient generating functions lie in that algebra, polynomials are dense, and Cauchy’s estimate bounds the coefficients in each step by $\exp(O(\sqrt n/L_{d+1}(n)))$, so the sequence pairing is continuous there. Apply the result to the closure of the principal ideal. The weaker denominators in the other notes are covered as well. The negative unrestricted answer is implicit in classical model-space theory. No novelty or ranking is claimed.

## 1. Statement

Let $L_0=1$,
$$
 \ell_1(x)=\log(e+x),\quad \ell_{j+1}(x)=\log(e+\ell_j(x)),\quad
 L_j(x)=\ell_1(x)\cdots\ell_j(x)\qquad (x\ge0).
$$
Write $\mathcal E(L)$ for sequences satisfying $|b_n|\le C\exp(-c\sqrt n/L(n))$ for some $c,C>0$.

**Theorem.** Suppose $R(z)=\sum_{n\ge0}t_nz^n$, where $t_0=1$ and the $t_n$ are bounded. Fix an integer $d\ge0$.

1. If $b\in\mathcal E(L_d)$ and
   $$
   \sum_{n\ge0}t_n b_{n+l}=0\quad(l\ge0),                            \tag{1}
   $$
   then $b$ is in the $\ell^1$-closure of the span of the sequences $(n^k\rho^n)_{n\ge0}$, over all zeros $\rho$ of $R$ in the open disk and all $0\le k<\operatorname{ord}_\rho R$. In particular $b=0$ for zero-free $R$.
2. For each $\epsilon>0$, there is a nonzero solution of (1) in $\mathcal E(L_d\ell_{d+1}^{1+\epsilon})$ for the single bounded zero-free symbol
   $$
   R(z)=e\exp\left(-\frac{1+z}{1-z}\right).
   $$

Thus the threshold is exact along every fixed finite chain of logarithms; for example the exponent of $\log(e+n)$ in the denominator alone can be 1 but not $1+\epsilon$. No characterization for arbitrary weights is asserted.

### Prior context

For [Kátai (2003), Conjectures 1–2, pp.87–88](https://real.mtak.hu/142343/1/AAPASM_30_from87to100.pdf#page=1), the decay condition is an additional restriction, not part of the conjectures. The counterexamples use a classical singular inner function. The regular-weight border itself in the **bounded, zero-free function** problem is classical: see [El-Fallah, Kellay and Seip, pp.1–2](https://arxiv.org/pdf/1012.5822#page=1) on Beurling and Nikolskii, and the [1971 paper of Nikolskii, English summary p.366](https://arar.sci.am/Content/110880/download/#page=22) on noncyclicity. For example the Nikolskii criterion cited there by El-Fallah, Kellay and Seip applies with $\log\omega(n)=c'\sqrt n/L_d(n)$ for large $n$, $0<c'<c$: this is eventually increasing and concave (differentiate, using $x L_d'/L_d,x^2 L_d''/L_d=o(1)$), and $\sum \log\omega(n)/n^{3/2}=\infty$. A finite initial segment can be adjusted for concavity. The functional given by $b$ is then continuous on the corresponding coefficient Hilbert space, so no such functional can annihilate polynomial multiples of a bounded zero-free cyclic function. We claim no new threshold in that setting.

Our positive assertion treats **bounded coefficients**, without assuming a bounded function, bounded characteristic, or a Blaschke zero set. For example $\prod_{j\ge0}(1-z^{3^j}-z^{2\cdot3^j})$ has coefficients $\pm1$ by ternary expansion, and its $j$-th factor contributes $3^j$ zeros of modulus $((\sqrt5-1)/2)^{1/3^j}$. The issue is to compare symbols with **nested zero divisors**. We will strip only a finite part of the excess divisor, and use an estimate on a long but finite range of derivative orders. A limiting infinite Blaschke product need not exist.

## 2. Reduction and harmonic estimates

For an analytic function $D$ on the disk set
$$
 (D(\sigma)b)_l=\sum_{n\ge0}([z^n]D)b_{n+l}
$$
when the sums converge. We prove the following stronger implication for $b\in\mathcal E(L_d)$:
$$
 R(\sigma)b=0,\quad G=A/R\text{ analytic on the disk}
 \quad\Longrightarrow\quad A(\sigma)b=0                              \tag{2}
$$
for any nonzero $R,A$ of polynomial growth $O((1-|z|)^{-C})$, with $R(0)=1$. They have polynomially bounded coefficients by Cauchy's estimate, and conversely. Remove an initial power of $z$ from $A$ if needed, shifting the conclusion, so $G(0)\ne0$.

To see why (2) suffices, take any bounded sequence $a$ annihilating the displayed elementary solutions under the bilinear pairing. Its generating function $A$ has a zero at each $\rho$ of at least the prescribed multiplicity, by the operators $(z\,d/dz)^k$ and $\rho\ne0$. Thus $\sum a_n b_n=0$ by (2), also trivially if $A=0$. Apply Hahn–Banach.

For $F=R,A$ and a radius $s$ avoiding the zeros write $u^F_s$ for the harmonic function in the disk of radius $s$ with boundary values $-\log|F|$. Then
$$
 u_s^F\le-\log|F|,\qquad u_s^F\ge-C\log(e/(1-s)),
$$
and $u_s^F$ decreases on common disks as $s$ increases. These follow by the maximum principle, using subharmonicity of $u_s^F+\log|F|$ for the first.

Let $N$ be large, $H=\log N$, and choose $s<s'<1$ avoiding both zero sets with
$$
 N^{-2}<1-s<2N^{-2},\qquad N^{-2}/4<1-s'<N^{-2}/2 .
$$
For $\delta=1-|z|\ge N^{-1}$ we have
$$
 -CH\le u_s^F(z)\le C/\delta.                                        \tag{3}
$$
Here is a uniform proof of the upper bound. Put $r_j=1-2^{-j}$, $j\ge1$, and choose increasing radii $s_j$ avoiding the zeros with $2^{-j}/(j+2)^2\le 1-s_j\le 2\cdot2^{-j}/(j+2)^2$. Apply Harnack to $u_{s_j}^F+C(j+1)$ along any radius, going from $r_j$ to $r_{j+1}$. The ratio bound is
$$
 \frac{s_j+r_{j+1}}{s_j+r_j}\frac{s_j-r_j}{s_j-r_{j+1}}
 \le 2(1+C(2^{-j}+j^{-2})).
$$
At $r_j$ we can upper-bound $u_{s_j}^F$ by $u_{s_{j-1}}^F$ for $j\ge2$. Thus the positive parts of $2^{-j}\max_{|z|=r_j}u_{s_{j-1}}^F$ grow by at most factors $1+O(2^{-j}+j^{-2})$ plus $O(2^{-j}(j+1))$. Both errors are summable, so $u_{s_j}^F\le C2^j$ throughout $|z|\le r_{j+1}$. For $r_j\le|z|\le r_{j+1}$ in our range, $s_j\le s$ for large $N$, since $1-s_j\gg N^{-1}H^{-2}$. Monotonicity gives (3), also on the initial compact disk.

## 3. Balancing the two endpoints

Write $B_{\rho,q}(z)=q(z-\rho)/(q^2-\bar\rho z)$ for the Blaschke factor of radius $q>|\rho|$, and let
$$
 B(z)=\prod_{\rho:\,G(\rho)=0,\ |\rho|<s} B_{\rho,1}(z)
$$
with multiplicities. This is a **unit**-disk Blaschke product, so $|B|\le1$ there. In $|z|<s$, $R B$ and $A$ now have the same zeros with the same multiplicities. Put
$$
 h=\log(G/B),\qquad |\Im h(0)|\le\pi ,
$$
using an analytic logarithm on this smaller disk.

Choose $C_0$ fixed and large so the harmonic functions
$$
 u=C_0 H+u_s^{R B},\qquad v=C_0 H+u_s^A
$$
are positive in $|z|<s$. In that disk
$$
 \Re h=u-v,\qquad
 \log|R B|\le C_0H-u,\qquad \log|A|\le C_0H-v.
$$
Indeed the identity follows from the boundary data and harmonicity. Uniformly for $\delta\ge N^{-1}$,
$$
 u,v\le C(H+1/\delta).                                                \tag{4}
$$
To verify this for the potentially large $B$, recall that factoring the finitely many zeros in the disk of radius $q$ gives
$$
 u_q^F=-\log|F|+\sum_{F(\rho)=0,\ |\rho|<q}\log |B_{\rho,q}|.
$$
Singularities in the formula are removable in combination. Hence
$$
 u_s^{R B}-u_s^R
 =\sum_{G(\rho)=0,\ |\rho|<s}\log|B_{\rho,s}/B_{\rho,1}|
 \le C (u_s^A-u_{s'}^A).
$$
For the inequality, each selected $\rho$ occurs among the zeros of $A$ and contributes $\log|B_{\rho,s}/B_{\rho,s'}|$ to the difference on the right. All other contributions are nonnegative. Moreover
$$
 -\partial_q\log |B_{\rho,q}(z)|
 =\frac1q\,\frac{q^4-|\rho z|^2}{|q^2-\bar\rho z|^2},
$$
and for $s\le q\le1$, $|z|\le 1-N^{-1}$ this is positive and comparable throughout the interval, uniformly in $\rho$. Indeed the variations $O(N^{-2})$ in the numerator and the unsquared denominator size are small against lower bounds $\gg N^{-1}$. Since $s'-s\asymp1-s$, the asserted inequality follows by integration. Now (3) and the lower bound for $u_{s'}^A$ give (4).

We also need the harmonic conjugates. If $U$ is analytic with $\Re U=u$ and $\Im U(0)=0$, then for $|z|=1-\delta$, $\delta\ge N^{-1}$,
$$
 |\Im U(z)|\le C\left(H^2+\sqrt{u(z)/\delta}\right).
$$
Indeed at the point $w$ on the same radius of depth $t\in[\delta,1]$, the positive-real-part estimate gives $|U'(w)|\le C u(w)/t$ by Schwarz's lemma on the centered disk of radius $s-|w|\asymp t$. Harnack along this radius gives $u(w)\le C(t/\delta)u(z)$. Combining with (4) and integrating,
$$
 \int_\delta^1\frac{u(w)}{t}\,dt
 \le C\int_\delta^1\left(\frac{H}{t}+
           \min\left\{\frac1{t^2},\frac{u(z)}{\delta}\right\}\right)dt
 \le C\left(H^2+\sqrt{u(z)/\delta}\right).
$$
Subtracting the corresponding conjugate for $v$ therefore yields
$$
 |\Im h(z)|\le C\left(H^2+\sqrt{u(z)/\delta}+\sqrt{v(z)/\delta}\right).    \tag{5}
$$

## 4. A finite quasianalytic estimate

Use the analytic joining family, for $x\in\mathbb C$, $|z|<s$,
$$
 D(x,z)=R(z)B(z)\exp\big(\sin^2(x)\,h(z)\big).
$$
In particular $D(0,z)=R B$ and $D(\pi/2,z)=A$. For real $x,y$, $|y|\le1/4$, and $\delta\ge N^{-1}$ we have
$$
 \log|D(x+iy,z)|\le C\big(H^2+y^2/\delta\big).                       \tag{6}
$$
In fact if $p=\sin^2 x$, then $\Re\sin^2(x+iy)=p+O(y^2)$ and $|\Im\sin^2(x+iy)|\le C|y|\sqrt{p(1-p)}$. The real-parameter bound is $C_0H-(1-p)u-pv$. Its perturbation costs at most
$$
 C y^2 (u+v)
   +C|y|\sqrt{p(1-p)}\left(H^2+\sqrt{u/\delta}+\sqrt{v/\delta}\right)
$$
by (5). Absorb the two square-root terms respectively into $(1-p)u$ and $pv$ at cost $O(y^2/\delta)$, and use (4). This proves (6).

For $n\le N$ apply Cauchy's estimate at depth $\delta=\max(N^{-1},|y|/\sqrt{n+1})$:
$$
 |[z^n]D(x+iy,z)|\le\exp\left(C H^2+C |y|\sqrt{n+1}\right).
$$
For $k\ge1$, Cauchy's estimate in the parameter on a disk of radius $\min(1/4,k/\sqrt{n+1})$ now gives
$$
 |\partial_x^k [z^n]D(x,z)|
 \le e^{C H^2}\big(C(k+\sqrt{n+1})\big)^k\qquad(x\in\mathbb R).
$$

Write $L=L_d$ and put
$$
 f_N(x)=\sum_{n=0}^N b_n [z^n]D(x,z).
$$
Uniformly for real $x$ and $k\ge0$,
$$
 |f_N^{(k)}(x)|\le e^{C_1 H^2} M_k,\qquad
 M_0=1,\qquad M_k=\prod_{j=1}^k \mu_j,\quad \mu_j=C_2 j L(j).        \tag{7}
$$
Indeed for $k\ge1$ the supremum over $n$ of
$(k+\sqrt{n+1})e^{-c\sqrt n/(2kL(n))}$ is $O(k L(k))$. For $n\le k^4$ use $L(k^4)\ll L(k)$ and maximize; for $n>k^4$ the exponent in absolute value dominates a constant times $n^{1/8}$ for large $n$. The remaining half of the exponential decay is summable. Finally $(k L(k))^k\le C^k\prod_{j=1}^k jL(j)$: $x L'(x)/L(x)$ is bounded, so $L(k)/L(j)\le(k/j)^C$, and $k^k/k!\le e^k$. This yields (7), including $k=0$ by the real-parameter bound.

In contrast the derivatives at zero satisfy
$$
 |f_N^{(k)}(0)|\le \exp(-c_1\sqrt N/L(N)),\qquad 0\le k\le K=\lfloor N^{1/3}\rfloor .  \tag{8}
$$
To see this, set
$$
 J_k(z)=B(z)\left.\partial_x^k\exp\big(\sin^2(x)h(z)\big)\right|_{x=0}.
$$
On $|z|=1-1/N$, (4)–(5) give $|h|\le C N$; also $|B|\le1$. Cauchy on $|x|=1/N$ and then in $z$ gives
$$
 |[z^m]J_k|\le C k! N^k\quad(m\le N).
$$
Since $\partial_x^k D(0,z)=R J_k$, we have
$$
 f_N^{(k)}(0)
 = \sum_{m=0}^N ([z^m]J_k)\sum_{j=0}^{N-m}([z^j]R)b_{j+m}.
$$
By (1) each inner sum equals minus its tail beyond $j+m=N$. The tails are $O(\exp(-c\sqrt N/(2L(N))))$, uniformly in $m$, since $R$ has polynomially bounded coefficients, $\sqrt n/L(n)$ is eventually increasing, and the unused half of the decay absorbs every polynomial. The factor $C(N+1)k!N^k$ costs $\exp(O(N^{1/3}\log N))$ in the indicated range, proving (8). This argument never applies an infinite multiplier to a function defined only on $|z|<s$.

For clarity here is the elementary finite-order version of Bang's quasianalytic argument. Put $g=e^{-C_1 H^2} f_N$ and
$$
 Q(x)=\max_{0\le j\le K}\frac{|g^{(j)}(x)|}{e^j M_j}.
$$
Choose $C_2\ge1$. For $1\le m\le K$,
$$
 Q(x+a)\le\max\{Q(x),e^{-m}\}\exp(e\mu_m |a|)\qquad(x,a\in\mathbb R). \tag{9}
$$
For $j\ge m$ this follows at once from (7). For $j<m$ use Taylor's formula through order $m-j-1$ for $g^{(j)}$, bounding the remainder by $M_m |a|^{m-j}/(m-j)!$. After division by $e^j M_j$, the Taylor terms are at most $Q(x)(e\mu_m |a|)^i/i!$, and the remainder obeys the same bound with $i=m-j$ and $Q(x)$ replaced by $e^{-m}$, since the ratios $\mu_j$ increase. This proves (9).

Now $Q(0)\le e^{-K}$ by (8). Let $m_0=\lceil H^3\rceil$. If $Q$ reached $e^{-m_0}$ by $\pi/2$, the consecutive first crossings from $e^{-m}$ to $e^{-m+1}$ would require total length at least
$$
 \sum_{m=m_0+1}^K\frac1{e\mu_m}\ \longrightarrow\ \infty .
$$
Indeed $\int_{m_0}^K dx/(xL_d(x))$ diverges in this limit: compare with the difference of the $(d+1)$-fold iterated logarithms at $N^{1/3}$ and $(\log N)^3$. Hence $|f_N(\pi/2)|\le e^{C_1 H^2-m_0}\to0$. As $D(\pi/2,z)=A(z)$ this proves $\sum_n ([z^n]A)b_n=0$. Apply the same argument to each fixed shift of $b$ to get (2).

## 5. Sharpness at every finite logarithmic level

Write $W=L_d\ell_{d+1}^{1+\epsilon}$. Since $\sum_{j\ge1}1/(jW(j))<\infty$, there is a nonnegative smooth function $\phi$ of integral one supported compactly in $(0,1)$ with
$$
 \|\phi^{(k)}\|_\infty\le C^{k+1} k!\, W(k)^k .
$$
Indeed convolve uniform probability laws on centered intervals of lengths $\eta/(jW(j))$, $j\ge1$, and translate to $1/2$, taking $\eta$ sufficiently small. The infinite convolution exists as the distribution of an absolutely convergent random series. Differentiating the first $k$ factors once each in the sense of distributions costs total variation at most $\prod_{j=1}^k 2jW(j)/\eta$. The next two give a continuous density with supremum at most $(k+1)W(k+1)/\eta$, and the remaining probability convolution does not increase the supremum. This gives the claimed continuous derivatives and bound.

Set $w=(1+z)/(1-z)$,
$$
 B_*(z)=\frac1{1-z}\int_0^1\phi(t)e^{-t w}\,dt=\sum_{n\ge0} b_n z^n .
$$
As in [the elementary proof, §2](PROOF.md), $B_*(0)>0$ and the boundary function $B_*\overline{\exp(-w)}$ agrees off $1$ with the exterior analytic function $(1-z)^{-1}\int_0^1\phi(t)e^{(1-t)w}\,dt$ vanishing at infinity. Both the interior and exterior functions extend continuously by zero at $1$ by repeated integration by parts in their respective half-planes of $w$. Thus the nonnegative Fourier modes of this product vanish, giving (1) once we have the bounds below, since $R=e\exp(-w)$ has real coefficients.

For $\widehat\phi(\xi)=\int_0^1\phi(t)e^{-it\xi}dt$ the derivative bounds and integration by parts yield
$$
 |\widehat\phi(\xi)|\le C\exp\big(|\Im\xi|-c|\xi|/W(|\xi|)\big)
$$
by taking order $\lfloor c'|\xi|/W(|\xi|)\rfloor$ with $c'>0$ sufficiently small, using monotonicity of $W$. On the boundary,
$$
 B_*(e^{i\theta})=(1-e^{i\theta})^{-1}\widehat\phi(\cot(\theta/2)).
$$
For small real nonzero $\theta$ put $X=1/|\theta|$. In the complex disk about $\theta$ of radius $\beta/(X W(X))$ the cotangent has magnitude comparable to $X$ and imaginary part $O(\beta X/W(X))$. Take $\beta$ sufficiently small, using $W(CX)\ll_C W(X)$ for any fixed $C>0$. Cauchy's estimate bounds the $k$-th derivative of the boundary function by
$$
 C^{k+1} k! X^{k+1} W(X)^k e^{-c' X/W(X)}
 \le C_3^{k+1}(k!)^2 W(k)^{2k}.
$$
Indeed $X e^{-c'X/(2W(X))}$ is bounded, and for $k\ge1$
$$
 \sup_{X\ge1} X W(X)e^{-c'X/(2kW(X))}\ll k W(k)^2:
$$
for $X\le k^2$ maximize using $W(k^2)\ll W(k)$, and for $X>k^2$ use $X/(kW(X))\gg X^{1/4}$. All derivatives vanish at the join. On the remaining arcs a fixed analytic neighborhood suffices. Integration by parts in the Fourier coefficients with $k=\lfloor c''\sqrt n/W(n)\rfloor$, $c''$ sufficiently small, gives
$$
 |b_n|\le C_4 e^{-c_4\sqrt n/W(n)}.
$$
In particular the coefficients are absolutely summable and the claimed counterexample follows.
