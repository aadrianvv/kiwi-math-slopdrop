# Synthesis at a logarithmically weakened square-root decay

Research draft. Proposed proof, pending independent review. This is the positive result accompanying the [counterexample to Kátai's conjectures](PROOF.md).

**Prior result, retained as an alternative proof.** The positive regular-weight synthesis statements follow from [F. A. Shamoyan, *Division theorems and closed ideals in algebras of analytic functions with a majorant of finite growth* (1980), pp. 328, 330, Theorem 2.2](https://arar.sci.am/Content/111318/file_0.pdf#page=6); see also [S. A. Apresjan, Theorem C](https://www.mathnet.ru/links/90883f106e0397bda25ddf9bf2a577ad/sm2550_eng.pdf#page=5). For decay with denominator $L_d$, use the inductive growth algebra with majorant $\varphi(x)=x/L_{d+1}(x)^2$, adjusted on a bounded interval. Its closed ideals are determined by zero multiplicities since $\int_1^\infty dx/(xL_{d+1}(x))=\infty$. Bounded-coefficient generating functions lie in that algebra, polynomials are dense, and Cauchy’s estimate bounds the coefficients in each step by $\exp(O(\sqrt n/L_{d+1}(n)))$, so the sequence pairing is continuous there. Apply the result to the closure of the principal ideal. The weaker denominators in the other notes are covered as well. The negative unrestricted answer is implicit in classical model-space theory. No novelty or ranking is claimed.

## 1. Statement and scope

Let $L(n)\ge1$ be nondecreasing for positive integers $n$ and $L(n)=n^{o(1)}$. Put $\psi(0)=0$, $\psi(n)=\sqrt n/L(n)$ for $n\ge1$. Suppose $\psi$ is eventually nondecreasing and, for some $\lambda>1$,
$$
 \psi(2n)\ge\lambda\psi(n)\quad(n\text{ sufficiently large}),
 \qquad \sum_{j\ge1}\frac1{L(2^j)^2}=\infty.                          \tag{1}
$$
The model example is $\psi(n)=\sqrt{n/\log(e+n)}$.

**Theorem.** Suppose $t=(1,t_1,\ldots)$ is bounded and $R(z)=\sum_{n\ge0}t_nz^n$. If
$$
 \sum_{n\ge0}t_n b_{n+l}=0\quad(l\ge0),\qquad
 |b_n|\le C\exp(-c\psi(n))\quad(c>0),                                 \tag{2}
$$
then $b$ belongs to the $\ell^1$-closure of the span of the elementary solutions
$$
 (n^k\rho^n)_{n\ge0},\qquad
 |\rho|<1,\quad R(\rho)=0,\quad 0\le k<\operatorname{ord}_\rho R .
$$
Thus $b=0$ if $R$ has no zero in the disk.

This gives a decay-restricted form of [Kátai (2003), Conjectures 1 and 2, pp.87–88](https://real.mtak.hu/142343/1/AAPASM_30_from87to100.pdf#page=1). The counterexample in the accompanying proof excludes all powers $n^\alpha$ with $\alpha<1/2$ in place of $\psi(n)$. We make no claim of an optimal logarithmic factor.

The series in (1) is the dyadic version of the weight condition of [El-Fallah, Kellay and Seip, *Cyclicity of singular inner functions from the corona theorem*, Theorem 1](https://arxiv.org/pdf/1012.5822#page=1), with $\log\omega(n)$ proportional to $\psi(n)$. That theorem already gives the zero-free conclusion when **the function** $R$ is bounded. Indeed $\sum(\log\omega(n))^2/n^2$ diverges by dyadic comparison, and with $\log\omega(n)$ a small positive multiple of $\psi(n)$ the functional given by $b$ is continuous on their coefficient space. See also p.2 there for Beurling and Nikolskii, including a stronger logarithmic range for regular weights in that setting. The use of consecutive frequency scales to absorb small factors is related to their method.

Here $R$ need not be bounded or in the Nevanlinna class. The zero set need not even satisfy the Blaschke condition: for instance
$$
 R(z)=\prod_{j\ge0}\big(1-z^{3^j}-z^{2\cdot3^j}\big)
$$
has coefficients $\pm1$ by ternary expansion, yet at the $j$-th level has $3^j$ zeros of modulus $((\sqrt5-1)/2)^{1/3^j}$. The main step below is to pass between functions with nested, not necessarily identical, zero divisors. A random partition of the extra zeros keeps **all** intermediate products small. No fractional powers at zeros are used.

## 2. A divisibility principle

For an analytic function $F$ on the disk write $M_F(r)=\max_{|z|=r}|F(z)|$. We prove the stronger implication: let $R,A$ be nonzero analytic functions with $R(0)=1$ and, for some $0<\theta<1$,
$$
 \log^+M_R(r)+\log^+M_A(r)\le C(1-r)^{-\theta},
 \qquad G=A/R\ \text{analytic on the disk}.                          \tag{3}
$$
If $R(\sigma)b=0$ and $b$ has the decay in (2), then $A(\sigma)b=0$. Here
$$
 (F(\sigma)b)_l=\sum_{n\ge0}([z^n]F)b_{n+l}.
$$
These sums for $R,A$ converge absolutely by Cauchy's estimate with $1-r=n^{-1/(1+\theta)}$, giving coefficients $O(\exp(C' n^{\theta/(1+\theta)}))$. We may suppose $A(0)\ne0$ by removing an initial power of $z$ and shifting the conclusion.

To deduce the theorem, take any bounded sequence $(a_n)$ annihilating the elementary solutions under the bilinear pairing. Its generating function $A$ vanishes at each zero of $R$ with at least the same multiplicity, by applying powers of $z\,d/dz$ and using $R(0)=1$. Both functions have bounded coefficients, so (3) holds unless $A=0$, a trivial case. The principle implies $\sum a_n b_n=0$. Hahn–Banach gives the claimed closure.

### 2.1. Growth of the quotient

We need
$$
 \log^+ M_G(r)\le C'/(1-r).                                           \tag{4}
$$
For each radius $s$ avoiding the zeros of $R$, let $u_s$ be harmonic in $|z|<s$ with boundary values $-\log|R|$. Then $u_s\le-\log|R|$ by the subharmonic maximum principle applied to $u_s+\log|R|$. In particular $u_s$ decreases on common subdisks as $s$ increases, and $u_s\ge-C(1-s)^{-\theta}$.

Take $r_k=1-2^{-k}$ and increasing radii $s_k$ avoiding the zeros, with
$$
 2^{-k}/(k+2)^2\le 1-s_k\le 2\cdot2^{-k}/(k+2)^2,\qquad k\ge1 .
$$
Along any radius, from $r_k$ to $r_{k+1}$ in the disk of radius $s_k$, the Harnack ratio for $u_{s_k}+C(1-s_k)^{-\theta}$ is bounded by
$$
 \frac{s_k+r_{k+1}}{s_k+r_k}\frac{s_k-r_k}{s_k-r_{k+1}}
 \le 2(1+C_1(2^{-k}+k^{-2})).
$$
This follows also by comparing the two Poisson kernels. At $r_k$ we can upper-bound $u_{s_k}$ by $u_{s_{k-1}}$ for $k\ge2$. Thus the positive parts of $2^{-k}\max_{|z|=r_k}u_{s_{k-1}}$ grow at most by factors $1+O(2^{-k}+k^{-2})$ plus $O(2^{-k(1-\theta)}(k+2)^{2\theta})$. Both error series are summable. It follows that $u_{s_k}\le C_2 2^k$ on $|z|\le r_{k+1}$. Now $\log|G|\le u_{s_k}+C(1-s_k)^{-\theta}$ there by comparison on $|z|=s_k$. This proves (4).

### 2.2. Balanced factorization

For some $\eta<1$ and every $0\le v\le1$ we will construct $P_v$ with $P_0=1$, $P_1=G$, and $P_v/P_u$ analytic for $u\le v$. Uniformly,
$$
 \begin{aligned}
 \log^+ M_{R P_v}(r)&\le C_3(1-r)^{-\eta},\\
 \log^+ M_{P_v/P_u}(r)&\le C_3\big((v-u)/(1-r)+(1-r)^{-\eta}\big).
 \end{aligned}                                                       \tag{5}
$$

List the zeros $\rho$ of $G$ with multiplicities, none at zero. By Jensen's formula for $A$ at radius $1-\delta/2$ (or by a limiting radius), the number with $d_\rho=1-|\rho|\ge\delta$ is $O(\delta^{-1-\theta})$. In particular $\sum d_\rho^2<\infty$. Define
$$
 U_\rho(z)=\frac{1-|\rho|^2}{1-\bar\rho z},\qquad
 E_\rho(z)=(1-U_\rho(z))\exp(U_\rho(z)).
$$
Then $G=e^h\prod_\rho E_\rho$ for some analytic $h$: the product converges on compact subsets because $E_\rho-1=O(|U_\rho|^2)$ for small $U_\rho$, and it accounts precisely for the zeros, leaving a nonvanishing quotient.

Take independent uniform labels $X_\rho$ in $(0,1)$, one per copy of a zero. Set
$$
 P_v=e^{vh}\prod_{X_\rho<v}E_\rho .
$$
Choose $(1+\theta)/2<\eta<1$. For each sufficiently small dyadic $\delta$ select a circle $|z|=r$ with $1-r\in[\delta,2\delta]$ at radial distance at least $\delta^4$ from every zero of $A$. This is possible by the same Jensen count, since the excluded length is $O(\delta^{3-\theta})$. Put $q_\rho(z)=\log|E_\rho(z)|$ there. Uniformly on the circle,
$$
 \begin{split}
 \sum_\rho |q_\rho|&\ll\delta^{-1-\theta}\log(1/\delta),\\
 \sum_\rho q_\rho^2&\ll\delta^{-1-\theta}\log^2(1/\delta),\\
 \sum_\rho |\partial_{\arg z}q_\rho|&\ll\delta^{-7}.                  \tag{6}
 \end{split}
$$
Indeed for $d_\rho\ge\delta/8$ we have $|U_\rho|\le2$ and $|1-U_\rho|=|\rho|\,|\rho-z|/|1-\bar\rho z|\gg\delta^4$, since the zero moduli are bounded below. So $|q_\rho|\ll\log(1/\delta)$ and its angular derivative is $O(\delta^{-5})$ by differentiation ($|U_\rho'|\ll\delta^{-1}$). There are $O(\delta^{-1-\theta})$ such terms. For $d_\rho<\delta/8$ the bounds are $O((d_\rho/\delta)^2)$ for $|q_\rho|$ and $O(\delta^{-1}(d_\rho/\delta)^2)$ for its angular derivative, by $|U_\rho|\le2d_\rho/\delta$ and the quadratic cancellation in $\log E_\rho$. Summing by dyadic ranges of $d_\rho$ gives (6).

Almost surely on all sufficiently small selected circles,
$$
 \sup_{z,v}\left|\sum_\rho(\mathbf1_{X_\rho<v}-v)q_\rho(z)\right|
 \ll\delta^{-\eta}.                                                  \tag{7}
$$
To prove it, use grids of mesh at most $\delta^{10}$ with $O(\delta^{-10})$ points each in the angle and in $v$. At each grid pair apply Hoeffding's inequality separately to the positive and negative parts of the $q_\rho$, with threshold $\delta^{-\eta}$. It applies to countable sums by absolute convergence. The probability of any grid failure is at most
$$
 O\left(\delta^{-20}\exp\left[-c_1\delta^{-(2\eta-1-\theta)}
                                   /\log^2(1/\delta)\right]\right),
$$
summable over the dyadic scales. Between consecutive $v$-values use monotonicity of the uncentered sum for each nonnegative part, costing at most $\delta^{10}\sum |q_\rho|$ in the centering. For intervening angles use the derivative bound in (6). Borel–Cantelli proves (7).

Fix one such labeling. Equation (7) says
$$
 \log |R P_v|=(1-v)\log|R|+v\log|A|+O(\delta^{-\eta})
$$
on these circles, and $\log|P_v/P_u|=(v-u)\log|G|+O(\delta^{-\eta})$. Equations (3), (4), and the maximum principle give (5) at all radii, since the boundary distances of consecutive selected circles are comparable. A fixed good circle supplies uniform bounds on the remaining compact disk.

## 3. Spending the factorization in decreasing scales

Write $B_v=R P_v$ and $G_{u,v}=P_v/P_u$. With $\xi=\eta/(1+\eta)<1/2$, (5) implies
$$
 \begin{split}
 |[z^n]B_v|&\le C_4 e^{C_4 n^\xi},\\
 |[z^n]G_{u,v}|&\le C_4\exp\big(C_4(n^\xi+\sqrt{(v-u)n})\big).           \tag{8}
 \end{split}
$$
For the second inequality take $1-r=\max(n^{-1/(1+\eta)},\sqrt{(v-u)/n})$ in Cauchy's estimate for large $n$. Use the first choice alone for the first inequality.

Put $p_j=\psi(2^j)$ and
$$
 Y_j(v)=\max_{0\le l\le2^j}|(B_v(\sigma)b)_l|.
$$
There is a constant $c_0>0$ such that for any sufficiently small $\epsilon>0$ one can choose $a>0$ so that, for all large $j$,
$$
 0\le v-u\le a/L(2^j)^2
 \quad\Longrightarrow\quad
 Y_j(v)\le e^{\epsilon p_j}Y_{j+1}(u)+e^{-c_0p_j}.                    \tag{9}
$$

Here one must not assume that an infinite coefficient convolution against $G_{u,v}$ is summable. Take $N=2^j$. By (8),
$$
 \sum_{m=0}^{N}|[z^m]G_{u,v}|\le e^{\epsilon p_j}
$$
for $a$ sufficiently small and $j$ large, since $N^\xi+\log N=o(p_j)$. Compare $(B_v(\sigma)b)_l$ for $l\le N$ with
$$
 \sum_{m=0}^{N}([z^m]G_{u,v})(B_u(\sigma)b)_{l+m}.
$$
The coefficients against $b_{l+n}$ match for $n\le N$. The two tails together are bounded by
$$
 C_5(1+e^{\epsilon p_j})\sum_{n>N}\exp(C_4 n^\xi-c\psi(n)).
$$
This is at most $e^{-c_0p_j}$ with $c_0$, for example, $c/4$ and sufficiently small $\epsilon$, since $n^\xi=o(\psi(n))$, $\psi(n)\ge p_j$ for $n>N$, and $\sum_n e^{-c\psi(n)/4}<\infty$. This proves (9).

Take $d=c_0/2$ and choose $\epsilon<d(\lambda-1)/2$ additionally. Then the bound $Y_{j+1}(u)\le e^{-d p_{j+1}}$ propagates in (9) to $Y_j(v)\le e^{-d p_j}$ for all large $j$. Fix arbitrarily large $j_0$. By (1), there is $J\ge j_0$ such that
$$
 \sum_{j=j_0}^J a/L(2^j)^2\ge1.
$$
Starting with $Y_{J+1}(0)=0$ by (2), increase the factor parameter at each step $j=J,J-1,\ldots,j_0$ by its allowance $a/L(2^j)^2$ or the remaining distance to 1, whichever is smaller. Thus $Y_{j_0}(1)\le e^{-d p_{j_0}}$. Sending $j_0\to\infty$ proves $A(\sigma)b=0$ as desired.
