# Kátai's shift-kernel conjectures: counterexample and a square-root threshold

Research draft. Proposed proof, pending independent review.

**Prior result, retained as an alternative proof.** The positive regular-weight synthesis statements follow from [F. A. Shamoyan, *Division theorems and closed ideals in algebras of analytic functions with a majorant of finite growth* (1980), pp. 328, 330, Theorem 2.2](https://arar.sci.am/Content/111318/file_0.pdf#page=6); see also [S. A. Apresjan, Theorem C](https://www.mathnet.ru/links/90883f106e0397bda25ddf9bf2a577ad/sm2550_eng.pdf#page=5). For decay with denominator $L_d$, use the inductive growth algebra with majorant $\varphi(x)=x/L_{d+1}(x)^2$, adjusted on a bounded interval. Its closed ideals are determined by zero multiplicities since $\int_1^\infty dx/(xL_{d+1}(x))=\infty$. Bounded-coefficient generating functions lie in that algebra, polynomials are dense, and Cauchy’s estimate bounds the coefficients in each step by $\exp(O(\sqrt n/L_{d+1}(n)))$, so the sequence pairing is continuous there. Apply the result to the closure of the principal ideal. The weaker denominators in the other notes are covered as well. The negative unrestricted answer is implicit in classical model-space theory. No novelty or ranking is claimed.

## 1. The questions and the qualification

For a bounded complex sequence $t=(1,t_1,t_2,\ldots)$ set
$$
 R(z)=\sum_{n\ge0}t_n z^n,\qquad
 H_t=\left\{b\in\ell^1:\ 
       \sum_{n\ge0}t_n b_{n+l}=0\text{ for every }l\ge0\right\}.
$$
This is the bilinear pairing, without conjugation. The elementary solutions are $(n^j\rho^n)_{n\ge0}$ for zeros $\rho$ of $R$ in the open unit disk and $0\le j<\operatorname{ord}_\rho R$.

[Kátai (2003), pp.87–88, Conjectures 1 and 2](https://real.mtak.hu/142343/1/AAPASM_30_from87to100.pdf#page=1), repeated in [Kátai (2009), §3](https://publi.math.unideb.hu/paper/1392/download/10_5486_PMD_2009_4342.pdf#page=4), proposed that their span is dense in $H_t$ in $\ell^1$, and in particular that $H_t=0$ when $R$ is zero-free there. His 2003 Theorem 1 gives the exact span for exponentially decreasing solutions.

**Both conjectures as stated are false.** In fact the same zero-free $R$ below has, for every $0<\alpha<1/2$, a nonzero solution satisfying
$$
 |b_n|\le C\exp(-c n^\alpha),\qquad c>0.
$$
On the other hand, for **every bounded coefficient sequence** $t$ as above with $R$ zero-free,
$$
 b\in H_t,\quad |b_n|\le C\exp(-c\sqrt n),\quad c>0
 \qquad\Longrightarrow\qquad b=0.                                   \tag{1}
$$

**Prior work.** The negative answer is already implicit in classical analysis, not a new model-space phenomenon. For example, [Limani–Malman, *On model spaces and density of functions smooth on the boundary*](https://arxiv.org/abs/2101.01746) gives smooth elements in the model space of a one-point singular inner function. Smoothness gives summable Taylor coefficients, and model-space orthogonality is exactly the required annihilation after conjugating coefficients. For the scale of the counterexample see also the Beurling–Nikolskii theory and [Borichev–El-Fallah–Hanine, *Cyclicity in weighted Bergman type spaces*, §§1–2](https://arxiv.org/pdf/1304.0994#page=2). We give explicit witnesses and estimates.

When $R$ itself is bounded, (1) follows already from [El-Fallah–Kellay–Seip, Theorem 1 and the historical comparison on pp.1–2](https://arxiv.org/pdf/1012.5822#page=1): take $\omega(n)=\exp(c\sqrt n/2)$, so the functional given by $b$ is continuous on their weighted space and vanishes on all polynomial multiples of the cyclic element $R$. There are stronger logarithmic refinements for that class. Here the **coefficients** are bounded; no boundedness of $R$ itself or Nevanlinna-class hypothesis is assumed.

## 2. A single zero-free symbol

Put
$$
 w(z)=\frac{1+z}{1-z},\quad S(z)=\exp(-w(z)),\quad R(z)=e S(z).
$$
The symbol is bounded and zero-free in the disk, with real coefficients and $R(0)=1$. Fix $s>1$ and a nonnegative, nonzero, smooth real function $\phi$ with compact support in $(0,1)$ and
$$
 \sup|\phi^{(k)}|\le C^{k+1}(k!)^s.                                  \tag{2}
$$
For instance take the product of two facing translates of the function $u\mapsto\exp(-u^{-1/(s-1)})$ for $u>0$, extended by zero to $u\le0$. For $u>0$ small, on the complex disk of radius $\epsilon u$ about $u$ its absolute value is at most $\exp(-c u^{-1/(s-1)})$ for small enough $\epsilon>0$. Cauchy's bound $k!(\epsilon u)^{-k}\exp(-c u^{-1/(s-1)})$ gives (2) by maximizing in $u$, and all derivatives vanish at the join. Leibniz's rule preserves the bound with an enlarged constant.

Define
$$
 B(z)=\frac{1}{1-z}\int_0^1\phi(t)e^{-t w(z)}\,dt
     =\sum_{n\ge0} b_n z^n.
$$
Then $B(0)>0$. On the unit circle away from 1, $B\overline S$ agrees with the boundary values of
$$
 \frac{1}{1-z}\int_0^1\phi(t)e^{(1-t)w(z)}\,dt,\qquad |z|>1.
$$
The latter is analytic outside the disk and vanishes at infinity. Each integral, on its own side of the circle, is $O_m(|w|^{-m})$ for large $|w|$ and every $m$, by integration by parts and the sign of $\Re w$. Both functions therefore extend continuously to the circle with value zero at 1. The nonnegative Fourier coefficients of $B\overline S$ vanish by the exterior expansion, so $B$ is orthogonal to $z^l S$ for $l\ge0$. Since $R=e S$ has real coefficients this says $\sum_{n\ge0}t_n b_{n+l}=0$.

Here are the coefficient bounds. With $\widehat\phi(\xi)=\int_0^1\phi(t)e^{-it\xi}\,dt$, (2) and integration by parts give
$$
 |\widehat\phi(\xi)|\le C\exp\big(|\Im\xi|-c|\xi|^{1/s}\big)
 \qquad(\xi\in\mathbb C)
$$
by choosing the order a sufficiently small constant times $|\xi|^{1/s}$, rounded down. Now
$$
 B(e^{i\theta})=(1-e^{i\theta})^{-1}\widehat\phi(\cot(\theta/2)).
$$
At small nonzero real $\theta$, use a complex disk about $\theta$ of radius $\eta|\theta|^{2-1/s}$. Throughout it $|\cot(\cdot/2)|\asymp|\theta|^{-1}$ and the imaginary part is $O(\eta|\theta|^{-1/s})$ by the derivative bound for cotangent. Take $\eta>0$ small. Cauchy's estimate for the $k$-th derivative of this boundary function gives
$$
 C k!\,\eta^{-k}|\theta|^{-1-k(2-1/s)}
              \exp(-c'|\theta|^{-1/s})
 \ \le\ C_1^{k+1}(k!)^{2s},
$$
the latter by maximizing as in (2). The derivatives tend to zero at the join, and away from it a fixed analytic neighborhood suffices. Integrating by parts in the Fourier integral and optimizing $k$ gives
$$
 |b_n|\le C_2\exp(-c_2 n^{1/(2s)}).
$$
In particular $b\in\ell^1$. Taking $s=1/(2\alpha)$ proves the claimed counterexamples.

## 3. The endpoint for general bounded coefficients

Assume now $R$ is zero-free with $R(0)=1$ and bounded coefficients. We first show
$$
 -\log|R(z)|\le \frac C{1-|z|}.                                      \tag{3}
$$
Let $u=-\log|R|$, harmonic and bounded below by $-\log(C_0/(1-|z|))$ for some $C_0\ge1$. Along any fixed radius put $r_k=1-2^{-k}$, $k\ge1$, and $s_k=1-2^{-k}/(k+2)^2$. Apply Harnack's inequality in the disk of radius $s_k$ to $u+\log(C_0/(1-s_k))$ between the points at $r_k,r_{k+1}$. On that radius the ratio bound is
$$
 \frac{s_k+r_{k+1}}{s_k+r_k}
 \frac{s_k-r_k}{s_k-r_{k+1}}
 \le 2\big(1+C(2^{-k}+k^{-2})\big).
$$
Thus the nonnegative parts of $2^{-k}u(r_k e^{i\theta})$ grow by at most the multiplicative factor $1+C(2^{-k}+k^{-2})$ plus $O((k+1)2^{-k})$. They remain uniformly bounded. The maximum principle between the radii proves (3).

Choose an integer $m$ so large that $G=R^{-1/m}$, using the analytic logarithm zero at 0, has coefficients
$$
 |[z^n]G|\le C_m e^{(c/4)\sqrt n}.
$$
Indeed (3) gives the bound $\exp(C/(m\delta))$ on $|z|=1-\delta$; take $\delta=\sqrt{C/(mn)}$ for large $n$ in Cauchy's estimate. Each $R^{j/m}$ with $0\le j\le m$ has polynomially bounded coefficients since $|R(z)|\ll (1-|z|)^{-1}$.

Write $U(\sigma)b$ for the sequence whose $l$-th entry is $\sum_{n\ge0}[z^n]U\,b_{n+l}$. For $1\le j\le m$,
$$
 R^{(j-1)/m}(\sigma)b=G(\sigma)\big(R^{j/m}(\sigma)b\big).
$$
This is ordinary convolution with absolutely convergent double sums: terms at total degree $N$ cost at most a polynomial in $N$ times $e^{(c/4)\sqrt N-c\sqrt N}$. Starting with $R(\sigma)b=0$ and descending in $j$ gives $b=0$, as asserted.
