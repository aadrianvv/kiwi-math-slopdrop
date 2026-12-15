# Sharp resonant form factors and the half-Sobolev central limit threshold for the circular beta ensemble

> **Verification campaign (2026-12):** VERIFIED (internal proof review, not peer review or formal verification) — [report](../../review/reports/r257.md)

## 1. Statements

On $[0,2\pi)^n$ take density proportional to $\prod_{i<j}|e^{i\theta_i}-e^{i\theta_j}|^\beta$ for fixed $\beta>0$. Write
$$
 p_m=\sum_{j=1}^n e^{im\theta_j},\qquad
 V_{m,n}=\mathbb E|p_m|^2,\qquad \alpha=2/\beta.
$$
Here $m$ is any positive integer, with no upper bound relative to $n$.

**Theorem 1.** For each integer $r\ge1$ with $4r^2\le\beta$, put
$$
 A_r=\alpha r^2,\qquad
 C_r=\left(\frac{\prod_{j=1}^r\Gamma(\alpha j)}
                    {\prod_{j=1}^{r-1}\Gamma(-\alpha j)}\right)^2 .
$$
If $m=rn+k$, $k=o(n)$ an integer of either sign, then for $A=A_r<1/2$,
$$
 V_{m,n}\sim
 (\alpha r)^2 C_r n^{2-2A}
 \frac{\Gamma(1-2A)\Gamma(|k|+A)}
      {\Gamma(A)\Gamma(1-A)\Gamma(|k|+1-A)} . \tag{1}
$$
At $A=1/2$ the formula is
$$
 V_{m,n}\sim
 \frac{(\alpha r)^2 C_r}{\pi}\,n\log\frac{n}{1+|k|} .\tag{2}
$$
Moreover, for every $\delta>0$,
$$
 V_{m,n}\le C_{\beta,\delta}\,m\quad
 \text{if } |m-rn|\ge\delta n\text{ for every positive integer }r\text{ with }4r^2\le\beta.
 \tag{3}
$$
Thus, in particular, $V_{m,n}\le C_\beta m$ for **all** $m,n$ if $0<\beta<4$. We do not assert a uniform plateau estimate of order $n$ for $m\gg n$ in (3).

**Theorem 2.** For $0<\beta<4$ and every real $f\in H^{1/2}(\mathbb T)$,
$$
 \sum_{j=1}^n f(\theta_j)-n\widehat f(0)
 \ \xrightarrow{\ \mathrm{law}\ }\
 N\!\left(0,\alpha\sum_{m\ne0}|m|\,|\widehat f(m)|^2\right)
 \tag{4}
$$
with convergence of variances, using $\widehat f(m)=\int_0^{2\pi} f(t)e^{-imt}\,dt/(2\pi)$. In contrast, a single real continuous $f\in H^{1/2}(\mathbb T)$ gives a non-tight sequence of centered statistics for every fixed $\beta\ge4$. This is convergence **in distribution**, not a positive theorem about exponential moments.

### Context and scope

These are extensions of the general-temperature variance and limit questions discussed at the end of [Jiang–Matsumoto, §3](https://arxiv.org/pdf/1102.4123#page=10), not a resolution of a Laplace-transform conjecture.

* The power-law peaks have a long history in the Calogero–Sutherland literature; see for instance [Izzo–Carneiro (1997)](https://arxiv.org/abs/cond-mat/9710043). The harmonic approximation in [Trunin–Huse, (9)–(11)](https://arxiv.org/pdf/2512.11054#page=3) predicts the strong-coupling peak powers and the critical logarithm. [Gangardt–Kamenev, equations (29)–(30)](https://arxiv.org/pdf/cond-mat/0102405#page=7) obtained the matching infinite-volume oscillatory amplitudes by replica continuation, with comparisons to Ha’s rational-coupling formulas; see also [Shashi et al., equation (46)](https://arxiv.org/pdf/1010.2268#page=13) for the one-column amplitude. With their coupling $\lambda=1/\alpha$, the gamma recursion gives $d_r(\lambda)^2=(\alpha r)^2 C_r$ in Gangardt–Kamenev's notation. We do not claim those amplitudes as new predictions. Our subject is the finite-$n$ probabilistic theorem for arbitrary real $\beta$, including exact moving-offset profiles.
* The classical values are not claimed as new. [Forrester–Shen, §3.3, especially (3.21)](https://arxiv.org/pdf/2505.09865#page=14) give the classical finite-size formulas, with $V_{m,n}=2\pi S_{n,\beta}(m)$. In particular at $\beta=4,r=1$, $C_1=\pi$, and (2) gives the known leading coefficient $1/4$ of $n\log(n/(1+|k|))$ from the digamma difference. [Jiang–Matsumoto, Proposition 2](https://arxiv.org/pdf/1102.4123#page=7) also gives the logarithmic order at $m=n$.
* We use the Jack moment formula of [Jiang–Matsumoto (JM), §§4–5](https://arxiv.org/pdf/1102.4123#page=11) and their fixed-polynomial CLT. For $\beta\le2$ a stronger exponential-moment result for $H^{1/2}$ tests is proved by [Gorbunov, Corollary 1.3](https://arxiv.org/pdf/2510.15172#page=3), who also discusses Lambert's $\beta=4$ obstruction for the Laplace limit. The new positive range in (4) is $2<\beta<4$. Neither failure of a Laplace-transform limit nor blowup of a variance alone implies non-tightness.

## 2. Two exact sums on partitions

Use partitions $\lambda\vdash m$ of length at most $n$, with column heights $h_j=\lambda'_j$. For a box $b=(i,j)$ set
$$
 c(b)=\alpha(j-1)-(i-1),\quad a(b)=\lambda_i-j,\quad l(b)=h_j-i.
$$
Write
$$
 J(\lambda)=\prod_{b\in\lambda}(\alpha a(b)+l(b)+1)(\alpha a(b)+l(b)+\alpha),\quad
 W_n(\lambda)=\prod_{(i,j)\in\lambda}
 \frac{n+(j-1)\alpha-(i-1)}{n+j\alpha-i},
$$
$$
 Q_n(\lambda)=\frac{\prod_{b\ne(1,1)}c(b)^2}{J(\lambda)}\,W_n(\lambda).
$$
In particular all weights are nonnegative. We use
$$
 \begin{split}
 V_{m,n}&=\alpha^2 m^2\sum_{\lambda} Q_n(\lambda),\\
 nm^2&=\alpha^2 m^2\sum_{\lambda} E_n(\lambda) Q_n(\lambda),\\
 E_n(\lambda)&=\sum_i\lambda_i^2+\alpha^{-1}\sum_j h_j(n-h_j).
 \end{split} \tag{5}
$$
The first formula is JM's Jack expansion, with the coefficient of the single power sum equal to the product of noninitial contents. To recall the normalization, the integral-form Jack functions have squared norm $J(\lambda)$ under $\langle p_\mu,p_\nu\rangle=\mathbf1_{\mu=\nu}\alpha^{\ell(\mu)}z_\mu$, $z_\mu=\prod j^{m_j(\mu)}m_j(\mu)!$ for multiplicities $m_j$. Their finite circular squared norms are $J(\lambda)W_n(\lambda)$ by JM Lemma 4.2. Their evaluation at $p_i=u$ for every $i$ is $\prod_b(u+c(b))$ by [Stanley's evaluation formula, Theorem 5.4](https://math.mit.edu/~rstan/pubs/pubfiles/73.pdf#page=18), extended polynomially from nonnegative integers. The coefficient of $u$ gives the asserted single power-sum coefficient. Expanding $p_m$, whose infinite norm squared is $\alpha m$, gives the first identity. For $\alpha\ge1$, $W_n\le1$, so already $V_{m,n}\le\alpha m$. Henceforth take $0<\alpha<1$ in the proof of Theorem 1.

For the second identity apply the positive circular Laplacian $-\sum_i w^{-1}\partial_{\theta_i}(w\partial_{\theta_i})$, where $w$ is the density. Its Dirichlet form on $p_m$ is $nm^2$. In $z_i=e^{i\theta_i}$ and $D_i=z_i\partial_{z_i}$ the operator on symmetric polynomials is
$$
 \sum_i D_i^2+\alpha^{-1}\sum_{i<j}\frac{z_i+z_j}{z_i-z_j}(D_i-D_j).
$$
This is triangular on monomial symmetric functions in dominance order. For a pair of exponents $u>v$ the drift contributes diagonal coefficient $u-v$ before the factor $\alpha^{-1}$, and the other monomials move the exponents inward, by expanding $(x+y)(x^{u-v}-y^{u-v})/(x-y)$. Hence the diagonal is $\sum_i\lambda_i^2+\alpha^{-1}\sum_{i<j}(\lambda_i-\lambda_j)=E_n(\lambda)$. As Jacks are triangular and orthogonal and the operator is self-adjoint, they diagonalize it. Integration by parts has no collision term since here $\beta>2$. This proves (5).

We also use the unrestricted sum
$$
 \sum_{\mu\vdash t}\frac{\prod_{b\in\mu}(u+c(b))^2}{J(\mu)}
 =\frac{(u^2/\alpha)_t}{t!}.\tag{6}
$$
Here $(x)_t$ denotes the rising factorial and the empty product is one. Indeed calculate the squared norm of evaluation at $p_i=u$ on degree $t$ first in the Jack basis, then in the power-sum basis: the generating function in the latter calculation is $\exp(\sum_{j\ge1}u^2 z^j/(\alpha j))$.

## 3. Uniform removal of high energy and many long columns

All bounds in this section are on contributions to $V_{m,n}/m$. Choose a small $\epsilon>0$ depending only on $\alpha$. Diagrams with $E_n\ge\epsilon nm$ contribute at most $1/\epsilon$ by the second identity of (5). For the remaining diagrams let $r$ be the number of columns with $h_j>n/2$, and $t$ the number of boxes in the other columns. Then
$$
 m\le\epsilon n^2,\qquad t\le 2\alpha\epsilon m,\qquad
 1\le r\le 2m/n\le 2\epsilon n,\qquad m\le 2rn,\quad t\le4\epsilon nr. \tag{7}
$$
Indeed $\sum_i\lambda_i^2\ge m^2/n$ and $\sum_j h_j(n-h_j)\ge nt/2$, and $m-t\le rn$. We may assume $\epsilon<1/16$.

We first bound all terms for which $A=\alpha r^2\ge2$. Throughout this step constants $C$ may change and depend only on $\alpha$, not on $\epsilon,r,m,n$. Denote the summand on the left of (6) by $P_u(\mu)$. The short columns form a partition $\mu$ with the same hooks as they have in $\lambda$ and their contents shifted by $\alpha r$. Their contribution to $Q_n$ is therefore $P_{\alpha r}(\mu)$ times their $W_n$ factors, the latter bounded by $\exp(Ct/n)\le C^r$ since $i\le n/2$. Given the long-column heights, $t$ is fixed. Summing over unrestricted $\mu$ gives an upper bound $C^r(A)_t/t!$ for this part.

For a long column of height $h$, its $W_n$ factor satisfies
$$
 W_{n,j}(h)\le C\left(\frac n{1+n-h}\right)^{1-\alpha},\qquad
 \sum_{n/2<h\le n}W_{n,j}(h)\le Cn. \tag{8}
$$
This follows by monotonicity in $j$, writing the $j=1$ product as
$\Gamma(n+1)\Gamma(n-h+\alpha)/(\Gamma(n+\alpha)\Gamma(n-h+1))$. Dropping all arms in the hook product gives a lower bound $h!(\alpha)_h$ in each long column. The absolute content product there, with the initial box omitted, is $\Gamma(h)$ for $j=1$ and at most $\Gamma(1+a_j)\Gamma(h-a_j)/\pi$ for $j>1$, by reflection, where $a_j=\alpha(j-1)\le h/2$. This includes the case of a zero content. Uniformly $\Gamma(1+a_j)\le C(Cj)^{a_j}$ and $\Gamma(h-a_j)/\Gamma(h)\le(C/h)^{a_j}$ by Stirling's formula or the digamma estimate on $[h/2,h]$. Thus the long columns' squared content product divided by their hook product is at most
$$
 C^r n^{-r(1+\alpha)}(Cr/n)^{\alpha r(r-1)}. \tag{9}
$$

For $A\ge2$,
$$
 \frac{(A)_t}{t!}\le C^A(1+t/A)^{A-1}
 \le C^A(\epsilon n/r)^{A-1}.
$$
For the first inequality, bound the first $\min(t,\lceil A\rceil)$ factors by the corresponding product for integer $\lceil A\rceil$, at most $4^{\lceil A\rceil}$, then use $\log(1+(A-1)/j)\le(A-1)/j$. The second inequality is (7), including $\epsilon n/r\ge1/2$. Combining these bounds, summing (8) independently over each long height after bounding $t$, and using $m\le 2rn$, the contribution for each such $r$ is at most
$$
 m\,C^{r^2} n^{-r(1+\alpha)}(r/n)^{\alpha r(r-1)} n^r(\epsilon n/r)^{A-1}
 \le C_1^{r^2}\epsilon^{A-1}r^{2-\alpha r}.
$$
Here the exponent of $n$ is $1-r(1+\alpha)-\alpha r(r-1)+r+A-1=0$. Taking $\epsilon$ small enough makes this summable in $r$, uniformly in $m,n$. Only the finitely many fixed positive integers $r$ with $\alpha r^2<2$ remain. This removal step is important when $m/n$ may tend to infinity.

## 4. The two partitions at a rectangle

Fix $r\ge1$, $A=\alpha r^2$, and $m=rn+k$. Consider diagrams with $r$ long columns, $m\le2rn$. Define
$$
 \delta_j=n-h_j\quad(1\le j\le r),\qquad
 L=\sum_{j=1}^r\delta_j,\qquad t=L+k .
$$
Let $\sigma$ have column heights $\delta_r,\ldots,\delta_1$ (zeros allowed) and $\mu$ be the partition to the right of the long columns, of size $t$. We claim
$$
 Q_n(\lambda)\le C_{\alpha,r}\,n^{-2A} P_{-\alpha r}(\sigma)P_{\alpha r}(\mu). \tag{10}
$$
Moreover if $2A\le1$ and $L+t\le n/4$,
$$
 Q_n(\lambda)=C_r n^{-2A} P_{-\alpha r}(\sigma)P_{\alpha r}(\mu)
 \left(1+O_{\alpha,r}((L+t+1)/n)\right). \tag{11}
$$
In this last range every pair of partitions of sizes $L,t$ with $\sigma$ of width at most $r$ occurs. This width restriction costs nothing in (6) because $P_{-\alpha r}(\sigma)=0$ for a wider diagram by the box $(1,r+1)$.

We prove the claims for large $n$ depending on $\alpha,r$; (10) for any smaller $n$ can be absorbed in its constant since $m\le2rn$, $P_{-\alpha r}(\sigma)>0$ for width at most $r$, and zeros of $P_{\alpha r}(\mu)$ force $Q_n=0$. If some $a_j=\alpha(j-1)$, $2\le j\le r$, is an integer then for large $n$ that long column contains a zero content; this cannot occur for $2A\le1$. Otherwise write $b_1=1$ and $b_j=\Gamma(-a_j)$ for $j>1$. For the full rectangle $R=(r^n)$ one gets
$$
 Q_n(R)=
 \left(\prod_{j=1}^r\frac{\Gamma(n-a_j)\Gamma(\alpha j)}
                              {\Gamma(n+\alpha j)b_j}\right)^2
 = C_r n^{-2A}(1+O_{\alpha,r}(1/n)). \tag{12}
$$
Here the definition of $C_r$ is extended by the same gamma product when the denominators are finite. Indeed the squared numerator from column $j$ is $(\Gamma(n-a_j)/b_j)^2$, $J(R)=\prod_j(1+a_j)_n(\alpha j)_n$, and $W_n(R)=\prod_j(1+a_j)_n/(\alpha j)_n$.

For a diagram $H$ of just the $r$ long columns, one has
$$
 \begin{split}
 K_d(D)&=\prod_{z\in\{1,\alpha\}}
 \frac{\Gamma(D+z+\alpha d)}{\Gamma(D+z+\alpha(d-1))},\\
 J(H)&=\prod_{j=1}^r\prod_{z\in\{1,\alpha\}}
 \frac{\Gamma(h_j+z+\alpha(r-j))}{\Gamma(z)}
 \ \prod_{1\le j<p\le r}K_{p-j}(h_j-h_p)^{-1}.
 \end{split}\tag{13}
$$
Group the rows $h_{p+1}<i\le h_p$ in each column $j\le p$, where the arm is $p-j$ and $h_{r+1}=0$, and telescope the gamma quotients. The formula also holds for arbitrary nonincreasing nonnegative heights, including all zeros.

In $Q_n(H)/Q_n(R)$ the $W_n$ ratio is $\prod_j(\alpha j)_{\delta_j}/(1+a_j)_{\delta_j}$, and the last product of (13) in the inverse hook ratio gives
$\prod_{j<p}K_{p-j}(\delta_p-\delta_j)/K_{p-j}(0)$.
Their product is exactly $P_{-\alpha r}(\sigma)$: use (13) for the reversed deficits relative to the zero diagram, with squared shifted content numerator $\prod_j(\alpha j)_{\delta_j}^2$. What remains of the ratio is
$$
 \prod_{j=1}^r
 \left[
 \frac{\Gamma(h_j-a_j)^2}{\Gamma(n-a_j)^2}
 \prod_{z\in\{1,\alpha\}}\frac{\Gamma(n+z+\alpha(r-j))}
                                  {\Gamma(h_j+z+\alpha(r-j))}
 \right],
$$
whose logarithm is $O_{\alpha,r}(L/n)$, since differences of digammas with fixed shifts are $O_{\alpha,r}(1/n)$ for arguments between $n/2$ and $n$.

Finally restore the short columns. Their own factor is $P_{\alpha r}(\mu)$ times a number in $[1,\exp(C_\alpha t/n)]$. The increase in old hooks can only reduce $Q_n$. For $L+t\le n/4$ the affected old boxes lie in rows $i\le t$, have legs at least $n-L-t$, and have arm increments $\mu_i$. Thus the change in the logarithm of the old hook product is $O_{\alpha,r}(t/n)$. This proves (10) and (11).

## 5. Evaluation and uniformity

Write $B_A(v)=(A)_v/v!\asymp_A(1+v)^{A-1}$. By (6) and (10), the remaining contribution for each fixed $r$ to $V_{m,n}/m$ is bounded by
$$
 C_{\alpha,r}\,n^{1-2A}
 \sum_{\substack{0\le L\le rn\\0\le L+k\le2rn}}
 B_A(L)B_A(L+k).\tag{14}
$$
For $A>1/2$ this is bounded by Cauchy–Schwarz, since the sum of squares up to $2rn$ is $O_{\alpha,r}(n^{2A-1})$. For $A\le1/2$ and $|k|\ge\delta n$ the larger argument gives a factor at most $C_{\alpha,r,\delta}n^{A-1}$, and the smaller sums to $O_{\alpha,r}(n^A)$. Together with §3 this proves (3).

Now take $A\le1/2$ and $k=o(n)$. All diagrams with other numbers of long columns contribute $O_{\alpha,r}(n)$ to $V_{m,n}$ by the bounds already proved. Fix $0<\xi<1/8$. Use (11) on **all** pairs with $L+t\le\xi n$, without imposing any energy cutoff. The remaining diagrams with $r$ long columns and $L+t>\xi n$ contribute $O_{\alpha,r,\xi}(n)$ by (14) restricted to these indices, since both arguments are then of order $n$ for large $n$. The near-rectangle pairs give
$$
 \alpha^2m^2 C_r n^{-2A}
 \left(1+O_{\alpha,r}(\xi+1/n)\right)
 \sum_{2v+|k|\le\xi n,\ v\ge0} B_A(v)B_A(v+|k|),
$$
where $v=\min(L,t)$. If $A<1/2$, extending the sum to infinity costs $O_{\alpha,r,\xi}(n^{2A-1})$. Gauss's summation at one gives, for $d=|k|$,
$$
 \sum_{v\ge0} B_A(v)B_A(v+d)
 =B_A(d)\,{}_2F_1(A,A+d;1+d;1)
 =\frac{\Gamma(1-2A)\Gamma(d+A)}
 {\Gamma(A)\Gamma(1-A)\Gamma(d+1-A)}
 \asymp_A(1+d)^{2A-1}.
$$
Thus the error is relatively negligible even for moving offsets $d=o(n)$. At $A=1/2$, the truncated sum is $\pi^{-1}\log(n/(1+d))+O_\xi(1)$: the terms $v\le d$ sum to $O(1)$, and for $v>d$ the summand differs from $1/(\pi v)$ by $O((1+d)/v^2)$ by Stirling's formula. In both cases the main term dominates $n$. Letting $n$ tend to infinity first and then $\xi$ to zero proves (1) and (2).

## 6. The half-Sobolev threshold

By rotation invariance the $p_m$ for distinct nonzero signed frequencies are orthogonal in complex $L^2$, with $p_{-m}=\overline{p_m}$. Each point has uniform marginal, so $L^2$ Fourier expansions can be used at every fixed $n$. For $\beta<4$, (3) bounds the centered statistic's variance by $C_\beta\sum |m|\,|\widehat f(m)|^2$. For trigonometric polynomials the limit and variance convergence are JM's fixed-mode trace theorem (or its moment formula). Applying the bound to the Fourier tail proves (4) and its variance assertion.

We next prove for each fixed $\beta\ge4$, all sufficiently large $n$, and $X_n=\Re p_n$ that
$$
 \mathbb P\bigl(|X_n|\ge c_\beta \sqrt{V_{n,n}}\bigr)\ge c_\beta>0. \tag{15}
$$
When $\beta>4$, use the elementary symmetric function $e_n$, a scalar multiple of the one-column Jack, here of modulus one. In the infinite scalar product its squared norm is $(\alpha)_n/n!$ and its inner product with $p_n$ is $(-1)^{n-1}\alpha$, by the generating function $\sum e_j t^j=\exp(\sum_{k\ge1}(-1)^{k-1}p_k t^k/k)$. Since the Jack coefficient is unchanged in $n$ variables, we have
$$
 \mathbb E|p_n|\ \ge\ |\mathbb E p_n\overline{e_n}|
 =\frac{\alpha n!}{(\alpha)_n}
 \asymp_\beta n^{1-\alpha}\asymp_\beta\sqrt{V_{n,n}}
$$
by (1). By rotation, $\mathbb E|X_n|=(2/\pi)\mathbb E|p_n|$ and $\mathbb E X_n^2=V_{n,n}/2$. Cauchy–Schwarz gives (15).

At $\beta=4$ we give the fourth moment argument explicitly. With $I_j(u)=\int_0^{2\pi} e^{u\cos t}e^{ijt}\,dt/(2\pi)$,
$$
 \mathbb E e^{u X_n}
 = I_0(u)^{n\bmod 2}
 \prod_{\substack{p\in 1/2+\mathbb Z\\0<p<n/2}}
 \left[I_0(u)^2+\frac{(n-2p)^2}{4p(n-p)}I_1(u)^2\right]. \tag{16}
$$
Indeed a determinant with rows $a=-n+1/2,\ldots,n-1/2$ and paired columns $e^{ia\theta_j}, a e^{ia\theta_j}$ is the circular density up to a constant. Shifting the powers back to $0,\ldots,2n-1$ and subtracting the shift in each derivative column gives the confluent Vandermonde $\prod_{j<k}(z_k-z_j)^4$ times $\prod_j z_j^{-2n+2}$, as needed. Expanding the determinant and integrating its column pairs against $e^{u\cos(n\theta)}d\theta/(2\pi)$ gives $n!$ times the Pfaffian of the antisymmetric matrix
$$
 (b-a)\int_0^{2\pi}e^{i(a+b)t} e^{u\cos(nt)}\,dt/(2\pi).
$$
Only $a+b=0,\pm n$ can contribute. In the order $p,n-p,-p,-(n-p)$ each block has Pfaffian $-(n-2p)^2 I_1(u)^2-4p(n-p)I_0(u)^2$. For odd $n$ there is also the pair $n/2,-n/2$. Dividing by the value at zero gives (16).

The displayed weights multiplying $I_1^2$ sum to $O(n\log(2n))$. Since $I_0$ is even with constant term one and $I_1$ is odd, each factor's quadratic and fourth coefficients are bounded by a constant times one plus its weight. Hence $\mathbb E X_n^4=O((n\log(2n))^2)$. By (2), $\mathbb E X_n^2\sim n\log n/8$, so Paley–Zygmund on $X_n^2$ gives (15) also at the endpoint.

Finally choose $N_1=2$, $N_{j+1}=N_j^4$, and the single real test function
$$
 f(t)=\sum_{j=1}^\infty \frac{\cos(N_j t)}{j\sqrt{N_j}}.
$$
The series converges uniformly and $\sum |m|\,|\widehat f(m)|^2=\frac12\sum j^{-2}<\infty$. At sample sizes $n=N_j$ the current mode has absolute value at least $c_\beta\sqrt{V_{n,n}/n}/j$ with probability at least $c_\beta$ by (15); this threshold tends to infinity by (1) or (2). All earlier frequencies are less than $n/2$ and by (3) and orthogonality their combined variance stays bounded uniformly in $j$. All later frequencies contribute in absolute value at most $n\sum_{\ell>j}1/(\ell\sqrt{N_\ell})=o(1)$ deterministically. By Chebyshev, with probability bounded away from zero the whole statistic exceeds half the diverging threshold in absolute value. This proves non-tightness and completes Theorem 2.
