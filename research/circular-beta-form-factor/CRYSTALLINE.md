# The limiting random fields at the crystalline peaks of the circular beta ensemble

Companion research draft to [the resonant form-factor theorem](PROOF.md) (abbreviated **FF**). Proposed proof, not externally reviewed.

## 1. Joint limit law

Take $z_j=e^{i\theta_j}$, $1\le j\le n$, with joint density proportional to $\prod_{i<j}|z_i-z_j|^\beta$, and define
$$
 \alpha=2/\beta,\quad p_k=\sum_{j=1}^n z_j^k,\qquad
 D_n=(-1)^{n-1}\prod_{j=1}^n z_j .
$$
For each positive integer $r$ with $4r^2<\beta$ put
$$
 A_r=\alpha r^2<1/2,\qquad
 d_r=\frac{\prod_{j=1}^r\Gamma(1+\alpha j)}
              {\prod_{j=1}^{r-1}\Gamma(1-\alpha j)}=\alpha r\sqrt{C_r},
$$
using the constant of FF. Use Fourier convention $\widehat M(k)=\int e^{-ikt}\,dM(t)$ for measures, and $dt/(2\pi)$ for functions. Consider the oscillating empirical measures
$$
 T_{n,r}=n^{A_r-1}\sum_{j=1}^n z_j^{rn}\delta_{-\theta_j},
 \qquad
 \widehat T_{n,r}(k)=n^{A_r-1}p_{rn+k}.
$$

Let $Z_j$ ($j\ge1$) be independent centered circular complex Gaussians with $\mathbb E |Z_j|^2=\alpha j$ and let $U$ be uniform on the unit circle independent of these. For $0<\rho<1$ define
$$
 M_{r,\rho}(t)=
 (1-\rho^2)^{-A_r}
 \exp\!\left(r\sum_{j\ge1}
 \frac{\rho^j}{j}(Z_je^{ijt}-\overline Z_j e^{-ijt})\right).
 \tag{1}
$$
Write $M_r$ for the limit of $M_{r,\rho}(t)\,dt/(2\pi)$ as $\rho\uparrow1$, an imaginary Gaussian multiplicative chaos, constructed below.

**Theorem.** Jointly for all $r$ as above,
$$
 \left((p_j)_{j\ge1},D_n,(T_{n,r})_r\right)
 \ \xrightarrow{\ \mathrm{law}\ }\
 \left((Z_j)_{j\ge1},U,(d_r U^r M_r)_r\right).\tag{2}
$$
The positive traces carry the product topology; the fields carry $H^{-s}(\mathbb T)$ for any $s>1/2$. If $T_{n,r}$ is projected to Fourier modes $|k|\le n/2$, convergence of that field holds in $H^{-s_r}$ for every $s_r>A_r$. In particular every fixed offset at every supercritical peak is included, with the **same** low-mode Gaussians and global phase. The central peak limit $d_r U^r\widehat M_r(0)$ is not Gaussian. No assertion of (2) at $4r^2=\beta$ is made.

### Context

The harmonic-fluid picture of [Haldane (1981)](https://doi.org/10.1103/PhysRevLett.47.1840) and the Calogero–Sutherland density correlations provide important antecedents. The amplitudes $d_r$ are exactly those of [Gangardt–Kamenev, (29)–(30)](https://arxiv.org/pdf/cond-mat/0102405#page=7) at coupling $\lambda=1/\alpha$, obtained there via replica continuation, with credit to Ha for rational coupling. See also [Shashi et al., (46)](https://arxiv.org/pdf/1010.2268#page=13) for the single-column computation of the first amplitude. We do not claim the amplitudes or the harmonic-fluid prediction. Results such as [Subcritical multiplicative chaos and the characteristic polynomial of the circular β ensemble](https://link.springer.com/article/10.1007/s00440-026-01501-0) concern chaos of the characteristic polynomial and counting function, not the high-harmonic empirical measures used here. The assertion here is convergence in law of the random empirical fields including their joint dependence with the low traces. The proof uses the finite-size asymptotic and uniform estimate of FF, not an interchange of an infinite-volume density expansion and a growing-window Fourier transform.

## 2. Fixed Laurent Jack polynomials and the Gaussian limit

Use the notation of FF §2. To avoid confusing a polynomial with its squared norm, denote the integral-form Jack polynomial by $\mathcal J_\lambda$, its squared infinite norm by $J(\lambda)$, and evaluation at all power sums equal to $u$ by $\mathcal J_\lambda[u]=\prod_{b\in\lambda}(u+c(b))$. The [Jiang–Matsumoto moment formula](https://arxiv.org/pdf/1102.4123#page=11) gives joint moment convergence of any fixed list $p_j$ for $j>0$ to the $Z_j$: in every fixed degree the circular inner product converges to the infinite one because $W_n(\lambda)\to1$ for each fixed $\lambda$. This implies convergence in law by Gaussian moment determinacy. Moreover $D_n$ tends jointly to $U$ independent of them: rotating all points by $\tau/n$ multiplies $D_n$ by $e^{i\tau}$ and the fixed traces by factors tending to one, so every subsequential limit is invariant under arbitrary phase rotations of the determinant alone.

Write $:P(Z,\bar Z):$ for Wick ordering, defined on monomials by the Taylor coefficients of
$$
 :\exp\!\sum_j(u_j Z_j+v_j\overline Z_j):
 =\exp\!\sum_j(u_j Z_j+v_j\overline Z_j-\alpha j u_jv_j)
$$
for finitely many formal variables. Wick-ordered products of analytic and conjugate monomials have inner product equal to the product of the two separate inner products, by multiplying two such exponentials, conjugating the second and taking expectations. Thus
$$
 Y_{\mu,\sigma}=
 \frac{:\mathcal J_\mu(Z)\mathcal J_\sigma(\bar Z):}
 {\sqrt{J(\mu)J(\sigma)}}
 \tag{3}
$$
form an orthonormal family indexed by pairs of partitions; here $Z$ and $\bar Z$ substitute for the power sums.

For any fixed pair $(\mu,\sigma)$ and large $n$ consider the decreasing integral signature
$$
 \nu=(\mu_1,\ldots,\mu_{\ell(\mu)},0,\ldots,0,
       -\sigma_{\ell(\sigma)},\ldots,-\sigma_1)
$$
of length $n$. Take any fixed integer $r\ge \sigma_1$ (use zero width for the empty partition), let $\lambda=(r^n)+\nu$, and set
$$
 Y_{n,\mu,\sigma}=
 \frac{(\prod_j z_j)^{-r}\mathcal J_\lambda(z)}
 {\sqrt{J(\lambda)W_n(\lambda)}}.\tag{4}
$$
We claim joint convergence of (4) to (3), for arbitrary finitely many fixed pairs, together with the fixed low modes and $D_n$ above. These are the usual Laurent Jack signatures; for general background see [Sergeev–Veselov](https://academic.oup.com/plms/article/111/1/63/2337578). We include the finite Gram argument.

For fixed $k=|\mu|-|\sigma|$ take all pairs $(\eta,\zeta)$ with this difference and $|\eta|\le T$ for a fixed $T\ge|\mu|$. First use a common shift $R\ge\max|\zeta|$ for this whole finite list. Order by increasing positive size $|\eta|$, and within a size by a linear extension of the componentwise dominance orders on $\eta,\zeta$, smaller first. This refines dominance of the signatures for large $n$: a dominated signature has smaller or equal sum of positive entries (the maximum of its prefix sums); when the sums are equal, the beginning and end partial sums give the two dominance comparisons. Thus the list contains every lower signature of each of its members. In particular triangularity and orthogonality of the ordinary Jacks identify the functions (4), at shift $R$, as the positive-leading Gram–Schmidt basis of the Laurent monomial orbit sums of the signatures in this order. The same normalized function for an individual signature results from any admissible smaller shift $r$: every dominated signature has last entry at least $-\sigma_1$, so the entire lower span is the same. Equivalently both choices give a unit vector in the orbit sum plus its lower span up to a positive leading coefficient, orthogonal to that lower span.

The orbit sums in this Gram procedure can be replaced by
$m_\eta(z)\overline{m_\zeta(z)}$ for ordinary monomial symmetric functions. Indeed the terms with disjoint nonzero supports give exactly the desired orbit sum; overlaps cancel some positive and negative size and therefore contribute only earlier terms. These products are fixed polynomials in positive power sums and their conjugates, independent of $n$ for all sufficiently large $n$. Their Gram matrices thus converge to those for $m_\eta(Z)m_\zeta(\bar Z)$, which are positive definite by polynomial independence. In the Gaussian Gram procedure the basis is exactly (3): ordinary Jack triangularity gives a positive leading coefficient and Wick contractions remove equal positive and negative weighted size, hence only lower terms are added. Orthogonality was checked above. Continuity of finite Gram–Schmidt now proves the claimed joint limit, including any finite collection of different $k$.

## 3. Projection at a peak

Fix $r$ with $A=A_r<1/2$ and $k\in\mathbb Z$, $m=rn+k>0$. For any fixed pair $(\mu,\sigma)$ with $|\mu|-|\sigma|=k$ and $\sigma_1\le r$, the partition $\lambda=(r^n)+\nu$ in (4) has the two diagrams of FF §4 exactly $\mu$ on the right and $\sigma$ in the reversed deficits. In the expansion of
$$
 X_{n,r,k}=n^{A-1}\overline{D_n}^{\,r}p_m
$$
the coefficient of $Y_{n,\mu,\sigma}$ is, by the Jack expansion of FF §2,
$$
 n^{A-1}(-1)^{r(n-1)}\alpha m
 \frac{\prod_{b\in\lambda,\ b\ne(1,1)}c(b)}
      {\sqrt{J(\lambda)}}\sqrt{W_n(\lambda)} .
$$
In the $n$-by-$r$ rectangle the noninitial contents in row one are positive and all other contents negative since $\alpha(r-1)<1$. Removing $|\sigma|$ boxes at the bottom therefore multiplies the rectangle sign by $(-1)^{|\sigma|}$, which is the sign of $\mathcal J_\sigma[-\alpha r]$. The added contents have product $\mathcal J_\mu[\alpha r]$. Consequently FF (11) gives the **signed** limiting coefficient
$$
 d_r\,
 \frac{\mathcal J_\mu[\alpha r]\mathcal J_\sigma[-\alpha r]}
 {\sqrt{J(\mu)J(\sigma)}}.\tag{5}
$$
This also covers a vanishing product. A wider $\sigma$ would have zero shifted evaluation.

The squared coefficients (5), summed over all pairs with size difference $k$, total
$$
 d_r^2\sum_{v\ge0} B_A(v)B_A(v+|k|),\qquad B_A(v)=(A)_v/v!,
 \tag{6}
$$
by FF (6). This is finite and is precisely the limiting second moment of $X_{n,r,k}$ by FF (1) and its Gauss summation. Project onto any increasing finite exhaustion of the pairs. For each fixed truncation the projection converges jointly in law by §2. Orthogonality and (6) imply the limsup in $n$ of the squared $L^2$ error tends to zero as the truncation grows: the projections account asymptotically for the whole norm. This proves joint convergence for all finite sets of $r,k$ and low modes and the determinant, with limits for $X_{n,r,k}$ given by the series of (5) times (3).

To identify the series, recall the formal identity
$$
 \sum_\eta\frac{\mathcal J_\eta[u]\mathcal J_\eta(Z)}
 {J(\eta)}x^{|\eta|}
 =\exp\!\left(\frac u\alpha\sum_{j\ge1} Z_j x^j/j\right),
$$
obtained by expanding the evaluation functional in the Jack and power-sum bases. Multiply this identity for $u=\alpha r,x=\rho e^{it}$ by its counterpart with $u=-\alpha r,x=\rho e^{-it}$ and $\bar Z$ in place of $Z$, then Wick order. The result is exactly (1): the Wick factor is $\exp(A\sum_{j\ge1}\rho^{2j}/j)=(1-\rho^2)^{-A}$. These expansions are valid in Gaussian $L^2$ for $\rho<1$ by (3) and FF (6), with sum of squared coefficients $(1-\rho^2)^{-2A}$; equivalently use the exponential generating function first with finitely many Gaussian coordinates and pass in $L^2$. Taking the $k$th Fourier coefficient selects precisely $|\mu|-|\sigma|=k$ and multiplies each coefficient by $\rho^{|\mu|+|\sigma|}$. By (6) the radial limit exists in $L^2$, and the limit of $X_{n,r,k}$ is $d_r\widehat M_r(k)$. Restoring $D_n^r$ proves the finite-dimensional version of (2).

## 4. Convergence of the random distributions

By the sum in (6) and FF §5,
$$
 \mathbb E|\widehat M_r(k)|^2\asymp_r (1+|k|)^{2A-1}
$$
with $\beta$ fixed. This proves radial convergence in $L^2(\Omega;H^{-s_r})$ for $s_r>A$, by domination, where we use weights $(1+|k|)^{-2s_r}$ in the squared norm. Moreover,
$$
 n^{2A-2}\mathbb E|p_{rn+k}|^2
 \le C_{\beta,r}(1+|k|)^{2A-1},\qquad |k|\le n/2.\tag{7}
$$
Indeed otherwise take a diverging ratio along $n\to\infty$ and pass to a convergent subsequence of $k/n$. If the limit is zero use FF (1), and otherwise FF (3) applies since every other integer multiple of $n$ stays at distance at least $n/2$. Thus the weighted Fourier tails within the band are uniformly small in mean square, proving the projected assertion.

For completeness we control the remaining frequencies, since the unprojected fields have atoms. Write
$$
 F_L(t)=\frac1L\left|\sum_{j=0}^{L-1}e^{ijt}\right|^2 .
$$
Partition the circle into $10n$ equal arcs and denote occupancies by $N_i$. For $L=\lfloor n/2\rfloor$, $n\ge4$, one has $F_L(t)\ge c n$ within one arc length of zero. Hence
$$
 cn\,\mathbb E\sum_i N_i^2
 \le\mathbb E\sum_{a,b}F_L(\theta_a-\theta_b)
 \le n^2+2\sum_{1\le j<L}\mathbb E |p_j|^2
 \le C_\beta n^2
$$
by FF (3). For an integer $B\ge n$, $F_{2B}(t)\le C B/(1+B^2\operatorname{dist}(t,2\pi\mathbb Z)^2)$. For points from cells of cyclic separation $h$ this is at most $C B/(1+h^2)$, increasing the absolute constant for $h\le1$. Using $2N_iN_j\le N_i^2+N_j^2$ and the Fourier coefficients of $F_{2B}$ gives
$$
 \sum_{|m|\le B}\mathbb E |p_m|^2
 \le 2\mathbb E\sum_{a,b}F_{2B}(\theta_a-\theta_b)
 \le C_\beta B n .
$$
For $s>1/2$, summing over dyadic blocks $|k|\asymp 2^q n$ outside $|k|\le n/2$ and taking $B$ a sufficiently large multiple depending on $r$ of $2^q n$ shows
$$
 n^{2A-2}\sum_{|k|> n/2}(1+|k|)^{-2s}
 \mathbb E|p_{rn+k}|^2\le C_{\beta,r,s}\,n^{2A-2s}=o(1).
$$
Together with finite-dimensional convergence this proves (2); truncation of the low-mode sequence in a bounded product metric is harmless.

## 5. The central limit is not Gaussian

Let $\gamma=2A\in(0,1)$. For unit complex numbers let $D_\rho(z,w)=|1-\rho^2 z\bar w|$. The Gaussian exponential formula in (1) gives
$$
 \mathbb E|\widehat M_{r,\rho}(0)|^4
 =\int\left(\frac{D_\rho(z_1,z_2)D_\rho(w_1,w_2)}
 {\prod_{i,j=1}^2 D_\rho(z_i,w_j)}\right)^\gamma
$$
with all four variables independently integrated against uniform probability on the circle. For $\rho\ge1/2$, $D_\rho(z,w)$ is comparable to $1-\rho^2+|z-w|$. Ptolemy's inequality on the four points, and the triangle inequality for the terms linear in $1-\rho^2$, bound the numerator by a constant times
$$
 D_\rho(z_1,w_1)D_\rho(z_2,w_2)
 + D_\rho(z_1,w_2)D_\rho(z_2,w_1).
$$
Thus the integrands are dominated by a constant times the sum of the two products of inverse chord lengths to exponent $\gamma$ on disjoint pairs, which is integrable. At $\rho=1$ Ptolemy holds with constant one, and $(a+b)^\gamma<a^\gamma+b^\gamma$ for $a,b>0$. Dominated convergence followed by Fatou along an almost surely convergent subsequence gives
$$
 \mathbb E|\widehat M_r(0)|^4
 <2\left(\int |z-w|^{-\gamma}\right)^2
 =2\big(\mathbb E|\widehat M_r(0)|^2\big)^2 .
$$
The final identity follows from the same Gaussian exponential formula with two points. A nondegenerate circular complex Gaussian has equality rather than strict inequality. Independent multiplication by $U^r$ makes the law circular without affecting absolute moments, so the central peak limit is non-Gaussian.
