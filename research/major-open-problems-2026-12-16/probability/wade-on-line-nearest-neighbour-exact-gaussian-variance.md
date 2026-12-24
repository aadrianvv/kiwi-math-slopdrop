# Exact variance constants in the Gaussian phases of the online nearest-neighbour graph

[Wade 2009, equations (1)–(2) and Conjectures 2.1–2.2](https://arxiv.org/pdf/math/0702414#page=5) asks for Gaussian limits with deterministic variance normalization through the threshold \(\alpha=d/2\), for the on-line nearest-neighbour graph. For \(\alpha<d/4\), Penrose already had variance limits and the CLT. [Trauthwein, Ann. Appl. Probab. 2025, Theorem 5.3](https://arxiv.org/pdf/2212.03782#page=16) proves quantitative Gaussian approximation for \(0<\alpha\le d/2\) in the Poisson model after normalization by the *actual* standard deviation, and the sharp variance orders. Here we give the precise leading variance coefficients, and transfer to the fixed-count Gaussian limit with its correct coefficient. In particular the logarithmic variance coefficient at the endpoint is a genuine limit. This complements the distinct non-Gaussian question above the threshold.

Let \(S_n\) be the total of \(\alpha\)-powers of nearest-predecessor distances for \(n\) independent uniformly distributed points in the unit cube in \(\mathbb R^d\), arriving in order. Let \(N_n\) be an independent Poisson variable of mean \(n\), and set \(p=\alpha/d\in(0,1/2]\), \(\kappa_d=|B^d|\), \(\gamma_q=\Gamma(1+q)\kappa_d^{-q}\). Use a space-time Poisson process of unit intensity on \(\mathbb R^d\times[0,1]\), and let \(R_u(x)\) be the Euclidean distance from \(x\) to its points of time less than \(u\). For \(0<u<1\) set
\[
  k_u(z)=
  \mathbb E\big[R_u(0)^\alpha\min(R_1(z),|z|)^\alpha\big]
  -\gamma_p^2 u^{-p},\qquad
  A(p)=\gamma_{2p}+2\int_0^1\int_{\mathbb R^d}k_u(z)\,dz\,du .             \tag{1}
\]
The covariance integral is absolutely convergent. For \(0<p<1/2\),
\[
 \frac{\operatorname{Var}S_{N_n}}{n^{1-2p}}\longrightarrow
     V_{\rm P}=\frac{A(p)}{1-2p},\qquad
 \frac{\operatorname{Var}S_n}{n^{1-2p}}\longrightarrow
     V_{\rm B}=\frac{A(p)}{1-2p}-\gamma_p^2>0.                           \tag{2}
\]
At \(p=1/2\), both variances divided by \(\log n\) converge to \(A(1/2)>0\). Centering by the appropriate expectation and scaling by \(n^{1/2-p}\), or by \(\sqrt{\log n}\) at \(p=1/2\), gives a normal limit with the variance just stated.

## 1. Two-time Palm formula and a uniform integrable bound

Write \(K=[0,1]^d\), \(D=\sqrt d\). Realize \(S_{N_n}\) by a Poisson process on \(K\times[0,n]\) of unit intensity, ordering by the time marks. For this section cap all distances by \(D\), including assigning distance \(D\) to the first point. The sum then changes by \(D^\alpha\mathbf1_{\{N_n\ge1\}}\) compared with \(S_{N_n}\); the bounded change does not affect a divergent leading variance or the limiting normalization. Denote the truncated nearest distance at \(x\) to background points of time less than \(s\) by \(R_s^K(x)\).

The diagonal term in the variance is \(\int_0^n\int_K\mathbb E[R_t^K(x)^{2\alpha}]\,dx\,dt\). For two marks \((x,s),(y,t)\), \(0<s<t\), the off-diagonal term has integrand
\[
  K_{s,t}(x,y)=
 \mathbb E[(R_s^K(x))^\alpha\min(R_t^K(y),|x-y|)^\alpha]
   -\mathbb E(R_s^K(x))^\alpha\mathbb E(R_t^K(y))^\alpha .
\]
This follows from the one- and two-point Mecke formulas: inserting the earlier point shortens the later distance, while the later point does not change the earlier distance. Integrate \(K_{s,t}\) over \(K^2,0<s<t<n\) and multiply by two.

Use the survival integral for these moments. For \(a,b\in(0,D)\), write \(V_a=|B(x,a)\cap K|\), \(V_b=|B(y,b)\cap K|\), and \(O=|B(x,a)\cap B(y,b)\cap K|\). After extracting \(\alpha^2 a^{\alpha-1}b^{\alpha-1}\), the covariance integrand is negative, equal to \(-e^{-sV_a-tV_b}\), if \(b\ge |x-y|\), and is positive or zero, equal to \(e^{-sV_a-tV_b}(e^{sO}-1)\), if \(b<|x-y|\). In the second case the two old-time empty balls share intensity \(s\) on their overlap. By \(O\le\min(V_a,V_b)\), there are constants depending only on the dimension such that the two absolute terms are bounded separately by
\[
 \mathbf1_{\{|x-y|\le b\}} e^{-c(sa^d+tb^d)},\qquad
 C s b^d\, \mathbf1_{\{|x-y|\le a+b\}}e^{-c(sa^d+tb^d)}.                 \tag{3}
\]
For the second bound use \(e^{sO}-1\le sOe^{sO}\) and \(sO\le(sV_a+tV_b)/2\); the cube exposes volume at least \(c a^d\), or \(c b^d\), up to diameter, at every center. (The first term needs no overlap estimate.)

Set \(s=ut,\ y=x+z/t^{1/d},\ a=a'/t^{1/d},\ b=b'/t^{1/d}\). At each fixed \(u>0,x\in\operatorname{int}K,z,a',b'\), the involved balls are eventually whole balls and the rescaled covariance has the Euclidean integrand defining \(k_u\). The domination in (3) after rescaling, with the factor \(a'^{\alpha-1}b'^{\alpha-1}\), is integrable over \(u,z,a',b'\). Integrating the two \(z\)-balls gives factors at most \(C b'^d\) and \(C(a'^d+b'^d)\), respectively. The remaining integrals over \(a',b'\) are bounded by \(C u^{-p}\) in both cases (for the positive term the factor \(u\) cancels the extra \(u^{-1}\) from \(a'^d\)); this is integrable at zero since \(p<1\). This proves the claimed absolute convergence and the exact boundary-uniform passage to the integral. The diagonal similarly satisfies \(t^{2p}\int_K\mathbb E(R_t^K(x))^{2\alpha}dx\to\gamma_{2p}\), by the single-ball survival formula. Thus the integrand in later time \(t\), after multiplication by \(t^{2p}\), tends to \(A(p)\). Integrating \(t\) from \(1\) to \(n\) gives the coefficient in (2), and \(\log n\) when \(p=1/2\); \(t\le1\) contributes \(O(1)\). Trauthwein's positive sharp variance orders prove \(A(p)>0\) (scale the test body in their spatial model by \(n^{1/d}\), then scale distances back by \(n^{-1/d}\)). The same theorem now gives the deterministic-normalized Poisson CLT.

## 2. Fixed count and the Poisson count correction

Couple the Poisson count independently of the entire i.i.d. arrival sequence. Write \(\mu_n=\mathbb ES_n\) and \(a_n=n^{1/2-p}\) for \(p<1/2\). The scaled variance of the centered recent-arrival sum is negligible in a window \(k\le \sqrt n\log n\) around time \(n\):
\[
 \sup_{|j-n|\le\sqrt n\log n}
 \|(S_j-S_n)-(\mu_j-\mu_n)\|_2=o(a_n).                    \tag{4}
\]
Here is a direct proof. Clip the involved lengths at \(R=(B\log n/n)^{1/d}\) with a large fixed \(B\). The \(L^2\) norm of the raw clipping loss is negligible to any prescribed polynomial order: it is bounded by \(C k\), and its mean by \(Ck n^{-p}e^{-c nR^d}\) via the same one-ball survival bound. Changing one input coordinate costs at most \(C R^\alpha\) in the clipped block by the deterministic cone argument of [the supercritical note, §1](wade-on-line-nearest-neighbour-nongaussian-full-supercritical.md). For a prefix input (before this block), any change further requires that at least one of the block's \(k\) points lie within radius \(R\) of the deleted or inserted point; otherwise all clipped weights in the block are identical. Its probability is \(O(kR^d)\) by the union bound. The \(k\) coordinates in the block can be charged without this factor. Hence Efron–Stein bounds the block variance by
\[
  C (k+n k R^d) R^{2\alpha}
  =O\big(k n^{-2p}(\log n)^{1+2p}\big)=o(a_n^2)
\]
uniformly on the window. This also applies to the reversed difference \(j<n\) using its earlier endpoint as prefix. This proves (4).

The same elementary one-ball formula in the fixed-size model gives \(\mu_{j}-\mu_{j-1}=\mathbb E r_j^\alpha\sim\gamma_p j^{-p}\). Indeed condition on \(X_j=x\), rescale the radius by \(j^{-1/d}\), use the exact binomial void probability in an interior ball, and use the cube-volume lower bound for dominated convergence. This convergence is uniform for all indices in the moving window since its left endpoint tends to infinity. Therefore
\[
 \mu_{N_n}-\mu_n=\gamma_p n^{-p}(N_n-n)+o_{L^2}(a_n).
\]
Outside the window the Poisson tail is \(e^{-c(\log n)^2}\), and the deterministic linear bound for \(S_j,\mu_j\) plus Poisson count moments makes the excluded \(L^2\) contributions negligible. Mixing (4) at the independent count and taking out its deterministic centering gives
\[
 S_{N_n}-\mathbb ES_{N_n}
  = (S_n-\mu_n)+\gamma_p n^{-p}(N_n-n)+o_{L^2}(a_n).        \tag{5}
\]
The two displayed terms on the right are independent. Their variances add, so (2) follows from the Poisson coefficient; the error's covariance is negligible because the Poisson variance is \(O(a_n^2)\), and hence by (5) so is the variance of the sum of the two independent terms. The Poisson count CLT and division of characteristic functions by its nonvanishing Gaussian limiting characteristic function give the binomial CLT with variance \(V_{\rm B}\).

For strict positivity of \(V_{\rm B}\), the guarded order switches of [the left-tail companion, §§1–2](wade-on-line-nearest-neighbour-sharp-left-tail.md) give variance at least \(c n^{1-2p}\). Specifically expose the unordered locations in two half-blocks of size \(\lfloor n/2\rfloor\), and reserve the independent order coins of the \(c n\) expected good guarded cells in the second block. Conditional on their unordered marks and all other data, these are independent fair coins, with effect at least \(c n^{-p}\) each, no other score affected, and hence conditional variance at least \(c n^{-2p}\) times their number. The guards and preceding empty slots make this argument valid for every \(\alpha>0\), independent of how tail limits are considered. If \(n\) is odd its final point sees the same set after the switches. Taking expectation proves positivity.

At \(p=1/2\) a simpler \(L^2\) comparison suffices. For \(N_n\in[n/2,2n]\), conditional on \(N_n\), Minkowski and \(\|r_j^\alpha\|_2\le C n^{-p}\) for the changed arrivals give \(\|S_{N_n}-S_n\|_2=O(1)\) after averaging \(|N_n-n|^2\). The complementary event has exponentially small probability with negligible moment cost. Centering also costs \(O(1)\), so the Poisson variance equivalent and limiting normal law transfer without a surviving count correction after division by \(\sqrt{\log n}\). This proves the literal critical conjecture as well as (2).