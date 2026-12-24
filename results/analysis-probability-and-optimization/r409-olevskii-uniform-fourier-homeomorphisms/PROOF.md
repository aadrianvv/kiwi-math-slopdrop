# Homeomorphisms preserving uniform convergence of Fourier series

> **Verification campaign (2026-12):** VERIFIED (internal review) — [report](../../../review/reports/r409.md). This is not peer review or formal verification.

Research draft. Proposed proof, not externally reviewed.

Write $\mathbb T=\mathbb R/(2\pi\mathbb Z)$, $dm(t)=dt/(2\pi)$, and
$$
S_nf(t)=\sum_{|k|\le n}\widehat f(k)e^{ikt},\qquad
D_n(t)=\sum_{|k|\le n} e^{ikt}.
$$
Let $U=U(\mathbb T)$ be the space of continuous functions whose **symmetric** Fourier sums converge uniformly, with norm $\|f\|_U=\sup_n\|S_nf\|_\infty$.

**Theorem.** For a homeomorphism $\phi$ of the circle, the following are equivalent:

1. $f\circ\phi\in U$ for every $f\in U$.
2. $\sup_n\|S_n(f\circ\phi)\|_\infty<\infty$ for every $f\in U$.
3. $\phi(t)=t+b$ or $\phi(t)=-t+b$ modulo $2\pi$.

Thus even mere boundedness of the transformed sums, with the bound allowed to depend on the input, suffices. No smoothness or absolute continuity is assumed in either direction.

**Question and background.** [A. M. Olevskiĭ, *Modifications of functions and Fourier series*, Russian Math. Surveys 40:3 (1985), 181–224, p.218, item 2](https://www.mathnet.ru/links/34fd23744b0aa966c85e0e75a4b9fe9e/rm2650_eng.pdf#page=38) ([journal record](https://www.mathnet.ru/eng/rm2650), Russian p.189) asks for the analogue on $U$ of the Beurling–Helson theorem for absolute convergence. The survey credits the analytic case to [L. Alpár, Studia Sci. Math. Hungar. 9 (1974), 267–275](https://real-j.mtak.hu/5460/1/StudScientMath_09.pdf#page=273) and notes the singular case by interpolation. For nonlinear piecewise linear maps [V. Lebedev (2012)](https://arxiv.org/abs/1203.6703) obtains the stronger quantitative obstruction $\|e^{in\phi}\|_U\asymp\log n$. Bounded action **from the Wiener algebra to $U$** is a different question and is possible for nonlinear maps. Also different is choosing the change of variable separately for each input.

The main step is that a transformed Dirichlet kernel with genuinely nonaffine phase cannot have bounded $U^*$ norm. We use Vinogradov's weak-type estimate locally on many disjoint annuli. Centers outside an enlarged annulus can contribute only a summable superposition of characters with slowly varying amplitudes there. A Cesàro fourth-moment argument makes all such contributions negligible in a phase test.

## 1. Preliminary reductions, including nonsmooth inverses

The space $U$ is Banach: a Cauchy sequence converges uniformly, all its sums pass to the limit for fixed cutoff, and the uniform Cauchy bound in the indicated norm then gives convergence in that norm and uniform convergence of the limiting Fourier series. Rotations and reflection commute with symmetric summation up to the same change of variable. Thus $3\Rightarrow1\Rightarrow2$, and for the converse we can suppose $\phi$ increasing with increasing lift of degree one. Write $\psi=\phi^{-1}$ and use lifted coordinates on small arcs.

Under 2, uniform boundedness applied to the bounded maps $S_n C_\phi:U\to C(\mathbb T)$, $C_\phi f=f\circ\phi$, gives a constant $M\ge1$ such that
$$
\|S_n(f\circ\phi)\|_\infty\le M\|f\|_U
\quad(n\ge0). \tag{1}
$$

First $\psi$ is absolutely continuous. Here are the precise interpolation facts used, both stated as [D. M. Oberlin, *Divergence of Fourier series*, Canad. Math. Bull. 26 (1983), 328–330, Theorems 2 and 3](https://doi.org/10.4153/CMB-1983-053-6) ([text, p.328](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/29E75C772EC1A72F3AC76EDEEF7FFD34/S000843950006375Xa.pdf#page=1)):

* On a compact null set every continuous function extends to a member of $U$.
* On a closed set of positive measure there is a continuous function such that no bounded extension has bounded Fourier sums at a certain point of the set.

If a Borel null set had inverse image of positive measure under $\phi$, take a compact positive-measure subset $K$ of that inverse image, inside a coordinate arc. Transport the function from the second fact on $K$ to $\phi(K)$, extend it there by the first fact, then compose the extension with $\phi$. This contradicts 2. Consequently $\phi_*m\ll m$, and on each coordinate arc its masses on intervals are the increments of the increasing lift of $\psi$ divided by $2\pi$. This proves the assertion, excluding mixed singular parts as well as purely singular inverses. Coordinate cuts for the compact sets can always be taken off the sets by rotations.

## 2. An affine coincidence forces a rotation

Suppose a lift of $\phi$ agrees with $at+b$ on a set of positive measure. Necessarily $a>0$. We claim the equality holds everywhere modulo $2\pi$. If not, the closed coincidence set
$$
E=\{t\in\mathbb R:\phi(t)-at-b\in 2\pi\mathbb Z\}
$$
has a bounded interval of length less than $2\pi$ meeting both $E$ and its complement in positive measure. Indeed otherwise overlapping small intervals propagate the same almost-everywhere membership along the line, and closedness rules out a proper conull set. Choose an open arc $I$ of this kind, with closure in a slightly larger coordinate arc, and a real smooth cutoff $\chi$ supported in the larger arc and equal to one on $I$.

For $n\ge1$ put $k_n=\lfloor na\rfloor$ and, using the local lift on the support,
$$
G_n(t)=\chi(t)e^{-i(na-k_n)t-inb}e^{in\phi(t)}.
$$
By (1), all symmetric partial sums of $e^{in\phi}$ are bounded by $M$. The extra factor has uniformly bounded $C^3$ norms. It follows that all symmetric sums of $G_n$ are uniformly bounded: multiplying a bounded function $v$ by $e^{ijt}$ shifts the summation interval, costing at most $2|j|\|v\|_\infty$ in addition to the original bound, and the smooth factor has uniformly summable Fourier coefficients with weight $1+|j|$.

Therefore
$$
e^{-ik_nt} S_{k_n}G_n
 = P_{[-2k_n,0]}\left(\chi e^{in(\phi-at-b)}\right)
$$
is bounded independently of $n$, where $P$ denotes Fourier projection. The Cesàro averages on the right tend coefficientwise to $P_{\le0}(\chi 1_E)$: every fixed nonpositive frequency is eventually retained and the averaged exponentials converge boundedly to $1_E$. By weak-star compactness (or testing against trigonometric polynomials in $L^1$), $P_{\le0}(\chi 1_E)$ is bounded.

Write $g=\chi 1_E$, a real function on the circle defined using the chart. Then
$2P_{\ge0}g-\widehat g(0)$ is the boundary function of a bounded analytic function $A$ with real part $g$ there, since $P_{\ge0}g=\overline{P_{\le0}g}$. Both $B=\exp(i\pi A)$ and $1/B$ are bounded analytic. On $I$ the boundary values of $B$ are real, strictly positive off $E$ and strictly negative on $E$, almost everywhere. This is impossible: the Poisson integral for $\operatorname{Im} B$ tends uniformly to zero on each compact subarc of $I$, while $|B|$ stays bounded away from zero. Thus $\operatorname{Re} B$ has one sign in a connected inner collar of any such subarc, which can be chosen to meet both sets in positive measure. This proves the claim. Continuity and degree one now imply $a=1$ and $\phi$ is a rotation.

In particular, if $\phi$ is not a rotation, **neither** $\phi$ nor $\psi$ has a positive-measure affine coincidence on any chart. For the inverse, any such affine graph has strictly positive slope, and its image on the coincidence set still has positive length, giving an affine coincidence for $\phi$.

## 3. A fourth-moment phase lemma

**Lemma.** Let $\psi$ be an increasing circle homeomorphism with no positive-measure affine coincidence as above. There is a sequence $n\to\infty$ such that for every compact family $\mathcal K\subset L^1(m)$,
$$
\sup_{w\in\mathcal K}\sup_{k\in\mathbb Z}
 \left|\int w(t)e^{in\psi(t)-ikt}\,dm(t)\right|\longrightarrow0. \tag{2}
$$

**Proof.** First, for almost every $h$, the distribution in $t$ of $\psi(t+h)-\psi(t)$ modulo $2\pi$ has no atoms. Otherwise the set of triples $(t,s,h)$ satisfying
$$
\psi(t+h)-\psi(t)=\psi(s+h)-\psi(s)\pmod{2\pi}
$$
has positive measure. Fix $s$ by Fubini. On a bounded positive-area set of pairs $(t,h)$ in lifted coordinates we have
$$
\psi(t+h)=\psi(t)+b(h) \tag{3}
$$
as a real equality, by fixing a multiple of $2\pi$ and absorbing it in $b(h)$.

Here is the positive-area argument in detail. Choose a square $I_0\times J_0$ of side $l$ in which (3) holds on more than $99.99\%$ of the area, by the density theorem. For a set $T_0\subset I_0$ of length $>0.99l$ it holds for more than $0.99l$ of each vertical section. For $t,t+u\in T_0$, $|u|<l/10$, compare the equations at $(t,h+u)$ and $(t+u,h)$. We get
$$
\psi(t+u)-\psi(t)=b(h+u)-b(h)
$$
for more than $0.8l$ of the $h$'s in $J_0$. Two such sets intersect, so the left side is a function $L(u)$ of $u$ alone. Such pairs exist for every $|u|<l/10$. For $|u|,|v|,|u+v|<l/10$, the three sets $T_0,T_0-u,T_0-u-v$ intersect since the relevant translations cost at most $0.2l$ of the common interval, plus at most $0.03l$ of missing sections. Hence $L(u+v)=L(u)+L(v)$. Local boundedness gives $L(u)=a u$ on this interval by the elementary Cauchy equation. On a subinterval of length $<l/10$ meeting $T_0$ in positive measure this gives a forbidden affine coincidence.

Now put $u_n=e^{in\psi}$. Parseval for the autocorrelation gives
$$
\sum_k |\widehat u_n(k)|^4
=\int\left|\int e^{in(\psi(t+h)-\psi(t))}\,dm(t)\right|^2 dm(h).
$$
The Cesàro means tend to zero by expanding the square and applying bounded convergence to the exponentials of the increment difference, since the coincidence triples have measure zero. Select $n\to\infty$ with $\sup_k|\widehat u_n(k)|\to0$. This gives (2) for trigonometric-polynomial weights, then for all $L^1$ weights by approximation, uniformly over each compact family by a finite net. $\square$

## 4. Local cost in the dual of $U$

Every functional $\Lambda\in U^*$ has a representation
$$
\Lambda(f)=\int f\,d\nu_\infty+\sum_{k\ge0}\int S_k f\,d\nu_k,\qquad
\sum_{k\in\mathbb N_0\cup\{\infty\}}\|\nu_k\|_{\rm TV}\le\|\Lambda\| .
\tag{4}
$$
Indeed, $f\mapsto (S_k f)_{k\in\mathbb N_0\cup\{\infty\}}$, $S_\infty f=f$, embeds $U$ isometrically in the continuous functions on the product of $\mathbb T$ with a convergent sequence and its limit. Apply Hahn–Banach and the Riesz representation theorem and restrict the representing measure to the countably many slices. We use complex-linear pairings without conjugation.

We use the following inequality of S. A. Vinogradov, in the form recorded in [Olevskiĭ, pp.187–189, Theorem 1.2, (1.10)–(1.13)](https://www.mathnet.ru/links/34fd23744b0aa966c85e0e75a4b9fe9e/rm2650_eng.pdf#page=8); see also [Vinogradov, Trudy Mat. Inst. Steklov. 155 (1981), 7–40](https://www.mathnet.ru/eng/tm2420). For any trigonometric polynomial $h$,
$$
\sup_{s>0}s\,m\{|h|>s\}
\le C_0\left\|f\mapsto\int f h\,dm\right\|_{U^*}. \tag{5}
$$

For clarity, a local consequence with **the same constant** is as follows. Regard $\Lambda$ as a distribution by restriction to smooth functions. Suppose on an open interval $I$ this distribution is $h\,dm$ for $h\in L^1_{\rm loc}(I)$. Then
$$
\sup_{s>0}s\,m\{t\in I:|h(t)|>s\}\le C_0\|\Lambda\|. \tag{6}
$$
First (5) applies to any smooth density by uniformly approximating it by polynomials; uniform approximation also gives dual-norm convergence. Convolve $\Lambda$ with nonnegative smooth approximate identities of integral one, supported in arcs shrinking to zero, obtained by rescaling a fixed bump. These smooth densities have dual norms at most $\|\Lambda\|$, by translation invariance and taking averages of translates on $U$. At almost all points of $I$ they tend to $h$, by local differentiation. Fatou's lemma at each threshold gives (6). No global integrability of an infinite sum of Dirichlet kernels from (4) is being presumed.

## 5. The annulus argument

Assume (1) and suppose $\phi$ is not a rotation. By Sections 1–2 the increasing inverse $\psi$ is absolutely continuous and has no positive-measure affine coincidence. Take a differentiability point $x$ of $\psi$ which is also a Lebesgue point of $\psi'$ with $a=\psi'(x)>0$; such points exist since the integral of the derivative over a period is $2\pi$. Put $y=\psi(x)$. At cutoff $n$ the functional
$$
\Lambda_n(f)=S_n(f\circ\phi)(y)=\int f(t) h_n(t)\,dm(t),
\qquad h_n(t)=D_n(\psi(t)-y)\,\psi'(t)
\tag{7}
$$
has norm $\le M$ by (1). This substitution uses the absolute continuity of $\psi$, not of $\phi$. Choose **one** representation (4) per $n$, writing its measures as $\nu_{n,k}$.

For each sufficiently small $r>0$ put
$$
I_r=(x+r,x+2r),\qquad J_r=(x+r/2,x+3r),\qquad
G_r=\{t\in I_r:a/2\le\psi'(t)\le 2a\}.
$$
On $I_r$, $w(t)=\psi(t)-y$ lies between $ar/2$ and $3ar$, and $G_r$ has at least half the length of $I_r$. In particular,
$$
 |h_n|\le C/r\quad\text{a.e. on }G_r,\qquad
 \int_{G_r}\frac{\psi'(t)}{\sin(w(t)/2)}\,dm(t)\ge c>0,
\tag{8}
$$
with absolute constants for all sufficiently small $r$. For each such fixed $r$,
$$
\int_{G_r} h_n(t)e^{-i(n+1/2)w(t)}\,dm(t)
=\frac1{2i}\int_{G_r}
\frac{\psi'(t)(1-e^{-i(2n+1)w(t)})}{\sin(w(t)/2)}\,dm(t).
\tag{9}
$$
The oscillatory term tends to zero by the same monotone change of variables and the Riemann–Lebesgue lemma: the fixed weight transported to $w(G_r)$ is integrable, since $r$ is fixed and positive. Thus the absolute value in (9) is eventually bounded below by an absolute constant.

Split (4) for $\Lambda_n$ by restricting **each** measure, including the slice at infinity, to $J_r$ and to its complement. Write
$$
B_n(r)=\sum_{k\in\mathbb N_0\cup\{\infty\}}|\nu_{n,k}|(J_r).
$$
The local functional has norm at most $B_n(r)$. On $I_r$ the remote functional has continuous density
$$
R_{n,r}(t)=\sum_{k\ge0}\int_{\mathbb T\setminus J_r} D_k(t-u)\,d\nu_{n,k}(u),
\qquad |R_{n,r}(t)|\le CM/r,
\tag{10}
$$
since $|D_k(t-u)|\le C/r$ here uniformly in $k$. The series converges absolutely uniformly by (4) for each $n$; the remote slice at infinity vanishes on $I_r$. This is a distributional identity there, by evaluating first on smooth tests supported in the interval.

Along the sequence in (2), for each fixed $r$,
$$
\int_{G_r} R_{n,r}(t)e^{-i(n+1/2)w(t)}\,dm(t)\longrightarrow0.
\tag{11}
$$
Indeed
$$
D_k(t-u)=\frac{e^{-ik(t-u)}-e^{i(k+1)(t-u)}}{1-e^{i(t-u)}}.
$$
After pulling out unit scalars each tested kernel integral is the difference of two integrals as in (2), with the phase sign reversed (take conjugates) and weights
$$
1_{G_r}(t)e^{-iw(t)/2}/(1-e^{i(t-u)}),\qquad u\notin J_r.
$$
These form a compact family in $L^1$: the parameter set is compact and the denominator is uniformly separated from zero on the indicated support, with the weights defined as zero elsewhere. Thus convergence is uniform over all $u,k$. Multiplying by the total variation bound $M$ proves (11), even though the representing measures depend on $n$.

By (9)–(11), for each fixed $r$ and all sufficiently late $n$ on this sequence,
$$
\int_{G_r}|h_n-R_{n,r}|\,dm\ge c_1>0,\qquad
 |h_n-R_{n,r}|\le C_1(1+M)/r\quad\text{a.e. on }G_r.
$$
Both constants can be taken absolute. Since $m(G_r)\le r$, the portion where the difference exceeds $c_1/(2r)$ has measure at least $c_1 r/(2C_1(1+M))$. Now apply (6) to the **local functional**, whose distribution on $I_r$ is exactly $(h_n-R_{n,r})\,dm$. It gives
$$
B_n(r)\ \ge\ \frac{c_1^2}{4 C_0 C_1(1+M)}. \tag{12}
$$

Take a finite list of sufficiently small radii decreasing by factors of ten, with cardinality larger than $4 C_0 C_1 M(1+M)/c_1^2$. Their enlarged intervals $J_r$ are disjoint. First fix the whole list, then take one $n$ far enough along (2) for (12) to hold on every interval in the list. Summing contradicts (4), whose total budget is at most $M$. This proves the theorem.

## Appendix: the weak-type input from the classical maximal theorem

Here are details of (5) to make the normalization and measure dependence explicit. We use the standard $L^2$ Carleson–Hunt maximal estimate $\|\sup_{k\ge0}|S_k f|\|_2\lesssim\|f\|_2$, also stated in [Olevskiĭ, p.187, (1.9)](https://www.mathnet.ru/links/34fd23744b0aa966c85e0e75a4b9fe9e/rm2650_eng.pdf#page=7).

For a polynomial $h$ of degree $\le N$, the argument of (4) restricted to the space of polynomials of degree $\le N$ uses only the slices $0\le k\le N$. It gives $h=\sum_{k=0}^N S_k\nu_k$ by equality against that polynomial space, with total cost at most the right-hand norm in (5). By positive smoothing we may prove the weak estimate for the measures replaced by smooth densities $f_k$ with $\sum_k\|f_k\|_1$ no larger: with $N$ fixed the resulting polynomials converge uniformly to $h$.

Write $P=P_{\le0}$. Since $S_k=P_{\le k}-P_{\le-k-1}$, it suffices to bound
$$
T(g)=\sum_{k=0}^N e^{i l_k t} P(g_k)(t),
\qquad g_k=e^{-i l_k t} f_k,\qquad l_k=k\ \text{or}\ l_k=-k-1,
$$
separately for the two lists. In fact arbitrary integer $l_k$ work. The $L^2(\ell^1)\to L^2$ norm is bounded absolutely by duality: the adjoint components have modulus $|P_{\le l_k}v|$ on input $v$, and the supremum over all integer endpoints has $L^2$ bound by the maximal theorem applied to the positive and negative frequency parts (and the unchanged parts).

For threshold $s>\int \sum_k|g_k|\,dm$, take maximal dyadic arcs with the average of $\sum_k|g_k|$ exceeding $s$. They have total measure at most $\|g\|_{L^1(\ell^1)}/s$ and averages at most $2s$. Replace $g$ by its vector average on each such arc, leaving it unchanged elsewhere. The resulting good vector has $L^2(\ell^1)$ norm squared at most $2s\|g\|_{L^1(\ell^1)}$, so Chebyshev gives the required weak bound for this part. The bad vectors $b_I$ have componentwise integral zero, are supported on their arcs, and their $L^1(\ell^1)$ norms sum to at most $2\|g\|_{L^1(\ell^1)}$. Off the concentric triple of $I$, subtract the value at its center in the convolution kernel of $P$ (the Abel limit of $1/(1-\rho e^{-it})$, $\rho\uparrow1$). The derivative away from zero is $O(\operatorname{dist}(t,0)^{-2})$, and the output modulation has modulus one. Thus
$$
|T b_I(t)|\lesssim
\frac{|I|}{\operatorname{dist}(t,I)^2}\|b_I\|_{L^1(\ell^1)}
\qquad(t\notin 3I).
$$
Integration off the enlarged arcs and Chebyshev give the weak bound for the bad part as well; countably many arcs follow by $L^2$ approximation for the fixed finite list of smooth inputs. Smaller thresholds are trivial. This proves (5) with an absolute constant.
