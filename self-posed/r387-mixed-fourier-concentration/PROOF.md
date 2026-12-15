# The concentration threshold for pairs of $\ell_p$ balls

> **Research draft.** Not independently reviewed. No claim of priority or formal verification.

Use $\widehat f(\xi)=\int f(x)e^{-2\pi i\langle x,\xi\rangle}\,dx$ and write $B_p^n$ for the unit ball of $\ell_p^n$. Fix $1/\sqrt2<\alpha<1$. Let $R_n(p,q)$ be the infimum of $ab$ over positive radii such that some unit $f\in L^2(\mathbb R^n)$ satisfies
$$
\|f\|_{L^2(aB_p^n)}>\alpha,\qquad
\|\widehat f\|_{L^2(bB_q^n)}>\alpha .
$$
Dilation shows the property depends only on $ab$. For $\alpha=7/8$ this is the concentration condition of [Olevskii–Ulanovskii, Definition 5.2](https://arxiv.org/pdf/1304.0648#page=20), up to Fourier normalization. Their Theorem 5.3 and Remark 5.2 give the upper estimate with factor $O(\min(p,q))$; §5.7 observes that the factor cannot remain bounded for two cubes. These statements concern concentration: failure of concentration does **not** imply failure of Paley–Wiener interpolation.

**Theorem.** Uniformly for $1\le p,q\le\infty$ and $n\ge1$,
$$
R_n(p,q)\asymp_\alpha
 n^{1/p+1/q}\min\{p,q,\log(2n)\}.
\tag{1}
$$
For fixed $p,q$ with at least one exponent finite,
$$
\lim_{n\to\infty}\frac{R_n(p,q)}{n^{1/p+1/q}}
=\inf_{\|g\|_{L^2(\mathbb R)}=1}m_p(g)m_q(\widehat g),
\quad
m_s(g)=\left(\int_{\mathbb R}|x|^s|g(x)|^2dx\right)^{1/s},
\tag{2}
$$
where $m_\infty(g)$ is the essential support radius. In (2) the same limit holds for any fixed admissible $\alpha$.

## 1. Projection formulation and old upper estimate

Let $P$ be restriction to $aB_p^n$ (multiplication by its indicator) and $Q$ the Fourier projection onto $bB_q^n$. The two inequalities are possible if and only if
$$
\|PQ\|>\rho:=2\alpha^2-1.
\tag{3}
$$
Indeed for a witness $f$ the unit vectors $Pf/\|Pf\|,Qf/\|Qf\|$ have real inner product greater than $\rho$, by splitting off their projections onto $f$ and applying Cauchy–Schwarz to the remainders. Conversely, take unit vectors in the two ranges with real inner product greater than $\rho$ and normalize their sum.

For completeness suppose $p\ge q$ and $q\le\log(2n)$. Set $m=\lceil q/2\rceil$ and let $h$ be the $L^2$ normalization of $\mathbf1_{[-1,1]}\cos^m(\pi x/2)$. Its distributional derivatives through order $m$ are the ordinary derivatives in the interval, extended by zero, since the lower derivatives vanish at the endpoints. The exponential terms of the cosine power have frequencies spaced by $1/2$ in our convention and are orthogonal on $[-1,1]$, so $\|h^{(m)}\|_2\le(m\pi/2)^m$. Thus $m_q(\widehat h)\le m_{2m}(\widehat h)\le m/4$. Use $f=h^{\otimes n}$: it is supported in $n^{1/p}B_p^n$, and Markov bounds the frequency radius by $C_\alpha q n^{1/q}$. For $\min(p,q)>\log(2n)$ use the same construction with $m=\lceil\log(2n)\rceil$ and bound the frequency maximum by $C_\alpha m$ via a union bound on the $2m$ moments. Interchange variables by Fourier duality as needed.

## 2. The loss from large exponents is necessary

Put $r=e a n^{-1/p}$, $s=e b n^{-1/q}$, and on $L^2(\mathbb R)$ let $D$ be multiplication by $\mathbf1_{\{|x|>r\}}$ and $E$ the Fourier projection onto $|\xi|>s$. The one-dimensional Nazarov inequality for intervals gives
$$
\|Du\|^2+\|Eu\|^2\ge c e^{-Crs}\|u\|^2 .
$$
See [Jaming, *J. Approx. Theory* **149** (2007), 30–41](https://arxiv.org/abs/math/0612367), including the reference to Nazarov's 1993 result. In particular
$$
\|e^{-D}e^{-E}\|\le\exp(-c'e^{-Crs}).
$$
Indeed the squared norm lost on a unit input $u$ is exactly
$(1-e^{-2})(\|Eu\|^2+\|D e^{-E}u\|^2)$, and $\|Du\|\le\|D e^{-E}u\|+\|Eu\|$.

On $n$ variables let $A=\sum D_j$ and $B=\sum E_j$ apply these defects coordinatewise. On $aB_p^n$ there are at most $ne^{-p}$ coordinates with $|x_j|>r$, taking $e^{-\infty}=0$, and similarly for $bB_q^n$. Consequently
$$
\begin{aligned}
\|P Q\|&=\|(P e^A)(e^{-A}e^{-B})(e^B Q)\|\\
&\le \exp\{n(e^{-p}+e^{-q})\}\,
\|e^{-D}e^{-E}\|^n.
\end{aligned}
$$
Here the middle operator is a tensor product, and neither estimate on the two outer operators assumes that $P$ and $Q$ commute. If (3) holds this yields
$$
c'e^{-Crs}\le e^{-p}+e^{-q}+\frac{\log(1/\rho)}n
\le C_\alpha\exp[-\min(p,q,\log(2n))].
$$
This gives the required lower bound when the minimum is large. For bounded minimum the Hilbert–Schmidt estimate $\rho^2<\|PQ\|_{\rm HS}^2=|aB_p^n||bB_q^n|$ suffices, since $|B_p^n|^{1/n}\le C n^{-1/p}$ by comparison with the $\ell_1$ ball.

## 3. The fixed-exponent transition

Write $M$ for the right side of (2). If $ab>M$, take a one-dimensional unit $g$ with both $m_p(g)<a$ and $m_q(\widehat g)<b$, dilating to balance the strict inequalities. The product $g^{\otimes n}$ gives concentration tending to one on $a n^{1/p}B_p^n,b n^{1/q}B_q^n$ by the weak law of large numbers; an infinite exponent simply gives exact support.

For the converse take $0<ab<M$. Assume first $p,q<\infty$. On one dimension let $A_0$ be multiplication by $|x/a|^p/p$, and $B_0$ the Fourier multiplier $|\xi/b|^q/q$. For every unit $u$, the sum of the two quadratic forms is at least
$$
\beta=(1/p+1/q)\,(M/(ab))^{1/(1/p+1/q)}>1/p+1/q
$$
by the weighted arithmetic-geometric mean. We claim that
$$
\liminf_{t\downarrow0}\frac{1-\|e^{-t A_0}e^{-t B_0}\|^2}{2t}\ge\beta.
\tag{4}
$$
Indeed take approximate maximizers $u_t$ of unit norm with squared-norm error $o(t)$ along any sequence giving a finite lower limit. Put $v_t=e^{-t B_0}u_t$. For $H_t(z)=(1-e^{-2tz})/(2t)$ the scaled squared loss is exactly
$$
\langle H_t(B_0)u_t,u_t\rangle+
\langle H_t(A_0)v_t,v_t\rangle.
$$
Its boundedness implies $\|u_t-v_t\|^2\le1-\|v_t\|^2=O(t)$. Moreover each corresponding spectral tail above $R$ has squared mass at most $C/H_t(R)$, whose limsup is at most $C/R$. Thus $u_t$ is tight in both space and frequency. This implies strong precompactness along the sequence: truncate first in frequency and then in space, obtaining a Hilbert–Schmidt operator approximating the sequence uniformly to arbitrary accuracy after dropping finitely many terms. Pass to a common strong limit $u$ of $u_t,v_t$ of norm one. On bounded spectral intervals $H_t(z)\to z$ uniformly; truncating there and then letting the truncation increase gives (4).

Now let $P,Q$ refer to the normalized radii $a n^{1/p},b n^{1/q}$. Factoring through the tensor multipliers as in Section 2,
$$
\|PQ\|\le
\big[e^{t(1/p+1/q)}
 \|e^{-t A_0}e^{-t B_0}\|\big]^n .
$$
The outer restrictions to the two balls make the inverse multipliers bounded, by $e^{tn/p}$ and $e^{tn/q}$ respectively. By (4) the bracket is less than one for some fixed small $t>0$, contradicting (3) for large $n$.

If $p=\infty$ and $q<\infty$, use the spatial projection $P_0=\mathbf1_{[-a,a]}$ instead of $e^{-tA_0}$. In the scaled loss above replace the second term by $\|(I-P_0)v_t\|^2/(2t)$. The same compactness proof gives a limit supported in $[-a,a]$, whose frequency form is at least $(M/(ab))^q/q>1/q$. The final bracket now uses only $e^{t/q}$. Duality handles $q=\infty$. This proves (2).

## 4. Two cubes

For reference, the two-cube transition follows directly from classical one-dimensional prolate theory. With $c=2\pi ab$, let $\lambda_0(c)$ be the largest eigenvalue of the kernel $\sin(c(x-y))/(\pi(x-y))$ on $[-1,1]$. Scaling and tensorization give $\|P Q\|=\lambda_0(c)^{n/2}$. The [Fuchs asymptotic](https://doi.org/10.1016/0022-247X(64)90017-4) $1-\lambda_0(c)\sim4\sqrt{\pi c}\,e^{-2c}$ then yields
$$
4\pi R_n(\infty,\infty)=\log n+\tfrac12\log\log n
+\log\!\left(\frac{\sqrt{2\pi}}{\log(1/\rho)}\right)+o(1).
$$
Indeed the threshold has $\lambda_0(c)^{n/2}=\rho$ by continuity and monotonicity; it tends to infinite $c$ since a nonzero function cannot have both bounded spatial and bounded Fourier support. This last case is recorded only as a normalization check. $\square$
