# Improved dimension reduction and a square-root error for proportional intrinsic volumes

This addendum uses the definitions and proofs of [the proportional-index variational theorem](PROOF.md) and its [original dimension-reduction lemma](REDUCTION.md). It strengthens the error estimates without changing the class of competitors. On each compact interval $K\subset (0,1)$,
$$
 0\le\Lambda(a)-\Lambda_D(a)
 \ll_K \left(\frac{\log(2D)}D\right)^{2/3}\qquad(a\in K),
 \tag{1}
$$
and hence
$$
 M_{N,k}=\Lambda(k/N)+O_K(N^{-1/2})\qquad (k/N\in K).
 \tag{2}
$$
Here $\Lambda_D$ maximizes $F_a(G)=e^{a(m-B(G))/2} W_a(G)$ over singular positive semidefinite matrices of size $m\le D$, including all scales, and $\Lambda=\sup_D\Lambda_D$. As before $B$ is maximum signed energy and $W_a$ is the mean principal volume under independent Bernoulli selection at rate $a$. The rate in (2) compares with the functional at the **current** ratio $k/N$. If only $k/N\to a$, comparison with $\Lambda(a)$ costs an additional $O_K(|k/N-a|)$ by local Lipschitz continuity.

The idea is to select head coordinates adaptively and then tolerate larger second-moment errors on the tail. The error in the distinguished kernel direction is kept small by a separate variance estimate. In all other directions a strict determinant inequality pays for the error.

## 1. A concentrated prescribed-mean sign law

Let $M$ be a sufficiently large integer and put $\kappa=M^{-3/4}$. If $v$ is a unit vector of any finite size with $\|v\|_\infty\le\kappa$ and $|t|\le 2\sqrt M$, there is a random sign vector $\xi$ with
$$
 \mathbb E\xi=tv,\qquad
 \mathbb E(v^T\xi-t)^2\ll M^{-1},\qquad
 \left\|\operatorname{off}\big(\mathbb E\xi\xi^T-(t^2-1)vv^T\big)\right\|_{\rm F}
 \ll M^{-1/2}.
 \tag{3}
$$
The operator $\operatorname{off}$ sets the diagonal to zero.

Start with independent signs of means $\mu_i=t v_i$, put $X_i=\xi_i-\mu_i$, $Y=\sum_i v_i X_i$, and tilt by $e^{-MY^2/2}$. We give the estimates for the enlarged parameter range. Put $\psi_i(z)=\mathbb E e^{izv_iX_i}$, $\chi_i(z)=\mathbb E X_i e^{izv_iX_i}$ before tilting and $\Psi_S=\prod_{i\notin S}\psi_i$. Uniformly for $|S|\le2$ and $|z|\le c/\kappa$, for sufficiently small absolute $c>0$,
$$
 \begin{split}
 |\Psi_S|&\le e^{-c'z^2},\\
 |\Psi_S-e^{-z^2/2}|&\ll e^{-c'z^2}\kappa^2
        [(1+t^2)z^2+|t|\,|z|^3+z^4],\\
 |\operatorname{Im}\Psi_S|&\ll e^{-c'z^2}\kappa^2(|t|\,|z|^3+z^4),\\
 \chi_i(z)&=izv_i(1-\mu_i^2)+O\big(|v_i|\kappa^2(|t|z^2+|z|^3)\big).
 \end{split}
$$
Indeed $|\psi_i|^2=1-(1-\mu_i^2)\sin^2(zv_i)$, with $|\mu_i|\le 2M^{-1/4}$. Expand the logarithms through degree three, using $\mathbb E X_i^3=-2\mu_i(1-\mu_i^2)$, the omitted squared mass at most $2\kappa^2$, and $\sum v_i^4\le\kappa^2$. The quadratic term is real, the cubic imaginary, and the log remainders total $O(z^4\kappa^2)$. Interpolating the logarithms gives the second bound; the last follows by expansion through degree two. Globally $|\chi_i|\le |zv_i|$ by subtracting one in the exponential.

For $h=M$ or $M/2$, Gaussian Fourier inversion gives
$$
 Z_h=\mathbb E e^{-hY^2/2}
 =\frac1{\sqrt{2\pi h}}\int e^{-z^2/(2h)}\Psi_\varnothing(z)\,dz
 \asymp M^{-1/2}.
$$
Indeed the integral is $\sqrt{2\pi/(1+1/h)}+O((1+t^2)\kappa^2)$; beyond the indicated central range the Gaussian tail with any fixed polynomial factor is $O(e^{-c''\sqrt M})$. Hence the tilted law has $\widetilde{\mathbb E}Y^2\ll M^{-1} Z_{M/2}/Z_M\ll M^{-1}$.

In the integral for $Z_M$, insert $X_i$ or $X_iX_j$ by replacing the corresponding factors by $\chi_i,\chi_j$. The global bound retains their $|v_i|,|v_j|$ factors even on the tails. Taking real parts for a single insertion and using the imaginary estimate on the leading term, then using the Gaussian second moment for two insertions, gives
$$
 |\widetilde{\mathbb E}X_i|\ll |v_i|(1+|t|)\kappa^2,\qquad
 |\widetilde{\mathbb E}X_i X_j+v_i v_j|
 \ll |v_i v_j|\big(M^{-1}+(1+t^2)\kappa^2\big)\qquad(i\ne j).
$$
For the second estimate the leading term relative to Gaussian mass is
$-v_i v_j(1-\mu_i^2)(1-\mu_j^2)/(1+1/M)$; all integrated errors after factoring out $|v_i v_j|$ are $O((1+t^2)\kappa^2)$. Adding back the means yields the off-diagonal estimate of (3) since $\sum v_i^2=1$.

The mean error $b=\widetilde{\mathbb E}\xi-tv$ has norm $O(M^{-1})$. If nonzero, mix the tilted law with weight $1-\theta$ and independent signs of means $tv-(1-\theta)b/\theta$ with weight $\theta=4\|b\|_2$. These means are admissible and the mixed mean is exact. The correcting law has $\mathbb E(v^T\xi-t)^2\le 1+1/16$ by independence. Its off-diagonal error is $O(1+|t|)$ in Frobenius norm by expanding the corrected mean outer product. The costs after mixing are therefore $O(M^{-1})$ and $O(M^{-1/2})$ respectively. This proves (3).

## 2. Adaptive head and rescaled compression

As in the original reduction work on a fixed positive superlevel containing near-maximizers; there $\|G-I\|_{\rm F}\ll_K1$ and $F_a(G)\le1$. Take a unit kernel vector. Starting with all coordinates in the tail, while its remaining Euclidean norm is greater than $1/M$ and some remaining coordinate exceeds $\kappa$ times that norm in absolute value, move such a coordinate to the head. Each move multiplies the remaining squared norm by at most $1-\kappa^2$. Thus at most $\lceil 2M^{3/2}\log M\rceil$ moves suffice. Write
$$
 G=\begin{pmatrix}A&C\\C^T&H\end{pmatrix},\qquad m=l+q,
$$
where $l$ and $q$ are the head and tail sizes. Empty blocks are allowed.

If the remaining norm is at most $1/M$, use the original reduction, §2.1, unchanged: the head minimum eigenvalue is $O_K(M^{-2})$ by the kernel equation, and dropping it to zero gives a singular matrix of size $l$ with loss $O_K(M^{-1})$. That argument needs no bound on the diagonal deviations beyond the Frobenius bound.

Otherwise normalize the kernel tail to $v$, so $\|v\|_\infty\le\kappa$. Set
$$
 \beta=v^T H v,\quad y=Cv,\quad R=H-I-(\beta-1)vv^T,\quad
 L=\operatorname{tr}R,\quad \Delta=\sum_i v_i^2 R_{ii},\quad
 c_0=(1+\Delta)^{-1/2}.
$$
Here $v^T Rv=0$, $\|R\|_{\rm F}\ll_K1$ and $|\Delta|\le\kappa\|R\|_{\rm F}$ by Cauchy–Schwarz. Let $u$ be the all-ones unit vector of length $M$. Compress to
$$
 G'=\begin{pmatrix}
 A&c_0y u^T\\
 c_0u y^T&I_M+(c_0^2\beta-1)uu^T
 \end{pmatrix}.
$$
The compression to the head and $v$ contains the kernel vector; rescaling its last direction by $c_0$ is an invertible congruence, so the result remains positive semidefinite and singular after adjoining identity in the other $M-1$ directions.

For new tail signs $\tau$ put $t=u^T\tau$. Apply (3) to the original tail with parameter $c_0t$, of absolute value at most $2\sqrt M$. For every fixed head sign choice the expected mixed term agrees exactly. By the variance bound the expected rank-one energy is $(\beta-1)c_0^2t^2+O_K(M^{-1})$, while
$$
 \mathbb E\xi^T R\xi=L-(c_0^2t^2-1)\Delta+
                           O(\|R\|_{\rm F}/\sqrt M).
$$
Since $c_0^2(\beta-1-\Delta)=c_0^2\beta-1$, comparison of sign maxima yields
$$
 B(G')\le B(G)-q+M-L-\Delta+
                O_K(M^{-1}+\|R\|_{\rm F}/\sqrt M).
 \tag{4}
$$

## 3. Strict determinant compensation

Put $B_0=(1-a)I+aH$, $b_0=1-a+a\beta$. In the splitting $\mathbb R v\oplus v^\perp$ write
$$
 R=\begin{pmatrix}0&z^T\\z&E\end{pmatrix},\qquad
 B_0=\begin{pmatrix}b_0&a z^T\\a z&I+a E\end{pmatrix}.
$$
The eigenvalues of $B_0$ and its compressions are bounded above and away from zero in terms of $K$. On this interval $\log s\le s-1-c_K(s-1)^2$ for some $c_K>0$. The scalar Schur factor compared to $b_0$ is $1-a^2 z^T(I+aE)^{-1}z/b_0\le e^{-c_K\|z\|^2}$. Thus, decreasing $c_K>0$ as necessary,
$$
 \det B_0\le b_0\exp(aL-c_K\|R\|_{\rm F}^2).
 \tag{5}
$$
Indeed $\operatorname{tr}E=L$ and $\|R\|_{\rm F}^2=\|E\|_{\rm F}^2+2\|z\|^2$.

For a selected head set $J$ write
$$
 f_J(p)=(1-p+p\beta)\det A_{JJ}
              -p\,y_J^T\operatorname{adj}(A_{JJ})y_J,
$$
with the second term zero for $J=\varnothing$. Both endpoints are nonnegative. As in (9)–(10) of the original reduction, averaging determinants over the Bernoulli tail gives a factor $\det B_0$ times the Schur determinant of $A_{JJ}-aC_{J,:} B_0^{-1} C_{J,:}^T$. Since $B_0^{-1}\succeq vv^T/b_0$, (5), the rank-one determinant formula and Jensen yield
$$
 W_a(G)\le \exp((aL-c_K\|R\|_{\rm F}^2)/2)\,
                 \mathbb E_J\sqrt{f_J(a)}.
$$
On the new tail the determinant for a selected proportion $p$ equals
$$
 \widetilde f_J(p)=(1-p)f_J(0)+p c_0^2 f_J(1).
$$
In particular $\widetilde f_J(a)\ge e^{-C_K|\Delta|} f_J(a)$, even for singular head blocks. For $p\sim\operatorname{Bin}(M,a)/M$ the square-root mean is at least $(1-O_K(1/M))\sqrt{\widetilde f_J(a)}$: when the latter is positive, normalizing the affine function by its value at $a$ gives a nonnegative variable of mean one and variance $O_K(1/M)$ by the endpoint bounds. Use $2(1-\mathbb E\sqrt X)=\mathbb E(1-\sqrt X)^2\le\mathbb E(1-X)^2$; the zero case is automatic.

Combining with (4), the $aL/2$ terms cancel, giving
$$
 \log\frac{F_a(G')}{F_a(G)}
 \ge c_K'\|R\|_{\rm F}^2-
 C_K\left(M^{-1}+\|R\|_{\rm F}/\sqrt M+|\Delta|\right)
 \ge -C_K'/M
$$
for $c_K'>0$, by $|\Delta|\le M^{-3/4}\|R\|_{\rm F}$ and completing the square. Hence the additive loss is $O_K(1/M)$.

The output size is at most $\lceil2M^{3/2}\log M\rceil+M$. Taking $M=\lfloor(D/(8\log(2D)))^{2/3}\rfloor$ for sufficiently large $D$, then taking the supremum on the starting superlevel, proves (1). The bounded-$D$ cases follow by enlarging constants. In particular $O_K(\varepsilon^{-3/2}\log(2/\varepsilon))$ dimensions suffice for additive precision $\varepsilon\in(0,1)$ in the limiting functional; this is not a computational complexity assertion. In the variational theorem's sandwich take $D=\lfloor N/2\rfloor$. The truncation error in (1) is then $o(N^{-1/2})$, leaving the $O_K(N^{-1/2})$ error of the sandwich, as asserted in (2). Neither rate is claimed optimal.
