# Smoothness and differentiated asymptotics

The [occupation density](occupation-density.md) is in fact smooth on $(0,1)$, and for each fixed $j\ge0$ there is $d_j>0$ with
$$
 f_A^{(j)}(x)=c_A(1-H)(-H)\cdots(1-H-j)x^{-H-j}(1+O(x^{d_j}))
                         \qquad(x\downarrow0).
$$
We give details to avoid differentiating an uncontrolled error. Use $L=\log A$ and all the notation of the density proof.

First, the change-of-law identity (1) there extends to derivatives in $u$ of every fixed order $m$. In §1 the coefficient functions of (2) are smooth in $u$ in the stated norms, with each fixed derivative at zero bounded polynomially in $\|v\|_{C^{20}}$ by the formulas there. The same holds for the resulting covariance perturbation in trace norm. In the Gaussian likelihood expand the log determinant by its trace series and the inverse by its Neumann series. Thus the log likelihood has each fixed derivative in every finite $L^p$ with the same polynomial bounds. Taylor expansion of its exponential gives the asserted $m$th derivative of the likelihood in $L^p$ at zero with polynomial bounds, by the uniform higher exponential moments on a sufficiently small neighborhood. Denote the resulting likelihood derivative for $v_i$ by $S_{i,m}$.

For every fixed integer $m\ge1$ there is $T_m$ with all finite moments satisfying
$$
       \mathbf E F^{(m)}(L)=\mathbf E[F(L)T_m]
$$
for the test functions of §2. To see it fix $i$ and use the smooth flow of sign sets obtained by substituting $B_u$ with direction $v_i$. Every fixed derivative at zero of $L$ of positive order or of $\mu(w)$ is bounded polynomially in $i$ when $w$ ranges over smooth functions with each fixed derivative norm bounded polynomially in $i$. This follows by the same inverse-Jacobian formula, since division by $A$ gives normalized averages. The derivatives of $\mu(w)$ and positive-order derivatives of $L$ are themselves smooth expressions in such averages, with polynomial derivative bounds, by repeated differentiation of the inverse map and quotient. These claims apply to mixed compositions of a fixed number of the maps as well.

Begin with $W=P_i\chi(y_i)$ and the expression $\mathbf E F^{(m)}(L)W$. Apply the order-$m$ change-of-law identity to the functional
$$
               F(L)\frac{W}{(y_i-1)^m},
$$
using a smooth extension of the reciprocal away from $|y_i-1|\ge1/6$. On the right this gives the expectation of the same functional times $S_{i,m}$. In the differentiated expression on the left the highest derivative gives precisely $F^{(m)}(L)W$, since $D_iL=y_i-1$. The remaining terms have lower derivatives $F^{(k)}(L)$ and coefficients built from the smooth expressions just described. All such coefficients and all their fixed derivatives vanish unless $|y_i-1|\ge1/6$ and $|y_j-1|\le1/3$ for all $j<i$, by flatness of the cutoffs. Their fixed derivative bounds remain polynomial in $i$ by the product rule. Repeat the argument on each remaining expectation with $k>0$, using its own coefficient divided by $(y_i-1)^k$ in the order-$k$ change of law. After finitely many steps only terms with $F(L)$ are left. Multiplying their coefficients by $\mathbf1_{\{A\le2/3\}}$ and summing over $i$ produces $T_m$ in every finite $L^p$, exactly as in §2. The closed cutoff condition still forces a zero in every completed cell, since $0<A y_j\le8/9<1$ there. This procedure never requires path derivatives of any likelihood.

It follows that the distributional derivative of order $m$ of the log density $h$ is the signed measure $(-1)^m\mathbf E[T_m\mathbf1_{\{L\in\cdot\}}]$ on the tested interval, absolutely continuous there. Thus $h$ is smooth. As in §3 of the density proof its derivatives of order $m-1$ equal the corresponding cumulative measures up to an additive constant. This constant must vanish since a nonzero limiting derivative at $-\infty$ would contradict integrability of $h$. Hölder therefore gives
$$
        |h^{(j)}(t)|\le C_{j,\eta}e^{(a-\eta)t},\qquad
                   t\to-\infty,\quad a=1-H,
$$
for every $\eta>0$. If $h^{(j)}(t)-a^{j+1}c_A e^{at}=O(e^{(a+d)t})$ for some $d>0$, estimate the derivative of this remainder using a forward difference of step $e^{dt/2}$ and the bound on $h^{(j+2)}$ with $\eta=d/4$. The new remainder is $O(e^{(a+d/4)t})$. Induct from §3 and apply the chain rule to $f_A(x)=h(\log x)/x$. Reflection completes the smoothness assertion.
