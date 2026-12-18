# Failure of the constant-coefficient \(L^p\) coercive estimate (Maz'ya Problem 61)

[Maz'ya, *IEOT* 90:25 (2018), §7.7, printed Problem 61, p. 31](https://link.springer.com/content/pdf/10.1007/s00020-018-2460-8.pdf#page=31) asks whether Hörmander's \(L^2\) estimate \(\|u\|_2\le C\|L(D)u\|_2\) for \(u\in C_c^\infty(\Omega)\) in a bounded domain, with arbitrary nonzero scalar constant-coefficient differential operator, extends with \(L^p\) in both places. The universal answer is no. In fact for each \(p>2\), there is an ordinary wave operator in sufficiently high dimension for which it fails in every nonempty open set, including every ball. In \(d=2m+1\ge5\) spatial dimensions it fails whenever \(p>d/(m-1)=2d/(d-3)\) (also for the \(p=\infty\) variant). In particular \(d=5,p=6\) gives one counterexample in six space-time dimensions. We do not infer any failure for \(p<2\) or claim that this fixed-dimension threshold is optimal.

The sphere-shell propagation mechanism is classical Huygens geometry; compare [Littman, *J. Math. Mech.* 12 (1963), 55–68](https://doi.org/10.1512/iumj.1963.12.12004) for failure of \(L^p\) Cauchy-data propagation, and [Sogge, *JEDP* (1993), §1](https://www.numdam.org/item/JEDP_1993____A15_0.pdf#page=2) for the classical sharp fixed-time Fourier integral context. These are not the stated compactly supported space-time coercivity inequality. The following proof uses the elementary radial intertwining and a time cutoff to test exactly that inequality.

Put \(\Box_d=\partial_t^2-\Delta_x\) on \(\mathbb R^{1+d}\), \(d=2m+1\), and \(r=|x|\). Choose a real even \(\varphi\in C_c^\infty((-1,1))\) equal to \(r^{2m}\) near \(0\). For \(0<\epsilon<1/4\) define
\[
 w_\epsilon(t,r)=\frac12\left[\varphi\bigl((r-t)/\epsilon\bigr)+\varphi\bigl((r+t)/\epsilon\bigr)\right],
 \qquad
 v_\epsilon(t,x)= (r^{-1}\partial_r)^m w_\epsilon(t,r)\big|_{r=|x|}.
\]
The one-dimensional wave \(w_\epsilon\) is even in \(r\). The operator \(A=r^{-1}\partial_r\) acts smoothly on even functions, as \(Ah(t,r)=\int_0^1\partial_r^2h(t,sr)\,ds\), so \(v_\epsilon\) is smooth at the axis as well (an even smooth radial profile defines a smooth radial function by its even Taylor expansions). For \(D_k=\partial_r^2+(k-1)r^{-1}\partial_r\), direct differentiation yields \(D_{k+2}A=AD_k\). Since \((\partial_t^2-D_1)w_\epsilon=0\), raising the dimension \(m\) times gives \(\Box_d v_\epsilon=0\) for \(r>0\), hence everywhere by smoothness. Its support obeys \(||x|-|t||\le\epsilon\).

Take a real smooth time cutoff \(\chi=1\) on \([-1,1]\), supported in \((-2,2)\), and \(u_\epsilon=\chi v_\epsilon\). These functions are in \(C_c^\infty\) of one fixed bounded space-time cylinder. They obey \(v_\epsilon(t,x)=\epsilon^{-2m}v_1(t/\epsilon,x/\epsilon)\) exactly. Since \(v_1(0,0)=2^m m!\ne0\), on an \(\epsilon\)-scaled neighborhood of the focus there is a magnitude \(\gtrsim\epsilon^{-2m}\), in volume \(\gtrsim\epsilon^{d+1}\); here the time cutoff is one. Consequently
\[
 \|u_\epsilon\|_{L^p(\mathbb R^{1+d})}
       \gtrsim \epsilon^{-2m+(d+1)/p}.
\]
On the other hand
\(\Box_d u_\epsilon=2\chi' \partial_t v_\epsilon+\chi''v_\epsilon\).
Both terms are supported where \(1\le |t|\le2\) and \(||x|-|t||\le\epsilon\), a set of space-time volume at most \(C_d\epsilon\). Here \(r\) is bounded away from zero; the \(m\) radial derivatives in \(A^m\) give \(|v_\epsilon|\le C\epsilon^{-m}\) and at most one further time derivative gives \(|\partial_t v_\epsilon|\le C\epsilon^{-m-1}\). Thus
\[
 \|\Box_d u_\epsilon\|_{L^p(\mathbb R^{1+d})}
       \lesssim \epsilon^{-m-1+1/p},\qquad
 \frac{\|u_\epsilon\|_p}{\|\Box_d u_\epsilon\|_p}
       \gtrsim \epsilon^{-(m-1)+d/p}\longrightarrow\infty
       \quad\bigl(p>d/(m-1)\bigr).
\]
For \(p=\infty\) the same pointwise estimates have \(1/p=0\). Translate and isotropically shrink this one fixed containing cylinder into any given open ball in \(\Omega\). The ratio changes by only the square of the fixed shrinkage factor since \(\Box_d\) is homogeneous of order two. For every fixed \(p>2\) an integer \(m\) with \(m(p-2)>p+1\) suffices. If desired, the same constant-coefficient counterexample works in all larger ambient dimensions by taking the operator to ignore the new variables and tensoring the test with one fixed smooth compactly supported bump in them.
