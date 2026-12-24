# Finite branching with Nevanlinna exceptional sets

Research draft. This is a variant of [the first-order proof](PROOF.md), not a second claim about Malmquist's original theorem. It also accommodates the growth-field convention of [Kecker, Definition 5.3 and Theorem 5.4](https://discovery.ucl.ac.uk/id/eprint/1458551/2/PhDthesisTK_final.pdf#page=55). Kecker treats the explicit rational right-hand side and mentions the admissible extension of the implicit theorem as future work [after Theorem 5.6](https://discovery.ucl.ac.uk/id/eprint/1458551/2/PhDthesisTK_final.pdf#page=60).

Use $\mathcal M,\mathcal L,D$ and the normalized $T=m+N$ of the first-order proof. Write $O_\circ$ or $o_\circ$ if the estimate need only hold off a set of radii of finite linear measure. The exceptional set can depend on the estimate. Define $K$ by either of the following conventions:

* $K=\{u\in\mathcal L:T(r,u)=O_\circ(\varphi(r))\}$, where $\log r=O(\varphi(r))$;
* $K=\{u\in\mathcal L:T(r,u)=o_\circ(\varphi(r))\}$, where $\log r=o(\varphi(r))$.

Here $\varphi$ is positive on $[2,\infty)$ and need not satisfy a local growth or continuity condition.

**Claim.** In both conventions $K$ is an algebraically closed differential field in $\mathcal L$ and the theorem of the first-order proof holds with this $K$. In particular, for a solution $y\notin K$ of an implicit first-order algebraic differential equation over $K$, the field $A=K(y,Dy)$ contains a one-variable Fuchsian subfield $F/K$ with
$$
 [A:F]\le [\mathcal M K(y):\mathcal M K]\le [\mathcal M(y):\mathcal M].
$$

**Proof.** Algebraic closure and conjugation invariance follow from the height bounds in §1 there. For the logarithmic derivative use $J$ in the proof of (3) there and
$$
 I(r)=\int_0^r J(v)\,dv/v\ \lesssim_u\ 1+T(r,u)
$$
for a fixed nonconstant $u$. The two nondecreasing functions are locally absolutely continuous for positive radii, by area integration. For $B=I,J$ one has $B'\le(1+B)^2$ outside a set of finite length by integrating the derivative of $-1/(1+B)$. Thus $J=rI'\le r(1+I)^2$ there and the circular mean over the sheets of $w(u)|Du|^2$ is
$$
 \frac{J'}{2\pi r}\ \lesssim_u\ r(1+T(r,u))^4.
$$
As in §1, Jensen's inequality now gives
$$
 m(r,Du/u)=O_\circ(1+\log r+\log^+T(r,u)).
 \tag{A}
$$
Also $N(r,Du)\lesssim_u 1+T(r,u)$. Indeed a pole contributes at most its order plus the local ramification index; at finite values, only branch points of $u$ can contribute, at most their index. On the minimal cover the integrated count of the latter base points is $O_u(1+T(r,u))$ by the poles and discriminant zeros of the minimal polynomial, using §1. Hence
$$
 T(r,Du)=O_\circ(1+\log r+T(r,u)).
 \tag{B}
$$
This proves differential closure in both cases.

Here are the details of the changes in §§1–4 of that proof. A *small error* means $O_\circ(\varphi)$ or $o_\circ(\varphi)$ according to the convention chosen. Every term $O(\varphi)$ coming from finitely many small coefficients or their exceptional base sets is replaced by a small error; this includes (2) and the estimates for each **fixed** size of auxiliary polynomial. Exceptional **radii** for such estimates are distinct from the discrete exceptional **base points** excluded in the local arguments.

Write $T(r)=T(r,y)$. As $y\notin K$, the algebraic-over-$\mathbb C(z)$ case is excluded and $T(r)/\log r\to\infty$. In the big-O case each set $\{r:T(r)\ge j\varphi(r)\}$, $j=1,2,\ldots$, has infinite outer length. In the little-o case $\{r:T(r)\ge c\varphi(r)\}$ has infinite outer length for some fixed $c>0$. Indeed the contrary would give the defining bound for $y$; for little-o use $c=1/j$ and take the union of tails of the finite-length covers with respective lengths less than $2^{-j}$.

For the contradiction in §4 fix the candidate $h$ there first. Choose $r_j\to\infty$ in the indicated sets, avoiding the finite-length exceptions for all estimates with this $h$, for all fixed data, and for each of the first $j$ sizes of auxiliary polynomial in §3. Only finitely many estimates are needed at each stage. All the indicated small errors, each for fixed data or fixed size, are $o(T(r_j))$ on this sequence. Thus (2) in both directions gives comparability of $T(r_j,h)$ and $T(r_j)$ and (A) gives $m(r_j,Dh/h)=o(T(r_j))$. These are the required consequences of (4); the literal requirement $\varphi=o(T)$ is unnecessary in the little-o convention. In (6) first let $j\to\infty$ at every fixed auxiliary size, then let that size tend to infinity. The same contradiction proves regularity. Sections 5–6 are algebraic and unchanged. This proves the claim.

The degree conclusions of §7 likewise hold over this coefficient field. In the elliptic case one may also use the alternative form of the relation linear in $Dw$ rather than in $Dy$: the minimal polynomial of $y$ over $F=K(w,Dw)$ has degree at most $[\mathcal M(y):\mathcal M]$ and its coefficients are linear combinations of $1,Dw$ over $K(w)$. A monic relation of the desired degree is obtained by multiplying by a power of the polynomial variable if needed.
