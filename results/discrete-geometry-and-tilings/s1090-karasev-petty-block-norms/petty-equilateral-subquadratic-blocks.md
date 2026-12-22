# An explicit subquadratic Petty range for Euclidean block sums

A companion to *Petty simplices in radial block norms*. Research draft, 17 December 2026. This uses a simplex fixed-point argument instead of the monotone scalar equation, which need not hold below \(p=2\).

**Theorem.** Let \(1<p<2\), let \(n_i\ge1\) be finitely many Euclidean block dimensions, and put \(n=\sum_i n_i\). If
\[
 2^{2/p-1}\le 1+\frac1{n_i}\qquad\text{for every }i, \tag{1}
\]
then the \(\ell_p\)-sum of these blocks has an affinely independent \(n+1\)-point equilateral set, with surjective distance differential. Thus the result is stable under every sufficiently small arbitrary norm perturbation. For example, all sums of blocks of dimension at most two are covered when \(p\ge2/\log_2 3\), and all blocks up to dimension three when \(p\ge2/\log_2(8/3)\). This is not a claim for arbitrary \(L_p\) subspaces.

Let \(R=2^{-1/p}\) and let \(r_i=\sqrt{(n_i-1)/(2n_i)}\), the radius of the \(n_i\)-point regular unit-edge simplex in the horizontal hyperplane of block \(i\) (zero for a singleton). Set \(a=2^{2/p-1}\), \(\kappa=a-1>0\). The height \(s_i=\sqrt{R^2-r_i^2}\) is well-defined and positive under (1), since
\[
 \frac{s_i^2}{R^2}-\kappa^2=a(1+1/n_i-a)\ge0.
\]
As in the companion, place each horizontal simplex at its own axial height \(s_i\), with all other blocks zero. This gives \(n\) unit-equidistant points.

The following elementary inequality is sharp for the positivity mechanism:
\[
 \sup_{x>0}\frac{(1+x^p)^{2/p}-1-x^2}{2x}=2^{2/p-1}-1=\kappa. \tag{2}
\]
Indeed with \(x=e^t\) the quotient is \(2^{2/p-1}\cosh(pt/2)^{2/p}-\cosh t\), an even function. For \(t>0\), put \(u=pt/2\) and \(\beta=2/p\in(1,2)\). Its derivative is
\[
 (2\cosh u)^{\beta-1}\sinh u-\sinh(\beta u)\le0.
\]
This follows from concavity of \(v\mapsto\log\sinh(vu)\) on \(v>0\), interpolating at \(1,2\) and using \(\sinh(2u)=2\sinh u\cosh u\). Evaluation at \(t=0\) proves (2).

For real \(u_i\ge0\) write
\[
 F_i(u_i)=\big(r_i^2+(s_i+u_i)^2\big)^{p/2}-u_i^p.
\]
Since \(s_i/R\ge\kappa\), inequality (2) with \(x=u_i/R\) gives \(F_i(u_i)\ge R^p=1/2\), with equality at \(u_i=0\) (possibly also at \(u_i=R\) on the parameter boundary). We only need this bound, not monotonicity. Put \(v_i=u_i^p\) and \(\Delta=\{v_i\ge0,\ \sum_i v_i\le1/2\}\). The equation for a last point with axial coordinates \(-u_i\) to have all distances one is \(G_i(v)=0\), where
\[
 G_i(v)=F_i(v_i^{1/p})+\sum_j v_j-1.
\]
Let \(P_\Delta\) be Euclidean nearest-point projection. Brouwer gives a fixed point of \(v\mapsto P_\Delta(v-G(v))\); equivalently \(G(v)\cdot(y-v)\ge0\) for every \(y\in\Delta\). If \(\sum_i v_i<1/2\) and \(v_i=0\) for any \(i\), then \(G_i(v)<0\), contradicting the inequality tested at \(v+\epsilon e_i\). Otherwise at \(\sum_i v_i<1/2\) the point is interior, forcing \(G=0\). At \(\sum_i v_i=1/2\), all the \(G_i\) are nonnegative; testing at \(y=0\) gives \(G_i=0\) for every \(i\) with \(v_i>0\), and for \(v_i=0\) the desired equality holds directly. This proves existence including condition (1) at equality.

The affine independence and full stress argument from the companion apply word for word: the block heights are positive, and the only derivatives used are of the actual \(\ell_p\)-sum of Euclidean norms, continuously differentiable for \(p>1\). If a coordinate \(u_i=0\), the corresponding off-block axial coefficient \(u_i^{p-1}\) in that proof is zero rather than positive, but the own-block axial coefficient \(A_i'\) remains strictly positive, which is all that forcing the apex stress zero requires. The local inverse/Brouwer perturbation argument is consequently unchanged. The Euclidean block family is as in [Chen–Gui–Tang–Xiong (2022)](https://arxiv.org/abs/2009.12512); their results there are upper bounds, and the [2026 \(L_p\)-subspace preprint](https://www.preprints.org/manuscript/202610.2426) addresses \(2\le p\le4\), not this subquadratic range.
