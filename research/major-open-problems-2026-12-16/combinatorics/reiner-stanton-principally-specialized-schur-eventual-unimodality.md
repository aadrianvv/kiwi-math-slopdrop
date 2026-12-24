# Eventual centered unimodality for principally specialized Schur functions

For a nonempty partition \(\lambda\) let \(k=|\lambda|\), \(\beta_\lambda=\sum_i(i-1)\lambda_i\), and
\[
S_{\lambda,a}(q)=s_\lambda(1,q,\ldots,q^a),\qquad
H_\lambda(q)=(1-q)\prod_{x\in\lambda}(1-q^{h(x)})^{-1}.
\]
Here \(h(x)\) is the hook length of cell \(x\). The specialization is nonzero for \(a\ge\ell(\lambda)-1\), is symmetric about \(ka/2\), and has lowest degree \(\beta_\lambda\), with coefficient one there.

**Theorem.** Fix partitions \(\lambda,\mu\) with \(k=|\lambda|\ge5\) and \(1\le r=|\mu|<k\). There are integers \(A,J\), depending only on the two shapes, such that for all integers \(a\ge A\) and \(b\ge\ell(\mu)-1\) with
\[
s=(ka-rb)/2\in\mathbb Z_{\ge0},\qquad \tau=s+\beta_\mu-\beta_\lambda,
\]
the polynomial \(S_{\lambda,a}-q^sS_{\mu,b}\) is nonnegative and unimodal if and only if
\[
\tau\ge0\quad\text{and}\quad
[q^j]\{H_\lambda-q^\tau H_\mu\}\ge0\quad (0\le j<J). \tag{1}
\]
All the stable differences in (1) are automatically nonnegative for \(j\ge J,\ \tau\ge0\). In particular, with equal specialization widths \(b=a\), the centered difference is nonnegative and unimodal for all sufficiently large \(a\) for which the shift is integral, regardless of shape inclusion.

The equal-width consequence confirms the explicit asymptotic observation in [Reiner–Stanton, *Unimodality of Differences of Specialized Schur Functions*, Remarks after Theorem 8, item 3, printed p. 104 (1998)](https://link.springer.com/content/pdf/10.1023/A%3A1008623312887.pdf#page=14) in all three examples and for every pair of fixed shapes differing in size by two with \(|\lambda|\ge5\), not just their stated parity/shape cases. It makes no finite-width claim, nor does it address their separate poset or KOH conjectures. The Gaussian result is the one-row case. [Koutschan–Uncu–Wong, §4 and Corollary 14](https://arxiv.org/pdf/2302.04067#page=8) proved the Gaussian Stanley–Zanello ranks 6 and 7 by computer algebra; their §5 discusses strict unimodality of generalized Gaussians. [Stanley–Zanello (2016)](https://arxiv.org/pdf/1503.06367) give prior asymptotics of ordinary Gaussian coefficients and their central first differences.

## 1. The shape-dependent spline expansion

Write \(c(x)\) for the column number minus the row number of a cell. The hook-content formula gives
\[
F_{\lambda,a}(q):=q^{-\beta_\lambda}S_{\lambda,a}(q)
 =\frac{\prod_{x\in\lambda}(1-q^{a+1+c(x)})}
        {\prod_{x\in\lambda}(1-q^{h(x)})}.
\]
The numerator exponents are all positive when \(a\ge\ell(\lambda)-1\). Symmetry of \(S_{\lambda,a}\) about \(ka/2\) follows directly by replacing every variable by its reciprocal, reversing, and factoring out \(q^{-a}\) from each variable, using homogeneity.

For any integer \(d>1\), at most \(\lfloor k/d\rfloor\) hooks are divisible by \(d\). Here is a short proof. Set \(\ell=\ell(\lambda)\) and \(B=\{\lambda_i+\ell-i:1\le i\le\ell\}\). The hooks of row \(i\) are the differences \(u-v>0\) between \(u=\lambda_i+\ell-i\in B\) and \(v\in\mathbb Z_{\ge0}\setminus B\). In fact the cell in column \(j\) has \(v=j+\ell-\lambda_j'-1\); it is not in \(B\) by separating rows above and below \(\lambda_j'\), and the \(\lambda_i\) such \(v\)'s form the entire set of holes below \(u\) by their number. Hooks divisible by \(d\) are therefore the bead-hole pairs of the same residue modulo \(d\). Moving all beads to the lowest available positions in their own residue classes decreases their sum by \(d\) times this number of pairs. The packed sum is at least \(\ell(\ell-1)/2\) and the original sum is \(\ell(\ell-1)/2+k\), proving the bound.

Set
\[
\eta_k=\max(k-4,\lfloor k/2\rfloor-1),\quad
\kappa_\lambda=\tfrac12\Bigl(\sum_{x\in\lambda}h(x)-1\Bigr),\quad
M_\lambda=a+1+\tfrac1k\sum_{x\in\lambda}c(x).
\]
For \(k\ge4\), Laurent expansion at \(q=1\) gives the first two poles of \(H_\lambda\) as
\[
\frac{1+\tfrac12\sum_x(h(x)-1)(1-q)}{(\prod_x h(x))(1-q)^{k-1}}.
\]
As in the ordinary Gaussian case their coefficient terms are exactly matched in degrees \(k-2,k-3\) by \((j+\kappa_\lambda)^{k-2}/[(k-2)!\prod_xh(x)]\). The other poles have order at most \(\lfloor k/2\rfloor\) by the hook bound. For all integer \(j\), with negative-index coefficients zero, this gives
\[
[q^j]H_\lambda(q)=
  \frac{(j+\kappa_\lambda)_+^{k-2}}{(k-2)!\prod_x h(x)}
    + O_\lambda\!\left((1+j_+)^{\eta_k}\right). \tag{2}
\]
At \(j<0\) the positive part in (2) is bounded, so the extension to such indices is harmless.

Let \(A_{\lambda,a}(j)=[q^j] (1-q)F_{\lambda,a}(q)\). Write \(g_k\) for the density of a sum of \(k\) independent uniforms on \([0,1]\). Uniformly on the left half \(0\le j\le ka/2-\beta_\lambda\),
\[
A_{\lambda,a}(j)=
   \frac{M_\lambda^{k-2}}{\prod_x h(x)}\,
     g_k'\!\left(\frac{j+\kappa_\lambda}{M_\lambda}\right)
     + O_\lambda((1+a)^{\eta_k})\qquad(k\ge4). \tag{3}
\]
To derive (3), expand the numerator by subsets of cells and insert (2). A subset of size \(h\) gives a shift \(hM_\lambda+\delta_I\), where \(\delta_I\) is bounded in terms of the shape and \(\sum_{|I|=h}\delta_I=0\). Taylor expansion of \(t_+^{k-2}\) cancels this linear correction and leaves \(O_\lambda((1+a)^{k-4})\), using Lipschitz continuity of its derivative on the relevant interval of length \(O_\lambda(1+a)\). The resulting sum is \((k-2)!\,g_k'\) by the inclusion–exclusion formula for the volume of the part of a unit cube below a coordinate-sum hyperplane, differentiated twice.

The identity responsible for midpoint positivity is
\[
kM_\lambda/2-\bigl(j+\kappa_\lambda\bigr)
   =(ka/2-\beta_\lambda-j)+1/2. \tag{4}
\]
Indeed \(\sum_x c(x)=\beta_{\lambda'}-\beta_\lambda\) by summing row and column offsets, while the sum of hook lengths is \(k+\beta_\lambda+\beta_{\lambda'}\) by summing legs and arms.

For clarity, the spline derivative is strictly positive on \(0<t<k/2\), and \(g_k''(k/2)<0\) for \(k\ge4\): start with the triangular density \(g_2\) and use \(g_k'(t)=g_{k-1}(t)-g_{k-1}(t-1)\), symmetry and strict increase of the smaller density up to its center. Differentiating this recurrence at \(k/2\) gives \(-2g_{k-1}'((k-2)/2)<0\). Consequently \(g_k'(t)\) is bounded below by a positive constant times \(k/2-t\) on \([1/3,k/2]\), and is bounded above by a constant times \(k/2-t\) on \([0,k/2]\) by the Lipschitz bound. Writing \(d=ka/2-\beta_\lambda-j\), (3)–(4) show that for \(k\ge5\), all large \(a\) and \(a/2<j\le ka/2-\beta_\lambda\),
\[
A_{\lambda,a}(j)\gg_\lambda (1+d)a^{k-3}. \tag{5}
\]
For the second shape of size \(r\ge4\) they also give
\[
A_{\mu,b}(u)\ll_\mu\bigl(1+rb/2-\beta_\mu-u\bigr)(1+b)^{r-3}
\quad(0\le u\le rb/2-\beta_\mu), \tag{6}
\]
where the implied upper bound holds for bounded \(b\) too, enlarging its constant, and \(\eta_r\le r-3\).

## 2. Only initial coefficients can obstruct

If \(\tau<0\), the first nonzero coefficient of the difference comes from the negative term, so nonnegativity fails. For \(\tau\ge0\) divide by \(q^{\beta_\lambda}\). The two terms now have common center \(ka/2-\beta_\lambda\). Their left first-difference comparison is \(A_{\lambda,a}(j)\ge A_{\mu,b}(j-\tau)\), for all integer indices from 0 through that center.

In the range of (5), the second term vanishes if \(j-\tau<0\); otherwise it has distance to its center exactly \(d\) by the centering identity. Since \(b\le ka/r\), (6) bounds it by \(O_{\lambda,\mu}((1+d)(1+a)^{r-3})\) for \(r\ge4\), which is absorbed in (5). For \(r=2,3\) the elementary bound \(O((1+j)^{r-2})\), hence \(O_\lambda(1+a)\), suffices. Indeed cancel one hook of size 1 in \(H_\mu\), choose all but one multiplicity in the remaining product, and bound each term of the finite numerator expansion in that way. For \(r=1\) the remaining denominator is empty, and the first difference is the coefficient sequence of \(1-q^{b+1}\), bounded by one.

For \(0\le j\le a/2\) the first numerator has no effect once \(a\) is large. In that range (2) bounds \(A_{\lambda,a}(j)\) below by a positive constant times \(j^{k-2}\) for all \(j\ge J\) for some finite \(J\). The same elementary counting from the second numerator bounds the other term in absolute value by \(O_\mu((1+j)^{\max(r-2,0)})\). This proves the comparison for all such \(j\ge J\), and also proves the asserted automatic stable inequalities for \(j\ge J\).

The remaining indices have \(0\le j<J\). If \(\tau\ge J\), the second term is inactive there. Otherwise \(0\le\tau<J\) forces \(s=\tau+\beta_\lambda-\beta_\mu\) bounded; consequently \(b=(ka-2s)/r\) tends to infinity uniformly as \(a\) increases. Both numerators are then inactive in these tested indices, so the comparison is exactly (1). This proves the criterion and its equal-width consequence because \(\tau\to+\infty\) in the equal-width case.

As another consequence of the same estimates, for every fixed \(\lambda\) of size at least five the normalized specialization \(F_{\lambda,a}\) has all its left first differences strictly positive once \(a\) is large, except the first step at degree 1 for a rectangular shape. The bulk follows from (3)–(5), and at the bounded edge the differences are the coefficients of \(H_\lambda\). A nonrectangle has at least two removable corners, so after canceling a hook 1 there remains a part of size 1. A rectangle with at least five cells has one hook 1 and hooks of sizes 2 and 3, so the coefficient at 1 vanishes and all coefficients at degrees at least 2 are positive. The symmetry-mandated central equality in odd degree is not counted as a left first difference. This is a fixed-shape, growing-alphabet result, not a uniform assertion when the shape varies.
