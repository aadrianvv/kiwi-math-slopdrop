# Reich's Halpern question: every nonsmooth space fails, including almost-Euclidean uniformly convex planes

This gives a negative answer to Reich’s question and an exact finite-dimensional criterion. No classification of infinite-dimensional smooth spaces is claimed.

Reich's [Some problems and results in fixed point theory](https://doi.org/10.1090/conm/021/729515), Contemporary Mathematics **21** (1983), 179–187, Problem 6, asks for a weight sequence (allowed to depend on the Banach space \(X\)) such that Halpern iteration converges to a fixed point of every nonexpansive map of every weakly compact convex subset of \(X\) having the fixed point property, from every anchor. The exact question is reproduced in [Kohlenbach–Leuştean, *Effective metastability of Halpern iterates*, p. 5 of author PDF](https://www2.mathematik.tu-darmstadt.de/~kohlenbach/Kohlenbach%2BLeustean-revised-2011-11-17.pdf#page=5) and [Schade–Kohlenbach, 2012, §3](https://link.springer.com/article/10.1186/1687-1812-2012-191). We write \(x_0=u\) and \(x_n=\lambda_n u+(1-\lambda_n)T x_{n-1}\), \(n\ge1\). We allow every \(\lambda_n\in[0,1]\), not only strictly interior weights.

**Theorem.** In any nonsmooth real Banach space \(X\) there is one compact convex planar set \(C\subset X\), independent of the proposed weight sequence, such that for every sequence \((\lambda_n)_{n\ge1}\) in \([0,1]\) there are a single nonexpansive map \(T:C\to C\) and \(u\in C\) for which the iteration does not converge to a fixed point. The set \(C\) has the fixed point property. If \(\lambda_n\to0\) and \(\sum_n\lambda_n=\infty\), the map can have an entire fixed point segment, and the iterates can satisfy \(\|x_n-Tx_n\|\to0\) but have two distinct fixed point subsequential limits.

For finite-dimensional real Banach spaces the existence of Reich's universal weights is therefore equivalent to smoothness of the norm. Failure occurs even in uniformly convex two-dimensional spaces with Banach–Mazur distance to Euclidean space arbitrarily close to one.

## 1. The planar set and inadmissible weights

Choose a unit vector \(e\in X\) with distinct norm-one supporting functionals \(\ell_+,\ell_-\) satisfying \(\ell_+(e)=\ell_-(e)=1\). From a vector on which they differ, subtract a multiple of \(e\) so as to obtain a vector \(v\) with \(\ell_\pm(v)=\pm a\), where \(a>0\). Thus, for all real \(r,y\),
\[
 \|re+yv\|\ \ge\ \max(|r+ay|,|r-ay|)=|r|+a|y|.
 \tag{1}
\]
Take \(C\) to be the closed unit ball of \(\operatorname{span}\{e,v\}\). It is compact, and every continuous self-map has a fixed point by Brouwer.

If \(\lambda_n\) does not tend to zero, use \(T\equiv0\) and \(u=e\). The iterates \(\lambda_n e\) fail to tend to the unique fixed point.

Suppose \(\lambda_n\to0\) and \(\sum_n\lambda_n<\infty\). Use \(u=e\), so the maps considered here have all iterates on the \(e\)-axis. The map \(T_1(re+yv)=-re\) is nonexpansive by (1), and has unique fixed point 0. Write its scalar iterates as \(s_n\). We are done if \(s_n\) does not tend to zero. Otherwise put \(n_0=0\) if there is no \(\lambda_n=1\), or let \(n_0\) be the last such index; in either case \(s_{n_0}=1\). After \(n_0\) the orbit remains in \(\{1,-1\}\) until the first index \(m\) with incoming value \(s_{m-1}=1\) and \(0<\lambda_m<1\). Indeed, an incoming \(1\) with weight zero sends to \(-1\), and an incoming \(-1\) sends to \(1\) for any weight. Such \(m\) exists since \(s_n\to0\). At \(m\) the orbit enters \((-1,1)\) and, since subsequent weights are less than one, stays in that open interval. Thus \(M=\sup_{n\ge m}|s_n|<1\).

Pick \(r_*\in(0,1)\) so close to one that \(M+1-r_*<r_*\). Instead of \(T_1\) use the nonexpansive self-map
\[
 T_*(re+yv)=-\operatorname{clip}_{[-r_*,r_*]}(r)e .
\]
Its only fixed point is zero. Write \(s_n^*\) for its scalar orbit. It also starts at \(s_{n_0}^*=1\) after the last reset. Between \(n_0\) and \(m\), whenever the original orbit is \(-1\) the new orbit is \(-r_*\), and whenever the original orbit is \(1\) the new orbit is at least \(r_*\), by the same two update rules. At \(m\) the difference is
\[
 s_m^*-s_m=(1-\lambda_m)(1-r_*)>0.
\]
Thereafter clipping is never active: induction gives \(|s_n^*-s_n|\le 1-r_*\) and hence \(|s_n^*|\le M+1-r_*<r_*\) for \(n\ge m\). The difference at each next step is multiplied by \(-(1-\lambda_{n+1})\). Its absolute value tends to a strictly positive number, since all these weights are less than one and summable. In particular \(s_n^*\) does not tend to the fixed point. This paragraph also works on the unit interval itself.

## 2. Arbitrary admissible weights: a single nonlinear shear

Assume now \(\lambda_n\to0\) and \(\sum_n\lambda_n=\infty\). Set \(L=\|v\|\) and \(c=a/(4L)\), so \(0<c\le1/4\). Choose disjoint increasing finite blocks \([N_j,M_j)\) of positive indices with
\[
 \sum_{n=N_j}^{M_j-1}\lambda_n\ge j+1,\qquad
 \{\lambda_n>0:N_j\le n<M_j\}\subset[A_j,B_j],\qquad
 B_{j+1}\le A_j/4 .
 \tag{2}
\]
In the middle expression the braces mean the set of positive values of \(\lambda_n\) in the block. To construct the blocks, start with any \(B_1\in(0,1)\); given \(B_j\), choose \(N_j\) after all previous blocks so that all remaining weights are at most \(B_j\), then choose \(M_j\) by the divergent sum. Take \(A_j\) to be half the least positive weight in the block and \(B_{j+1}=A_j/4\).

Define \(h(t)=(-1)^jct\) for \(t\in[A_j,B_j]\); interpolate linearly in the intervening gaps, continue the line of the first band above \(B_1\), and set \(h(t)=0\) for \(t\le0\). Then \(|h(t)|\le ct\) on the positive half-line, since the cone between the two lines \(\pm ct\) is convex. A gap between \(B_{j+1}\) and \(A_j\) has slope in absolute value at most
\[
 c\,\frac{A_j+B_{j+1}}{A_j-B_{j+1}}\le 5c/3 .
\]
The only possible accumulation of breakpoints is zero, where the cone bound gives continuity. Consequently \(h\) is globally \(5c/3\)-Lipschitz. Set \(g(y)=h(Ly)\); this has Lipschitz constant at most \(a\). Define one map, fixed for the duration of the entire iteration, by
\[
 T(re+yv)=(r+g(y))e .
\]
By (1) and the Lipschitz bound this is nonexpansive on the plane. Since \(T(0)=0\), it maps \(C\) to \(C\). Its fixed point set in \(C\) is exactly \([-1,1]e\).

Use \(u=v/L\) as anchor. Write \(x_n=r_ne+y_nv\), so \(y_n=\lambda_n/L\) for every \(n\ge1\), and
\[
 r_{n+1}=(1-\lambda_{n+1})\bigl(r_n+h(\lambda_n)\bigr).
 \tag{3}
\]
We give the precise estimate accounting for the one-index offset in (3); in particular no variation or monotonicity condition on the weights is hidden. For a block of input indices \(a_0\le n<b_0\), set \(w_n=\prod_{k=n+2}^{b_0}(1-\lambda_k)\), \(P=\prod_{k=a_0+1}^{b_0}(1-\lambda_k)\), and \(\delta=\sup_{k\ge a_0}\lambda_k\). Then the \(w_n\) are nondecreasing, \(w_{b_0-1}=1\), and
\[
 \sum_n w_n\lambda_{n+1}=1-P,\qquad
 \left|\sum_n w_n(\lambda_n-\lambda_{n+1})\right|\le\delta .
\]
In the second formula, summation by parts gives a positive weighted combination of weights with coefficients \(w_{a_0},w_n-w_{n-1}\) totaling one, minus \(\lambda_{b_0}\); both terms lie in \([0,\delta]\). Also \(\sum_n w_n\lambda_n\lambda_{n+1}\le\delta\). It follows that
\[
 \left|\sum_n w_n(1-\lambda_{n+1})\lambda_n-(1-P)\right|\le2\delta .
 \tag{4}
\]
Apply (4) to \([N_j,M_j)\). Its \(P\) is at most \(e^{-j}\) by (2), after shifting one index and losing at most one unit from the sum. Every nonzero input to \(h\) in that block has sign rule \(h(\lambda_n)=(-1)^jc\lambda_n\), and the same identity holds for zeros. Unrolling (3) and using \(|r_{N_j}|\le1\) shows
\[
 r_{M_j}=(-1)^j c+o(1).
\]
Since \(y_{M_j}\to0\), the even and odd blocks give two distinct limits \(ce\) and \(-ce\), both fixed by \(T\). Finally, \(\|x_n-Tx_n\|\le L|y_n|+|g(y_n)|\to0\). This proves the claimed negative.

## 3. Exact finite-dimensional scope and priority

In finite dimension, smoothness of the norm implies uniform smoothness: the unique support functional at a unit vector continuously varies with the vector, by compactness of the dual unit sphere and uniqueness, and the resulting first-order estimate is uniform on the sphere. The known uniformly smooth Halpern convergence theorem [Xu, *Iterative algorithms for nonlinear operators*, JLMS **66** (2002), Theorem 3.1](https://doi.org/10.1112/S0024610702003332) applies with \(\lambda_n=1/(n+1)\), which tends to zero, has divergent sum, and satisfies \((\lambda_n-\lambda_{n-1})/\lambda_n\to0\). It works for all nonexpansive self-maps with nonempty fixed set of a closed convex subset of a uniformly smooth Banach space. This positive direction is entirely prior. The new negative proves the converse for finite-dimensional \(X\). The space with norm
\[
 \|(r,y)\|_\varepsilon=\sqrt{r^2+y^2}+\varepsilon |y|
\]
has a strictly convex norm, hence is uniformly convex in finite dimension, and is nonsmooth at \((1,0)\). Its distortion from the Euclidean norm is at most \(1+\varepsilon\), giving the asserted examples.

The exact dated posing is Reich 1983 Problem 6, as quoted in the two papers above. Kohlenbach–Leuştean distinguish it from the related 1977 problem about existence of a deterministic formula in Hilbert space, and survey the known positive results; in particular this argument does not revisit Wittmann's or Xu's smooth-setting theorems. Nonexpansive maps that defeat one prescribed weight rule by violating standard weight assumptions, and modern lower bounds for the fixed point residual in Hilbert space, do not give the admissible-weight obstruction here (which has residual tending to zero). The paper entitled *A counterexample to Reich's fixed point problem* concerns the different fixed point existence question for multivalued contractions. A targeted search for the nonsmooth/finite-dimensional universal-weight obstruction, including almost-Euclidean uniformly convex planes, did not locate an exact prior result; the priority check should remain qualified. No classification of infinite-dimensional smooth spaces is claimed.
