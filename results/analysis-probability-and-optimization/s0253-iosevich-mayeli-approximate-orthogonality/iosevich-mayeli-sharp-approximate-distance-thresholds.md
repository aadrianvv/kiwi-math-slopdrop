# Sharp long-distance lattice rigidity in curved norms

**Scope.** This is a purely metric theorem. The Fourier repair of Iosevich–Mayeli is treated separately. Let \(N\) be a \(C^3\) norm off the origin on a finite-dimensional real space, with \(D^2N(v)\) positive definite on \(\ker DN(v)\) for every \(N(v)=1\). Fix \(h>0\), \(s\in\mathbb R/h\mathbb Z\), and an unbounded set \(A\). All pair asymptotics below are uniform over \(a,b\in A\) with \(r=N(a-b)\to\infty\); no short-distance assumption is imposed. Write \(E_s(r)=\operatorname{dist}(r,s+h\mathbb Z)\).

**Theorem.** If \(s\ne0\), then \(E_s(r)=O(r^{-1/2})\) is impossible. In ambient dimension at least two, for every function \(g(r)\to\infty\) there is an unbounded uniformly separated set with no three collinear points and \(E_s(r)=O(g(r)/\sqrt r)\).

If \(s=0\), the estimate \(E_0(r)=O(r^{-1})\) holds exactly when, after translating one point to the origin, there is some \(v\) with \(N(v)=1\) such that all points \(a\in A\) have
\[
 t_a=DN(v)[a]\in h\mathbb Z,\qquad
 w_a=a-t_av\ \text{in a bounded subset of }\ker DN(v).
\tag{1}
\]
Put \(H=D^2N(v)\), \(W=\overline{\{w_a:a\in A\}}\), and \(W_\infty=\bigcap_{L>0}\overline{\{w_a:|t_a|\ge L\}}\). For every such representation,
\[
 \limsup_{N(a-b)\to\infty}N(a-b)E_0(N(a-b))
   =\frac12\max_{u\in W_\infty,\,w\in W}H[u-w,u-w].
\tag{2}
\]
In particular \(E_0(r)=o(r^{-1})\) holds precisely for subsets of quantized lines. In dimension at least two the bounded-tube conclusion fails at every slower envelope \(O(g(r)/r)\) with \(g(r)\to\infty\).

## 1. Anchors determine the asymptotic projection

Translate so \(0\in A\) and restrict the norm to the span \(S\) of \(A\). The derivative and Hessian restricted to \(S\) satisfy the same tangent condition. Take \(x_j\in A\) with \(r_j=N(x_j)\to\infty\) and \(v_j=x_j/r_j\to v\). Write \(\ell=DN(v)\), \(H=D^2N(v)\), and let \(C\) be an eventual all-pair error constant for the bound \(E_s(r)\le Cr^{-\gamma}\) with \(\gamma=1/2\) or \(\gamma=1\). For any fixed \(b\in A\),
\[
 N(x_j-b)-r_j=-DN(v_j)[b]+O_b(r_j^{-1})
 \quad\text{and}\quad
 \operatorname{dist}(N(x_j-b)-r_j,h\mathbb Z)
     \le C(N(x_j-b)^{-\gamma}+r_j^{-\gamma}).
\tag{3}
\]
The shifted phases cancel in the second assertion. The limit in the first assertion gives \(\ell(b)\in h\mathbb Z\); for large \(j\) the closest lattice point to the pinned difference in (3) is exactly \(-\ell(b)\). In particular
\[
 \limsup_j r_j^\gamma|N(x_j-b)-r_j+\ell(b)|\le 2C
 \quad\text{for every }b\in A.
\tag{4}
\]
The right side does not depend on the anchor, although the index from which the comparison holds may depend on it.

Choose a basis of \(S\) from \(A\), to deduce \(\|DN(v_j)-\ell\|_{S^*}=O(r_j^{-\gamma})\). The dual-normal map is locally bounded below on the unit sphere: the difference \(u=v_j-v\) has \(\ell(u)=O(\|u\|^2)\) because \(N(v_j)=N(v)=1\), and \(D^2N(v)[u,\cdot]\) is bounded below in norm on \(\ker\ell\cap S\) by positive definiteness there. Taylor expansion of \(DN\) now yields \(\|v_j-v\|=O(r_j^{-\gamma})\) (in dimension one the convergent unit directions eventually agree). Thus
\[
 t_j=\ell(x_j)\in h\mathbb Z,\quad t_j/r_j\to1,\qquad
 w_j=x_j-t_jv=O(r_j^{1-\gamma}),\quad \ell(w_j)=0.
\tag{5}
\]
Homogeneity gives \(\ell(v)=1\), \(H[v,\cdot]=0\), and, for \(t>0\), \(\ell(w)=0\), and \(\|w\|/t\) small,
\[
 N(tv+w)=t+\frac{H[w,w]}{2t}+O(\|w\|^3/t^2).
\tag{6}
\]

## 2. Nonzero phase, and sharpness

Use \(\gamma=1/2\) and pass to a subsequence so that \(w_j/\sqrt{r_j}\to u\in\ker\ell\). By (6), \(r_j-t_j\to H[u,u]/2\). Since \(t_j\in h\mathbb Z\) and \(E_s(r_j)\to0\), this limit is in \(s+h\mathbb Z\). Thus \(u\ne0\) for \(s\ne0\). Also (3) and Taylor expansion of \(DN\) at \(v\) give, for every fixed \(b\),
\[
 \sqrt{r_j}\,(N(x_j-b)-r_j+\ell(b))\longrightarrow -H[u,b].
\]
Here \(\sqrt{r_j}(v_j-v)\) differs from \(w_j/\sqrt{r_j}\) by a multiple of \(v\), annihilated by \(H\), and the quadratic remainder is \(O(r_j^{-1/2})\) after rescaling. By (4), \(|H[u,b]|\le2C\) for every \(b\in A\). This contradicts \(H[u,x_k]=H[u,w_k]\sim\sqrt{r_k}\,H[u,u]\) on the same subsequence. The use of a fixed \(b=x_k\) first, and \(k\to\infty\) only afterwards, is essential.

For sharpness take \(0<s<h\), a unit \(v\) and \(e\in\ker DN(v)\) with \(H[e,e]=1\). Put \(x_j=T_jv+\sqrt{2sT_j}\,e\) for \(T_j\in h\mathbb N\) with \(T_j\ge4T_{j-1}\), starting sufficiently large. For \(i<j\), with \(X=T_j-T_i\) and \(r=N(x_j-x_i)\asymp T_j\), (6) gives
\[
 r=X+s\,\frac{\sqrt{T_j}-\sqrt{T_i}}{\sqrt{T_j}+\sqrt{T_i}}+O(T_j^{-1/2}).
\]
The remainder is uniform in \(i,j\), and the pair error is at most \(C'(1+\sqrt{T_i})/\sqrt r\). Choose \(T_j\) so large that \(g(r)\ge1+\sqrt{T_{j-1}}\) for every \(r\ge cT_j\), where \(c>0\) is a uniform lower comparison constant. This works even for nonmonotone \(g\to\infty\). The points lie on a strictly concave graph in the \((v,e)\)-plane, and their longitudinal coordinates are separated.

## 3. Zero phase: bounded width and exact slack

Use \(\gamma=1\) in (5), and pass to a subsequence with \(w_j\to w_*\). For fixed \(b\in A\), (6) applied at \(x_j-b\) shows \(N(x_j-b)-(t_j-t_b)\to0\) and
\[
 r_j\,(N(x_j-b)-(t_j-t_b))\longrightarrow \tfrac12H[w_*-w_b,w_*-w_b].
\]
Since \(t_j-t_b\in h\mathbb Z\), it is eventually the closest lattice point. The pair error bound gives \(H[w_*-w_b,w_*-w_b]/2\le C\) for every \(b\); positivity on \(\ker\ell\) proves the global boundedness in (1).

Conversely, under (1), put \(q=|t_a-t_b|\in h\mathbb Z\). For all pairs of sufficiently large norm, \(q\to\infty\) uniformly, and (6), also applied after negation if necessary, gives
\[
 N(a-b)=q+\frac{H[w_a-w_b,w_a-w_b]}{2q}+O(q^{-2})
\tag{7}
\]
with uniform remainder. Hence \(q\) is the nearest lattice point and the large-pair error times \(N(a-b)\) equals \(H[w_a-w_b,w_a-w_b]/2+o(1)\). Along any sequence of long pairs at least one longitudinal coordinate diverges in absolute value after taking a subsequence, so all limit pairs of transverse coordinates lie in \(W_\infty\times W\) up to order. Conversely fix a point with transverse coordinate near a prescribed \(w\in W\) and pair it with points escaping longitudinally with transverse coordinates tending to a prescribed \(u\in W_\infty\). Then let the first approximation improve. This proves (2). Both compact sets are nonempty; since \(W_\infty\subset W\), the maximum is zero exactly when \(W\) is a singleton, giving the line assertion.

To show failure of (1) at every weaker envelope, take \(x_j=T_jv+je\) with fixed nonzero tangent \(e\), \(T_j\in h\mathbb N\), \(T_j\ge4T_{j-1}\), and \(T_j\) so large that \(g(r)\ge j^2\) for every \(r\ge cT_j\). For \(i<j\), (6) gives \(\operatorname{dist}(N(x_j-x_i),h\mathbb Z)=O(j^2/r)\). The escaping direction is \(v\), so any bounded tube would have direction \(v\) up to sign; its transverse coordinates \(je\) are unbounded. For a noncollinear example *at* bounded slack, \(x_j=hjv+e/j\) is already a tube with no three collinear points.

## 4. Prior scope

The Euclidean exact zero-error precursor is the [Anning–Erdős integer-distance theorem (1945)](https://doi.org/10.1090/S0002-9904-1945-08407-9), also stated as Theorem 1.1 in the [Iosevich–Jaming author manuscript](https://people.math.rochester.edu/faculty/iosevich/jaming06.pdf#page=2). [Iosevich–Rudnev (2003), equations (1.5)–(1.6), Lemma 1.4 and Proposition 1.5](https://people.maths.bris.ac.uk/~maxmr/imrn2003.pdf#page=6) prove collinearity and the dimensional restriction for *exact orthogonality*, using substantially finer pinned differences from the stationary-phase expansion. [Iosevich–Jaming, Theorem 1.2 and its proof](https://people.math.rochester.edu/faculty/iosevich/jaming06.pdf#page=3) use \(O(r^{-1})\) shifted phase control to bound planar orthogonal counting in boxes; the [published development, arXiv:0709.4133](https://arxiv.org/abs/0709.4133) gives three-point bounds in a planar exact-shift problem and for an exact second-order algebraic model. [Iosevich–Mayeli, Theorem 6.1 and preceding equations (6.3)–(6.6)](https://arxiv.org/pdf/2301.09144#page=12) study approximate integer distances with a separate, much smaller pinned-difference-error assumption (with the lattice subtraction visible in the preceding discussion). The new assertions here concern only uniform long-pair distances: the optimal nonzero-phase square-root exponent and the exact zero-phase bounded-width classification and slack. The result asserts no finite-cardinality bound.
