# Sharp symmetric slicing for two extra generators

Research draft. Proposed proof, pending independent review. The finite rational coefficient check [check_bernstein.py](check_bernstein.py) is part of the proof.

## 1. Statement

For a convex body \(K\subset\mathbb R^n\), let
\[
   L_K=\frac{(\det\operatorname{Cov}X)^{1/(2n)}}{|K|^{1/n}},
                       \qquad X\sim\mathrm{Unif}(K).
\]
A zonotope with \(m\) generators is a translate of \(\sum_{i=1}^m[-v_i,v_i]\).

**Theorem.** If \(K\) is a full-dimensional zonotope with at most \(n+2\) generators, then
\[
                            L_K\le\frac1{\sqrt{12}},
\]
with equality exactly for parallelepipeds.

In the terminology of [Kipp, (1.2) and §6, Proposition 6.1](https://arxiv.org/pdf/2407.01353#page=13), this addresses the symmetric sharp slicing problem. Kipp proves the result for **at most \(n+1\)** generators and also studies minimizers. His result on a cubical zone (Theorem 1.4) assumes local maximality amongst all symmetric bodies and does not give the class bound here. We reprove the one-extra-generator upper bound as a short ingredient. No assertion about minimizers or about arbitrary zonotopes or zonoids is made.

The argument passes to the two-dimensional kernel of the map from the cube. In these coordinates the squared slicing ratio grows from two endpoint quantities, each bounded by induction. The key is to interpolate along the column with **smallest** inclusion probability in a random pair of columns. The nontrivial matrix in the interpolation is a mixture of cut forms with spectrum in \([0,2]\) and trace at most \(21/10\). Interlacing then reduces the proof to a scalar inequality.

## 2. A formula in the kernel coordinates

Since \(L_K\) is invariant under nonsingular affine maps, we may work with the orthogonal projection of \([-1,1]^m\) onto \(M=\ker Q\), where \(Q\) is a real \(r\times m\) matrix of rank \(r=m-n\). Indeed choose the rows of \(Q\) to span the kernel of the original generator map. Write \(Q_I\) for an \(r\times r\) column minor and normalize
\[
                       \sum_{|I|=r}|\det Q_I|=1
\]
by row operations. Take \(r\ge1\). Choose a random subset \(I\) with probability \(p_I=|\det Q_I|\), and let \(\pi_i=\Pr(i\in I)\). For generic \(b\in\mathbb R^r\), take a vector \(\epsilon\) equal on \(I\) to the signs of \(Q_I^{-1}b\) and zero elsewhere. Set
\[
              A=I_m-\operatorname{diag}(\pi_i)
                                  +3\mathbb E\epsilon\epsilon^{\mathsf T}.
\]
For a subspace \(E\) write \(\det_E\) for the determinant of a quadratic form restricted to \(E\), computed in orthonormal coordinates. Then
\[
                   F(Q):=(12 L_K^2)^n
                             =\det(QQ^{\mathsf T})\det_M A .          \tag{1}
\]

In fact the projected cube admits a tiling up to null sets as follows. On each fiber of the projection write \(x=x_0+Q^{\mathsf T}u\), \(x_0\in M\), and maximize \(b\cdot u\) subject to \(x\in[-1,1]^m\). For almost every \(x_0\) in the projected body the fiber is full-dimensional in these coordinates and no point has more than \(r\) active bounds: lower-dimensional cube faces with more fixed coordinates project to null sets. Genericity means that \(b\) avoids spans of fewer than \(r\) columns, so the maximizing vertex is unique and its binding indices form a basis \(I\). Its active signs are those specified by the positive normal cone at that vertex. Conversely every point on the cube face with precisely those coordinates fixed at those signs is a maximizer in its fiber, by this same cone condition.

The projected faces are therefore the desired tiles. Their volumes are \(2^n|\det Q_I|/\sqrt{\det(QQ^{\mathsf T})}\), by complementary minors of the orthogonal matrix obtained by stacking an orthonormal row basis of \(M\) over \((QQ^{\mathsf T})^{-1/2}Q\). The uniform law is the projection of the following random point: fix the coordinates in \(I\) at their indicated signs, and sample all other coordinates independently uniformly on \([-1,1]\). The projected mean is zero by symmetry of the body, and its second moment matrix on \(M\) is the restriction of \(A/3\). Summing the tile volumes proves (1). In particular the choice of generic \(b\) does not affect (1).

If a column of \(Q\) is zero, the projected body splits off the corresponding coordinate interval. The quantity \(F\) multiplies on products, and for intervals it is 1.

## 3. Starts of the induction

For \(m=n\) the body is a parallelepiped. In the case \(r=1\), put \(p_i=|Q_{\{i\}}|\), so \(\sum_i p_i=1\). Formula (1) with \(A=\operatorname{diag}(1+2p_i)\) gives, by complementary minors,
\[
                         F=\sum_i p_i^2\prod_{j\ne i}(1+2p_j).
\]
Draw independent labels with probabilities \(p_i\), and let \(T\) be the draw of the first repetition. In the expansion of the product, each set of \(k-1\) distinct labels followed by a specified repeated one is counted with factor \(2^{k-2}\) instead of the \((k-1)!\) possible initial orders. Thus
\[
                         F=\mathbb E\,\frac{2^{T-2}}{(T-1)!}\le1,
\]
strict if there are at least three positive \(p_i\). With one or two positive labels the surviving body is an interval or a point in those coordinates, times a coordinate cube.

For \(r=2\) we induct on \(m\). Dimensions one and two are already known: the interval case is immediate, and the planar symmetric inequality follows from [Meckes, Corollary 2.10](https://arxiv.org/pdf/math/0305411#page=5), with the equality case as in [Saroglou, §3](https://www.cambridge.org/core/journals/canadian-journal-of-mathematics/article/characterizations-of-extremals-for-some-functionals-on-convex-bodies/E4A1908B28E5B5FA2616CC5B533C8FE7). In the planar moment formulation, independent uniform \(X,Y\) in a centered symmetric body satisfy \(\mathbb E\det(X,Y)^2=2\det\operatorname{Cov} X\), so the normalized second area moment for the triangle with the origin is \(L_K^4/2\). We can assume \(m\ge5\) and that no column vanishes.

## 4. A distinguished column

First suppose a chosen column, denoted by \(*\), is not parallel to any other. Write \(k=m-1\), \(h=\pi_*\), \(q=1-h\), and initially assume \(0<h<1\). After sign changes of coordinates and invertible row operations preserving the normalization, the columns are
\[
 Q_i=\binom{w_i}{q l_i}\quad (1\le i\le k),\qquad
 Q_*=\binom0h,\qquad
 w_i>0,\quad \sum_i w_i=1,\quad l_i=w_i x_i,\quad\sum_i l_i=0.
\]
Indeed send the chosen column to the specified vertical vector by a determinant-one map, orient the others with positive first coordinate, then shear vertically to center their second coordinates. The normalization follows from the minors involving \(*\). Put
\[
        P_{ij}=w_i w_j |x_i-x_j|,\qquad
        p=P\mathbf1,\qquad \sum_{i<j} P_{ij}=1 .
\]
Thus the probability of a pair \(i,j\ne *\) is \(q P_{ij}\); that of \(i,*\) is \(h w_i\).

On \(H=w^\perp\subset\mathbb R^k\) use the following forms (all inverses below are of restrictions):
\[
 \begin{split}
 B_0&=I_k+2\operatorname{diag}p-3P,\qquad
 B_1=I_k+2\operatorname{diag}w,\qquad B_h=qB_0+hB_1,\\
 C(h)&=|w|^2\det_H B_h,\qquad
 A(h)=C(h)\,l^{\mathsf T}(B_h|_H)^{-1} l .
 \end{split}                                                       \tag{2}
\]
In scalar products with such an inverse, arguments are projected onto the indicated subspace. The forms are positive definite there since \(P\) is nonpositive on \(H\): for \(y\perp w\),
\[
                 y^{\mathsf T}P y
                     =-2\int_{\mathbb R}
                            \left(\sum_{x_i\le t}w_i y_i\right)^2dt.
\]

We obtain
\[
                    F(Q)=h^2 C(h)+(1+2h)q^2 A(h).                  \tag{3}
\]
Indeed in (1) take \(b\) arbitrarily close to vertical with a small positive first coordinate. For all pairs not involving \(*\) the active signs are opposite; for \(i,*\) both are positive. Thus the cross term with the last coordinate vanishes on \(M\), where \(y\in H\) and the last coordinate is \(-q\,l\cdot y/h\). On this graph the pulled-back form is \(B_h+(1+2h)q^2 ll^{\mathsf T}/h^2\) on \(H\). Writing \(l_H\) for the projected vector, the Gram determinant of the graph parametrization is \(1+q^2|l_H|^2/h^2\), whereas \(\det(QQ^{\mathsf T})=|w|^2(h^2+q^2|l_H|^2)\). Formula (3) follows by the determinant lemma.

At \(h=0\) the last column vanishes and at \(h=1\) the other columns become collinear. Both endpoint matrices still have rank two. By continuity of (1) as a geometric functional, and the induction and one-extra-generator bounds, respectively,
\[
                           A(0)\le1,\qquad C(1)\le1 .                \tag{4}
\]
Here continuity follows also by choosing local continuous orthonormal frames of the kernels: the projected cubes then converge in Hausdorff distance with volumes and moments converging.

### Merging parallel columns

Suppose instead two columns are parallel. Orient them the same way and merge them by summing, reducing \(m\) by one while preserving the rank and the minor normalization. We show that this cannot decrease \(F\). To compute the effect, start with the merged matrix in the form above and split \(*\) into fractions \(\alpha,\beta>0,\ \alpha+\beta=1\). First suppose the merged column is the unique one in its direction, \(h<1\).

In the split matrix let \(d_a=1+2ha\) for \(a=\alpha,\beta\), and put
\[
     T=d_\alpha d_\beta,\qquad G=\alpha^2/d_\alpha+\beta^2/d_\beta .
\]
The last two coordinates \(z_1,z_2\) satisfy
\(\alpha z_1+\beta z_2=-q\,l\cdot y/h\).
The form on them is \(d_\alpha z_1^2+d_\beta z_2^2\), and cross terms vanish as before. The result for the split matrix is
\[
                     F_{\rm split}=h^2 T G\, C(h)+q^2 T A(h).       \tag{5}
\]
To verify, take orthonormal coordinates parallel and perpendicular to \((\alpha,\beta)\), of length \(c=(\alpha^2+\beta^2)^{1/2}\). The free perpendicular direction has quadratic coefficient \(TG/c^2\); minimizing over it leaves \(q^2(l\cdot y)^2/(h^2 G)\). The graph Gram factor is now \(1+q^2|l_H|^2/(h^2 c^2)\), while the row Gram determinant is \(|w|^2(h^2 c^2+q^2|l_H|^2)\). Applying the determinant lemma gives (5).

Now \(TG=1-2q\alpha\beta\) and \(T=1+2h+4h^2\alpha\beta\). Hence
\[
 F_{\rm split}-F_{\rm merged}
    =-2\alpha\beta h^2 q C(h)\left[1-2q\,l^{\mathsf T}(B_h|_H)^{-1}l\right].
\]
For \(y\in H\) we have
\[
 (l\cdot y)^2
    =\left(\sum_{i<j}w_i w_j(x_i-x_j)(y_i-y_j)\right)^2
    \le \sum_{i<j} P_{ij}(y_i-y_j)^2
    = y^{\mathsf T}(\operatorname{diag}p-P)y .
\]
Also \(B_h-2q(\operatorname{diag}p-P)=I_k+2h\operatorname{diag}w-qP\ge I_k\) on \(H\). Since \(B_h|_H\le6I_H\) by the row-sum bound \(\max p_i\le1\), the bracket is at least \(1/6\). Thus merging strictly improves \(F\) when \(0<h<1\). This strictness persists if there are additional parallel columns: approximate the merged configuration by ones with the merged direction unique and then split in fixed proportions. For fixed \(k\), \(C(h)\ge |w|^2\ge1/k\), so the strict gap survives in the limit.

If instead \(h=1\), the other columns of the merged configuration are all collinear and independent of the merged direction. In the split configuration the kernel and projected body factor across two disjoint coordinate groups, each with one defining equation. The result, including equality, follows from the rank-one case. This completes the parallel-column reduction.

## 5. Spectrum of the interpolation

All columns may now be assumed pairwise nonparallel. Choose \(*\) with smallest \(\pi_i\), so \(0<h\le2/m\), since the \(\pi_i\)'s sum to two. On \(H\) let
\[
                 D=(B_1|_H)^{-1/2}(B_0-B_1)|_H(B_1|_H)^{-1/2}.
\]
We claim
\[
                     0<D\le 2I_H,\qquad \operatorname{tr}D\le21/10. \tag{6}
\]
For positivity note \(p_i\ge w_i\): for independent variables \(X,Y\) with law \(\Pr(X=x_i)=w_i\), the triangle inequality gives \(2=\mathbb E|X-Y|\le2\mathbb E|X-x_i|\). Further, \(P\) is strictly negative on \(H\setminus\{0\}\) in quadratic form since the \(x_i\)'s are distinct.

For the upper bounds, \(P\) is a convex combination of elementary cut matrices, with \(w\) fixed. Indeed split the distances at successive gaps between the ordered \(x_i\). For a cut with group masses \(a,b>0\), \(a+b=1\), write \(w=(a u,b v)\) with \(u,v\) probability vectors on the groups. The cut matrix has cross block \(u v^{\mathsf T}\), its transpose, and zero diagonal blocks. Its coefficient is \(ab\) times the corresponding gap; these coefficients sum to one by normalization of \(P\). Both upper bounds in (6) are affine tests, so it suffices to treat a cut.

Write \(p=(u,v)\) and \(y\in H\) as two groups with \(u\)- and \(v\)-means \(b\gamma,-a\gamma\). Then
\[
 y^{\mathsf T}(B_0-B_1)y
           =2b\mathbb E_u y^2 +2a\mathbb E_v y^2+6ab\gamma^2
           \ \le\ 2y^{\mathsf T}B_1 y .
\]
Indeed \(|y|^2\ge\mathbb E_u y^2+\mathbb E_v y^2\) and
\(a\mathbb E_u y^2+b\mathbb E_v y^2\ge ab\gamma^2\).

For the trace put \(J=\operatorname{diag}(1/(1+2w_i))\) and
\[
            S=\frac1a\sum_{i\ {\rm first}}\frac{w_i^2}{1+2w_i},
       \qquad T=\frac1b\sum_{i\ {\rm second}}\frac{w_i^2}{1+2w_i}.
\]
The inverse of the restricted form \(B_1\), extended by zero on \(H^\perp\), is \(J-Jw w^{\mathsf T}J/(aS+bT)\). Trace against \(2\operatorname{diag}(p-w)-3P\) gives
\[
      \operatorname{tr}D-2
       \ \le\ -4(bS+aT)+
         \frac{6ST-2b S^2-2a T^2}{aS+bT}.
\]
Indeed the cross term in the numerator is \(3w^{\mathsf T}JPJw=6ST\); each subtracted square is bounded from below by Jensen with \(u\) or \(v\). Putting \(c=ab\), the combined numerator becomes
\[
       (2+8c)ST-2b(1+2a)S^2-2a(1+2b)T^2
         \le 2(1+4c-2\sqrt{c(3+4c)})ST .
\]
Since \(S\le a/(1+2a)\), \(T\le b/(1+2b)\), we have \(ST/(aS+bT)\le c\). Consequently
\[
   \operatorname{tr}D-2\le
    \frac{2c(1-4c)}{1+4c+2\sqrt{c(3+4c)}}\le \frac1{10}.
\]
For \(c\le1/20\) this is immediate, and otherwise the numerator is at most \(1/8\) and the denominator exceeds \(5/4\). This proves (6).

## 6. Endpoint comparison and the finite check

Let \(\mu_1\ge\cdots\ge\mu_{m-2}>0\) be the eigenvalues of \(D\). Set
\[
          s=\sum_{i=2}^{m-2}\mu_i,\qquad x=\min(2,21/10-s).
\]
Using (4) and (6),
\[
           C(h)= C(1)\det(I+qD)
                  \le (1+qx)(1+qs/(m-3))^{m-3}.                   \tag{7}
\]
For \(A(h)\), let \(D'\) be the compression of \(D\) perpendicular in \(H\) to \((B_1|_H)^{-1/2}l_H\), a nonzero vector. By the cofactor formula,
\[
 \frac{A(h)}{A(0)}
     =\frac{\det(I+qD')}{\det(I+D')}
     \le \prod_{i=2}^{m-2}\frac{1+q\mu_i}{1+\mu_i}
     \le 1-\frac{hs}{1+s}.                                         \tag{8}
\]
The first inequality uses interlacing and the monotone decrease of the ratios in the eigenvalues. For the second, as a polynomial in \(q\) the product has nonnegative coefficients summing to one and constant term at most \(1/(1+s)\).

Since \((1+2h)q^2+h^2(1+2q)=1\), (3), (4), (7), and (8) give strict \(F(Q)<1\) provided
\[
 (1+2h)q^2s>
      h(1+s)\left[(1+qx)(1+qs/(m-3))^{m-3}-1-2q\right]              \tag{9}
\]
for \(m\ge5,\ 0<h\le2/m,\ q=1-h,\ 0<s\le21/10\).

If \(s\le 1/10\), then \(x=2\). Bound the power by \(e^{qs}\) and \(e^{qs}-1\le qs\,e^{qs}\). The ratio of right to left in (9) is bounded by
\[
       \frac{h(1+2q)}{(1+2h)q}(1+s)e^{qs}
          \le\frac{22}{27}\cdot\frac{11}{10}\cdot\frac{10}{9}<1.
\]
Indeed the first factor is increasing in \(h\le2/5\) and \(e^{1/10}<10/9\).

For \(1/10\le s\le21/10\) use \(x=21/10-s\). For each \(m=5,\ldots,9\) form the polynomial \(f_m(h,s)\) given by left minus right in (9). For all \(m\ge10\) use \(0\le h\le2/10\) and replace the power on the right by
\[
            \sum_{j=0}^{10}(qs)^j/j! +2(qs)^{11}/11!,
\]
an upper bound by the exponential series since \(qs\le21/10\) and the tail ratios after term 11 are below \(1/2\). Denote the resulting polynomial by \(f_{10}\).

Here is the entire finite test. If \(a,b\) are the degrees of \(f_m\) in \(h,s\), respectively, check every coefficient of
\[
 (1+u)^a(1+v)^b
        f_m\!\left(\frac{2u}{m(1+u)},\frac{1+21v}{10(1+v)}\right).
\]
All are strictly positive. The following are the sizes and minima from the exact rational replay in [check_bernstein.py](check_bernstein.py) (Python 3.9+, standard library only):

| \(m\) | \(a,b\) | count | minimum |
|---:|---:|---:|---:|
| 5 | 4,4 | 25 | 7311/1250000 |
| 6 | 5,5 | 36 | 129253/8201250 |
| 7 | 6,6 | 49 | 11651233/481890304 |
| 8 | 7,7 | 64 | 159960306327/5120000000000 |
| 9 | 8,8 | 81 | 373467786401458763/10041939074880000000 |
| 10 | 13,13 | 196 | 177258290822705192746/4224479198455810546875 |

This test covers the entire closed rectangles: finite nonnegative \(u,v\) cover the rectangles except their upper edges, which are covered by the positive leading rows and columns after dividing back by the displayed factors and taking limits. This proves (9).

Thus pairwise nonparallel nonzero kernel columns give strict inequality in the induction step. The earlier interval and parallel-column reductions preserve the claimed equality description, and every parallelepiped attains equality by affine invariance.
