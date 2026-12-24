# Quadratic monomial powers: all cubes and higher-rank weak Lefschetz obstructions

Research proof, 19 December 2026.

Let \(A=T_{n,2,k}=K[x_1,\ldots,x_n]/(x_1^2,\ldots,x_n^2)^k\) in characteristic zero. The following holds.

* \(T_{n,2,3}\) has the weak Lefschetz property exactly for odd \(n\) and for \(n\le4\).
* \(T_{n,2,k}\) fails WLP for every even \(n\ge6,\ k\ge3\), and every odd \(n\ge9,\ k\ge4\).

Together with the established small-\(n\) results and the square case, this leaves only \(n=7,\ 4\le k<32\) for the characteristic-zero WLP of quadratic monomial powers. More precisely, [Boij–Fröberg–Lundqvist, Theorems 16, 17, 21](https://arxiv.org/pdf/1612.00411#page=8) treat \(n=3,4,5\) and exclude \(k\ge2^{n-2}\) in \(n\ge4\), while \(n\le2\) and \(k=1\) are classical and \(k=2\) is [already classified](boij-froberg-lundqvist-weak-lefschetz-all-monomial-ci-squares.md). Thus this is a further WLP slice of [2018 Problem H](https://amj.math.stonybrook.edu/pdf-Springer-final/018-0088.pdf#page=12), not the entirety. It proves the large-\(n\) quadratic-power expectation from the Boij–Fröberg–Lundqvist paper and includes a correction: the \(n=6,(d,k)=(2,3)\) detection in [their arXiv v1 Table 1](https://arxiv.org/pdf/1612.00411v1#page=10) is false, with an explicit rational kernel in §4 below. Searches did not locate a later proof of these exact ranges.

## 1. Boolean layers

It suffices to work over \(\mathbb C\), since the actual ranks are those of integer matrices. Write \(y_i=x_i^2\), let \(Y_r\) be the space of degree-\(r\) forms in the formal variables \(y_1,\ldots,y_n\), and let \(B=V_1^{\otimes n}=\mathbb C[x_1,\ldots,x_n]/(x_i^2:1\le i\le n)\). As a graded vector space \(A=\bigoplus_{r=0}^{k-1}Y_r\otimes B(-2r)\). In each layer \(L=\sum_i x_i\) acts by the Boolean raising operator \(E\), together with a transfer to the next layer by
\[
           D(y)=\sum_i y_i D_i,\qquad
           D_i(x_I)=\begin{cases}x_{I\setminus\{i\}}&i\in I,\\0&i\notin I.\end{cases}
\]
On each \(V_1\), \(D_i\) is its lowering operator. Use an invariant Hermitian product for the compact form of \(SL_2\), with \(E^*=F=\sum D_i\). Put \(w=2i-n\) for \(L:A_i\to A_{i+1}\); the \(B\)-weight in the \(r\)-th source layer is \(w-4r\). In a source layer of nonnegative weight \(h\) the diagonal map is surjective, with kernel the highest vectors of the spins with highest weight \(h\). At source weight \(-1\) it is invertible. Otherwise it is injective, with cokernel the lowest vectors of highest weight equal to the negative of the target weight. Projections onto any fixed rest-factor spin decomposition commute with \(E,F\), and with the canonical right inverse of a surjective weight map \(E\) (its inverse on the orthogonal complement of the kernel).

## 2. The last mixed layer gives both obstructions

Let \(\epsilon=n\bmod2\) and take \(w=4(k-1)-2-\epsilon\). In every layer except the last, \(E\) is surjective; in the last it is injective with cokernel the lowest vectors of spin \(\epsilon\). Hence maximal rank is equivalent to maximal rank of the residual transfer from the direct sum of the earlier diagonal kernels to this last cokernel. Explicitly, solve each earlier layer via the canonical right inverse, with an arbitrary homogeneous diagonal kernel added, and take the remaining forcing in the last layer modulo its diagonal image. This gives the usual elimination of the surjective diagonal blocks followed by the injective block.

The source kernel \(p\) layers below the last, \(1\le p\le k-1\), has spin \(4p-2-\epsilon\). Expand its contribution to the last forcing by following all \(p\) applications of some \(D_i\) and the intervening right inverses. Along any such term at most \(p\) sites are touched. All operators in this term preserve the rest-factor spin: the \(D_i\)'s act trivially on those untouched coordinates, and the total raising operator and its canonical inverse commute with the orthogonal rest projections. On the at most \(p\) active \(V_1\) factors, the largest spin is at most \(p\). Consequently a rest spin that can support the source has highest weight at least \(4p-2-\epsilon-p\), whereas a rest spin compatible with target spin \(\epsilon\) has weight at most \(\epsilon+p\), by Clebsch–Gordan. For \(p>1+\epsilon\) the ranges are disjoint. Thus this entire source kernel maps to zero. It is nonzero for \(p=2\) and even \(n\ge6\), or for \(p=3\) and odd \(n\ge9\), whenever that layer exists: the Boolean tensor \(V_1^{\otimes n}\) contains every spin between zero and \(n\) of the relevant parity.

There is also a cokernel, regardless of the comparison of dimensions. Evaluate the top auxiliary form \(Y_{k-1}\) at one point \(y=s\) to obtain the lowest-spin target. Evaluation is surjective when \(s\ne0\). The projected image comes from \(D(s)\) applied to a vector in layer \(k-2\). For even \(n\) take all \(s_i=1\); \(D(s)=F\) has zero projection onto invariant spin zero. For odd \(n\) take \(s_1=0\) and \(s_i=1\) for \(i>1\); \(D(s)\) is lowering in the rest factors. It has zero projection onto their invariant spin zero, whereas \(V_1\) at site 1 tensored with a nonzero invariant in the even number of rest factors gives a spin-one target in that projection. The transfer therefore has both a kernel and a cokernel in the asserted negative ranges. A failed map for \(L\) excludes a weak Lefschetz form, by diagonal scaling on the dense torus of linear forms and openness of maximal rank.

## 3. Every odd-dimensional cube is weak Lefschetz

Now \(k=3\). The even positive cases \(n\le4\) are already known (for \(n=4\), the cited Theorem 21). Work with odd \(n\). For \(w<0\) all diagonals are injective, and for \(w\ge7\) all are surjective (including a possible bijective diagonal). For \(w=1\), the quotient by the last layer is a quadratic square and its map is injective in this mixed degree by [the square proof](boij-froberg-lundqvist-weak-lefschetz-squares-positive-classification.md), §1. The last diagonal is injective, so the full map is injective.

For \(w=3\), restrict any vector in the kernel to the quotient setting \(y_j=0\) except at one site \(q\). This is
\(\mathbb C[x_q]/(x_q^6)\otimes (\mathbb C[x]/x^2)^{\otimes(n-1)}\); the consecutive degree pair has \(2i+1=n+4\), its symmetry index, so the restriction is zero by ordinary monomial-CI SLP. In particular the unshifted component \(v\in B_i\) is zero. Then the next diagonal map is invertible (weight \(-1\)) and the last injective, so the whole vector is zero.

For \(w=5\), write a kernel vector as \(v+\sum_q y_q w_q+\sum_{q\le r}y_qy_r z_{qr}\) in the three layers. The equation \(Ev=0\) places \(v\) in highest weight \(5\). Keep any two sites \(a,b\), setting the other \(y\)'s to zero. The restricted algebra is \(T_{2,2,3}\otimes B_{\mathrm{rest}}\). Project the rest factors to any spin-three string, beginning in degree \((n-5)/2\); the kernel then projects to the kernel of the degree-\(5\) to degree-\(6\) map in \(T_{2,2,3}\otimes\mathbb C[z]/z^4\). This map is invertible. Indeed \(T_{2,2,3}\) has Hilbert vector \((1,2,3,4,5,6,3)\) and SLP by the binary theorem, so its strings have intervals
\([0,6],[1,6],[2,6],[3,5],[4,5],[5,5]\).
To see the three endpoints at \(6\) belong to the earliest starts, use maximal rank from degree \(2\) to degree \(6\). Tensor with a string \([0,3]\); the resulting strings from a chain \([a,b]\) start at \(a,a+1,\ldots,a+\min(3,b-a)\) by Clebsch–Gordan. For the six listed intervals every resulting start is at most \(5\), hence the degree-\(5\) to degree-\(6\) map is surjective. Both degrees have dimension \(18\), so it is bijective. Therefore \(v\) has zero projection onto rest spin three for every pair of sites.

These projections detect every highest vector of spin five. Under the invariant-bracket description, its space consists of invariants of multidegree \((5,1,\ldots,1)\). By the \(SL_2\) first fundamental theorem, it is spanned by bracket monomials; the five external brackets must join five distinct sites. Choose two of them \(a,b\), and factor out \([0a][0b]\). The remaining invariant has external degree three and belongs to rest spin three; multiplication by the displayed factor keeps this rest-spin component. Thus the relevant rest-spin-three subspaces span the full source of \(v\). The orthogonal projections all vanish, so \(v=0\). With \(v=0\), the equations in the \(y_q\) and \(y_q^2\) positions separately are the single-site multiplication on \(\mathbb C[x_q]/x_q^4\otimes B_{\mathrm{rest}}\), shifted by two. The pair satisfies \(2(i-2)+1=n+2\), its symmetry index; invertibility gives \(w_q=0\). Finally the last diagonal is injective and all \(z_{qr}=0\). This proves the claimed odd WLP.

Both small corner cases are covered as well: for \(n<5\) the top spin-five space is zero, so the projection argument is vacuous and the remaining single-site step suffices. For \(w=1\), cases with no occupied unshifted or last layer are automatically covered by the same block argument.

## 4. Direct rational certificate for the six-variable table correction

Take \(n=6,k=3\), \(v=x_1\cdots x_6\), with \(e_a(U)\) the squarefree elementary symmetric sum of degree \(a\) on the indicated sites. Write \(U_i=\{1,\ldots,6\}\setminus\{i\}\) and \(U_{ij}=\{1,\ldots,6\}\setminus\{i,j\}\). The following nonzero degree-six element is killed by \(L\):
\[
\begin{aligned}
120v
&+\sum_i y_i\big(6x_i e_3(U_i)-24e_4(U_i)\big)\\
&+\sum_i y_i^2\big(-2e_2(U_i)+x_i e_1(U_i)\big)\\
&+\sum_{i<j}y_iy_j\big(16e_2(U_{ij})
                  -11(x_i+x_j)e_1(U_{ij})+22x_ix_j\big).
\end{aligned}
\]
This follows directly by applying \(E+D(y)\) layerwise: the coefficients of \(y_i,y_i^2,y_iy_j\) cancel, respectively, using \(E_Ue_a(U)=(a+1)e_{a+1}(U)\). Terms of \(y\)-degree three vanish. The degrees \(6\) and \(7\) have dimensions \(1+6\cdot15+21\cdot15=406\) and \(6\cdot6+21\cdot20=456\); maximal rank would require injectivity. This certificate can be checked without any computation of a matrix rank.
