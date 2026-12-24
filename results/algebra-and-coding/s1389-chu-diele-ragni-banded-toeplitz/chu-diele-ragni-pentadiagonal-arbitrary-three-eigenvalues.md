# Arbitrary three eigenvalues of a symmetric pentadiagonal Toeplitz matrix

**Theorem.** For every \(n\ge3\), every real multiset of three numbers is a submultiset of the spectrum of a real symmetric \(n\times n\) pentadiagonal Toeplitz matrix. One can choose the three entries to be consecutive in the ascending spectrum. They need not be the *largest* three.

This answers the explicitly separate question in [Chu–Diele–Ragni, *Inverse Problems* 21 (2005), 1879–1894, opening paragraph of §1](https://doi.org/10.1088/0266-5611/21/6/005), also stated on [their author copy, p. 1, lines 31–35](https://mtchu.math.ncsu.edu/Research/Papers/penta06.pdf#page=1). Their article focuses on prescribed **three largest** eigenvalues instead, where actual gaps in realizability occur. Their odd-order crossing (Thm. 3.7) and the stride-two decomposition (Lemma 2.5) are credited below; the rest is the affine-gap argument, convergence at the tridiagonal endpoint, and the order-four computation. Focused searches on the unordered three-eigenvalue wording and later citing work did not locate the affirmative answer. No assertion is made for four or more specified values and a wider band.

## 1. A gap coordinate and its reflection

Write \(S_j\) for the real symmetric matrix with ones on diagonals of offsets \(\pm j\) and zero elsewhere. For \(T=bS_1+cS_2\), write its eigenvalues \(L_1\le\cdots\le L_n\). For any chosen consecutive triple \(i,i+1,i+2\) with \(L_i<L_{i+2}\), define
\[
 u_i(T)=\frac{L_{i+1}-L_i}{L_{i+2}-L_i}.
\]
This coordinate is unchanged under a positive affine change \(T\mapsto aI+sT\), and replacing \(T\) by \(-T\) changes it to \(1-u_i(T)\) for the reverse triple. Thus it suffices to find a continuous path of such matrices with some fixed \(i\) on which \(u_i\) takes both \(0\) and a value at least \(1/2\).

If \(c\ne0\), the first two entries of an eigenvector determine all its entries: in row \(r=1,\ldots,n-2\), the coefficient of entry \(r+2\) is \(c\) and the other entries at that step are already determined. Eigenspaces therefore have dimension at most two, and by real symmetry no three consecutive eigenvalues coincide. At the tridiagonal endpoint \(S_1\) all eigenvalues are simple. Hence each ratio below is continuous on the entire indicated compact path (including any intermediate twofold crossings).

## 2. Odd orders

Put \(n=2m+1\ge5\). On the path \(B(b)=bS_1+S_2\), \(b\ge0\), the second and third largest eigenvalues coincide at some \(b_0>0\), by [Chu–Diele–Ragni, Theorem 3.7](https://mtchu.math.ncsu.edu/Research/Papers/penta06.pdf#page=12). Here is a short verification of that crossing. At \(b=0\), the odd-indexed and even-indexed coordinate subsequences are separate paths of lengths \(m+1,m\). Their eigenvalues interlace strictly, by the cosine spectrum of a path. Thus the second largest eigenvalue is the largest eigenvalue of the shorter path. Its eigenvector, extended by zeros, is even under full reversal (reversal preserves both index classes because \(n\) is odd). When \(b\) is large, the second largest eigenvalue has odd parity, because \(B(b)/b\to S_1\) and the ordered sine eigenvectors of \(S_1\) alternate parity, largest even. The Perron eigenvalue of \(B(b)\) is simple for \(b>0\). Therefore a change of parity for the second largest forces a meeting with the third largest, as claimed.

Join \(B(b_0)\), rescaled if desired, to \(S_1\) by the straight segment of matrices with \(c>0\) except at \(S_1\). Take the top triple \(i=n-2\). At the crossing \(u_i=0\); at \(S_1\) the two gaps from lower to upper are \(4\sin(5\theta/2)\sin(\theta/2)\) and \(4\sin(3\theta/2)\sin(\theta/2)\), where \(\theta=\pi/(n+1)\), so \(u_i>1/2\).

## 3. Even orders and small orders

For even \(n\ge6\), use the straight segment from \(S_2\) to \(S_1\) and \(i=n-3\). At \(S_2\), the two paths of length \(n/2\) repeat each simple eigenvalue twice. The first pair of the selected triple is thus equal, and the third is distinct. At \(S_1\), the three selected values are \(2\cos(4\theta),2\cos(3\theta),2\cos(2\theta)\). Their lower gap is \(4\sin(7\theta/2)\sin(\theta/2)\), at least the upper gap \(4\sin(5\theta/2)\sin(\theta/2)\), since \(7\theta/2\le\pi/2\). Again \(u_i\ge1/2\).

For \(n=4\), take the lowest triple of \(bS_1-S_2\), \(0\le b\le1\). At \(b=0\) it starts with the double eigenvalue \(-1\). At \(b=1\), the even and odd reversal blocks are \(\left(\begin{smallmatrix}0&0\\0&1\end{smallmatrix}\right)\) and \(\left(\begin{smallmatrix}0&2\\2&-1\end{smallmatrix}\right)\), giving the ascending spectrum
\[
 -(1+\sqrt{17})/2,\quad 0,\quad 1,\quad(\sqrt{17}-1)/2.
\]
The gap coordinate is \((1+\sqrt{17})/(3+\sqrt{17})>1/2\). For \(n=3\), use the segment \(S_1+S_2\to S_1\): the former is the complete graph matrix with eigenvalues \((-1,-1,2)\). Along this segment \(c>0\) off \(S_1\), and the ratio runs from \(0\) to \(1/2\).

Finally, if the three given numbers are not all equal, their outer difference is positive. Take a matching ratio in \([0,1]\) by the interval and reflection above; then shift and scale to match the two outer numbers, which also matches the middle, including a repeated endpoint. If all three are equal, take the scalar matrix.