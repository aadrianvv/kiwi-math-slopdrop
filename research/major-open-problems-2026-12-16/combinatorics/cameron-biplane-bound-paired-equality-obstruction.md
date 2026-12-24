# Cameron's biplane bound: structure at equality and a larger gap below it

Research proof, December 2026.

Call a family of b blocks on v points admissible if every two distinct blocks meet in at least two points and every pair of distinct points belongs to at most two blocks. This is the transpose of [Cameron, *An extremal problem related to biplanes* (1999), pp. 97–100](https://ajc.maths.uq.edu.au/pdf/20/ocr-ajc-v20-p97.pdf). In his orientation let \(m_{\rm Cam}(n)\) denote the minimum number of blocks on n points, with the two inequalities reversed. The author also poses the transposed version and asks for structural analysis in [Problem 11 of his open-problem list](https://cameroncounts.github.io/web/QM/oldprob.html). His Theorem 4 is the incidence counting bound \(bk\le v(k-1)\) when \(\binom{k-1}{2}+1<b\le v\le\binom{k}{2}\). We determine the exact structural form of its equality configurations on \(v=\binom{2s+1}{2}\) and give an arithmetic obstruction for odd s. Separately, we strengthen Theorem 4 by order \(\sqrt v\) on a nearby infinite sequence, without a parity assumption.

**Theorem.** (i) If \(s\ge2\), an admissible family on \(v=s(2s+1)\) has \(b\le 2s^2\). At equality there is a distinguished set of s points, exactly one on each block, grouping the blocks into s groups of \(2s\) blocks. The other \(2s^2\) points fall into s groups of \(2s\), with every block meeting each group twice and every point incident with two blocks in each block group. Both sides of this remaining square incidence matrix have canonical pairings and its \(2\times2\) submatrices on these pairs are precisely of the form \(\left(\begin{smallmatrix}a&c\\c&a\end{smallmatrix}\right)\) for \(a,c\in\{0,1\}\). Section 2 gives an exact equivalent formulation in smaller signed and unsigned matrices. In particular, if s is odd, equality is impossible unless \(s=8t^2+1\) for a positive integer t.

(ii) For every integer \(k\ge8\),
\[
 m_{\rm Cam}\left(\binom{k-1}{2}+2\right)
 \ \ge\ \binom{k}{2}-\lfloor k/3\rfloor+1 .
\]
This improves the 1999 incidence lower bound by \(k/6+O(1)\). Also \(m_{\rm Cam}(17)\ge21\), improving the lower bound 20 in the final example on printed p. 99.

The case \((v,b)=(21,18)\) of (i) is not claimed new: Cameron's updated list credits its nonexistence to Pablo Spiga (personal communication). The proof here derives that case from the general obstruction. Cameron's \((10,8)\) example attains equality at \(s=2\). The larger minimum \(m_{\rm Cam}(17)\), existence in surviving equality parameters, and the general extremal function are not determined here. Targeted searches on the 1999 paper, partial biplanes, and weighing matrices did not locate the structural reduction or the uniform lower improvement; the odd-order determinant condition for weighing matrices itself is standard (e.g. [Wallis and Whiteman, §2](https://doi.org/10.1017/S0004972700024096)).

## 1. Equality and the point-deficit components

Write \(T_k=\binom{k}{2}\). Each pair of points on a block A can occur in at most one other block. Thus \(\binom{|A|}{2}\ge b-1\). If \(b\ge T_{k-1}+2\) then every block has size at least k. If \(v\le T_k\), each point x then has replication
\[
r_x(k-1)\le \sum_{A\ni x}(|A|-1)\le 2(v-1)<k(k-1).
\]
In particular \(r_x\le k-1\), and counting incidences gives Cameron's bound. For \(k=2s+1\), \(v=T_k\), values \(b<T_{k-1}+2\) already satisfy \(b<2s^2\), and the bound gives \(b\le2s^2\) for the rest. If equality holds, every block has size \(k=2s+1\) and every point has degree \(2s\).

Let A be the \(b\times v\) incidence matrix at equality, with blocks indexing the rows. On a fixed block the sum of intersections with all others is \(k(2s-1)=2(b-1)+1\). Consequently there is exactly one other block meeting it in three points and all the others meet it in two. The size-three relation is a perfect matching of blocks, with permutation matrix P. Thus
\[
 AA^{\mathsf T}=(2s-1)I+2J+P.
\]
Here and below J is the all-ones matrix of the indicated size. This matrix is positive definite. Its eigenvalues off the global constants are \(2s-2\) on the \(s^2\)-dimensional antisymmetric pair space and \(2s\) on the \((s^2-1)\)-dimensional symmetric pair space orthogonal to the constants.

Set \(D=(2s-2)I+2J-A^{\mathsf T}A\). It is the symmetric nonnegative matrix of point-pair deficits, with diagonal 0 and off-diagonal entries \(0,1,2\). Its row sums are \(2s-2\). Off the constants its eigenvalues are \(0,-2,2s-2\) with multiplicities \(s^2,s^2-1,s\): use the nonzero spectrum of \(AA^{\mathsf T}\) and the nullity \(v-b=s\). Thus its positive-entry graph has \(s+1\) components, since each regular connected component contributes exactly one eigenvalue \(2s-2\) by Perron–Frobenius.

In a component of size h, the vector which is its indicator minus \((h/v)\mathbf1\) is orthogonal to the constants and has D-eigenvalue \(2s-2\); the displayed definition of D puts this vector in \(\ker A\). Hence each block meets the component in \(hk/v=h/s\) points and \(s\mid h\). The weighted degree and the entry bound give \(h\ge s\). If \(h\ge2s\), the matrix \(G=(2s-2)J/h-D|_{\rm comp}\) is positive semidefinite: it vanishes on constants and equals \(-D|_{\rm comp}\) on their orthogonal complement. It is the Gram matrix of equal-length vectors, of squared norm \((2s-2)/h\), with squared pair distances \(2D_{ij}\). Therefore \(D_{ij}\le4(s-1)/h<2\). Vertices at mutual entry zero correspond to identical vectors, so D is a complete multipartite adjacency matrix; regularity makes its parts all have one size, w. Because the component is nontrivial, the nonzero nonprincipal eigenvalue \(-w\) occurs (take a difference of two part-indicators), and must be \(-2\). Thus \(w=2\) and the degree gives \(h=2s\). We have proved \(h\in\{s,2s\}\). As the \(s+1\) components total \(s(2s+1)\) points, exactly one has size s. In that component the row degree forces every off-diagonal entry 2. In each other component the zero parts are pairs.

## 2. Exact paired reduction and odd arithmetic

Call the size-s component the anchor set. The rows containing any one anchor give a block group of size \(2s\). Let B be A with the anchor columns removed, and let Q exchange the two points in each point pair from Section 1. Every row of B has two ones in each of the s point groups; every column has two ones in each block group, since point co-incidence with a given anchor is exactly two (their D-entry is zero). The pairs of P lie within individual block groups: for a fixed row, within its group the sum of intersections on nonanchor points with other rows is \(2s\), since each of its \(2s\) nonanchor points occurs on one further row there. Each of the \(2s-1\) other rows contributes at least one, so exactly one contributes two, identifying the unique size-three partner.

Let \(K_R,K_C\) be the block-diagonal all-ones matrices for the groups on the row and column sides of B. Removal of the anchor columns on the row side, and the explicit point-deficit components on the column side, give
\[
 BB^{\mathsf T}=(2s-1)I+2J+P-K_R,\qquad
 B^{\mathsf T}B=(2s-1)I+2J+Q-K_C .
\]
The antisymmetric pair spaces are exactly the \(2s-2\) eigenspaces on the two sides (the other eigenvalues are \(0,2s,4s^2\)). The matrix B intertwines these eigenspaces and their orthogonal complements, so \(PB=BQ\). Thus every \(2\times2\) block on paired rows and paired columns is centrosymmetric as stated.

Choose an order within each pair. On the two pair-coordinate spaces B acts by \(T=(a+c)\) on the symmetric space and \(W=(a-c)\) on the antisymmetric space. The two matrices have order \(s^2\), grouped on both sides into s groups of size s. Let \(K\) denote \(\bigoplus_{i=1}^s J_s\), on each side with its own order. They satisfy
\[
\begin{gathered}
 T\in\{0,1,2\}^{s^2\times s^2},\quad W\in\{0,\pm1\}^{s^2\times s^2},\quad
 |W_{ij}|=\mathbf1_{\{T_{ij}=1\}},\\
 TT^{\mathsf T}=T^{\mathsf T}T=2sI+4J-2K,\qquad WW^{\mathsf T}=(2s-2)I .
\end{gathered}
\]
Each \(s\times s\) group block of T has row and column sums two. Conversely, matrices with these properties give the equality configuration: use \(a=(T_{ij}+W_{ij})/2\), \(c=(T_{ij}-W_{ij})/2\) in each paired block, then add one anchor column (the indicator) per block group. The two paired actions give exactly the preceding two Gram matrices for B, so the resulting row intersections are two or three, with diagonal \(2s+1\); the point-side off-diagonal entries are at most two, including the anchor incidences by the group sum condition. This establishes the exact equivalence without a symmetry assumption on the configurations.

If s is odd, the order \(s^2\) of W is odd and \((\det W)^2=(2s-2)^{s^2}\) implies \(2s-2\) is a square. Write \(s=2u^2+1\). To see that \(u\) must be even, work on the integer lattice \(L=(\{\mathbf z\in\mathbb Z^s:\sum z_i=0\})^s\). The two operators \(T,T^{\mathsf T}\) preserve L by the group sums; both products equal \(2sI\) on L. Reduction modulo 2 identifies \(L/2L\) with the direct sum of s even-weight subspaces of \(\mathbb F_2^s\), with nondegenerate dot product since s is odd. On this space \(\operatorname{im}\bar T=\ker\overline{T^{\mathsf T}}\): one inclusion follows from the zero product modulo 2, and for a lift y of an element of the kernel, \(T^{\mathsf T}y/2\in L\) and \(T(T^{\mathsf T}y/2)=sy\equiv y\). Thus the image U has half the dimension. Also every vector of U has Hamming weight divisible by four, since \(\|Tx\|^2=2s\|x\|^2\) is divisible by four for \(x\in L\), and squares of integer coordinates give the binary weight modulo four.

The quadratic form \(q(z)=\mathrm{wt}(z)/2\bmod2\) has the dot product as polar form on the even-weight space. Therefore U is totally singular and \(U=U^\perp\). The sum of \((-1)^{q(z)}\) over this full space is positive: on a coset \(y+U\) it is zero unless \(y\in U^\perp=U\), in which case it is \(|U|\). On the other hand, by taking the real part of \((1+i)^s\) in each of the s groups, the sum is \([2^{s/2}\cos(s\pi/4)]^s\). It is negative for \(s\equiv3,5\pmod8\). If \(u\) were odd, \(s=2u^2+1\equiv3\pmod8\), a contradiction. Thus \(s=8t^2+1\), as claimed.

## 3. A near-equality budget that is not just integrality

Suppose \(v\le T_k\) and \(b\ge T_{k-1}+2\), so the incidence bounds of Section 1 apply. Define \(L_0=(k-1)v-kb\ge0\), and let \(d_x=k-1-r_x\) be the degree deficits. The sum of the deficits plus the total excess of block sizes over k equals \(L_0\). For a size-k block A,
\[
 \sum_{A'\ne A}\binom{|A\cap A'|}{2}\le T_k,
 \qquad
 \binom{j}{2}\ge 1+2(j-2)\quad (j\ge2).
\]
The first bound counts each pair in A at most once; the second prices every excess intersection. Hence \(\sum_{A'\ne A}(|A\cap A'|-2)\le (T_k-b+1)/2\). The left side is \(k(k-2)-\sum_{x\in A}d_x-2(b-1)\). Each size-k block therefore consumes at least \(\eta_+=\max(0,\eta)\) of the total weighted deficit, where
\[
 \eta=k(k-2)-\tfrac32(b-1)-\tfrac12 T_k.
\]
There are at least \((b-L_0)_+\) size-k blocks. The sum of all their deficits is at most \(\sum_x r_xd_x\le(k-2)L_0\), because any point contributing a positive deficit has replication at most \(k-2\). Consequently
\[
 (b-L_0)_+\,\eta_+ \ \le\ (k-2)L_0. \tag{*}
\]

For \(k\ge8\), take \(v=T_k-f\) where \(f=\lfloor k/3\rfloor\), and put \(b_0=T_k-k+3=T_{k-1}+2\). Consider the prospective interval \(b_0\le b\le(k-1)v/k\); if empty there is nothing to prove. Throughout it \(L_0\ge0\), \(b-L_0>0\) (already at \(b=b_0\)), and \(\eta\ge k/4-3/4+1/k>0\). For the last bound use \(T_k-b\ge (k-1)/2+f(1-1/k)\), \(f\ge k/3-2/3\), and \(\eta=-k+\tfrac32(T_k-b)+\tfrac32\). Considering b as a real variable,
\[
 F(b)=(b-L_0)\eta-(k-2)L_0
\]
is increasing there: \(F'(b)=(k+1)\eta-\tfrac32(b-L_0)+k(k-2)\ge k(k-2)-\tfrac32T_k>0\). At \(b_0\), putting \(x=k/3-f\in\{0,1/3,2/3\}\), expansion gives
\[
 F(b_0)=\left(\tfrac{11}{6}-\tfrac32 x\right)k^2+
         \left(\tfrac{13}{2}x-\tfrac{29}{6}\right)k-9-5x>0.
\]
Indeed this is bounded below by \(5k^2/6-29k/6-37/3>0\) for \(k\ge8\). This contradicts (*). The bound \(b-L_0>0\) used above follows at \(b_0\) from \(b_0-L_0=k^2/3+(2/3-x)k+3+x\). Thus no such v-point family has \(b\ge b_0\). One may pad the dual point set by unused points, so the impossibility transposes to the asserted lower bound on \(m_{\rm Cam}(b_0)\). Cameron's Theorem 4 alone gives \(m_{\rm Cam}(b_0)\ge\lceil kb_0/(k-1)\rceil=T_k-k/2+O(1)\), proving the stated size of the gain. To improve the specific older bound for \(n=17\), take \(k=7,v=20,b=17\): \(L_0=1\), \(\eta=1/2\), so (*) would require \(8\le5\).
