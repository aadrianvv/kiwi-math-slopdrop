# Exact orientable and Euler Z₂-genus of K₄,ₙ

## 1. Result and the 2019 question

A drawing is independently even if every two edges with no common endpoint cross an even number of times. Let \(g_0(G)\) and \(\operatorname{eg}_0(G)\) be the minimum orientable genus and the minimum Euler genus, respectively, of a closed surface admitting such a drawing. Then, for every \(n\ge 2\),
\[
g_0(K_{4,n})=\left\lceil\frac{n-2}{2}\right\rceil,\qquad
\operatorname{eg}_0(K_{4,n})=n-2 .
\]
Both values are zero at \(n=1\). Thus each parameter equals its usual embedding counterpart in this entire family.

Fulek and Kynčl, [SoCG 2019](https://doi.org/10.4230/LIPIcs.SoCG.2019.39), [full version, §7](https://arxiv.org/pdf/1903.08637#page=25), explicitly ask for the exact values of both parameters already when the smaller part has size 4. Their Theorem 1 gives \(\operatorname{eg}_0(K_{4,n})\ge n-3\) for \(n\ge4\) and \(g_0(K_{4,n})\ge \lceil(n-3)/2\rceil\); the latter already matches the embedding upper bound for even \(n\). The new argument attains the embedding bound simultaneously for both parameters and all \(n\), including odd \(n\) on the orientable side. It does not determine the exact parameters of \(K_{m,n}\) when both parts have size at least 5.

## 2. The existing reduction to a block Gram matrix

We use the reduction in the proof of [Fulek–Kynčl, Theorem 1, §5](https://arxiv.org/pdf/1903.08637#page=16) (there, Lemma 3 normalizes the spanning tree, and Lemma 17 and the proof of Theorem 1 give the block entries). Name the parts \(u_0,u_1,u_2,u_3\) and \(v_0,v_1,\ldots,v_b\), where \(b=n-1\). The double star consisting of all edges incident to \(u_0\) or \(v_0\) is a spanning tree. In their normalized crosscap representation of an independently even drawing, all its edge vectors are zero. Write \(y_{ij}\) for the remaining vector on \(u_i v_j\) and
\[
(A_{ik})_{jl}=y_{ij}^{\mathsf T}y_{kl}\in\mathbb F_2
\quad(1\le i,k\le 3,\quad 1\le j,l\le b).
\]
Equivalently these are intersection numbers of the fundamental cycles for the double star. The symmetric \(3b\)-square block matrix \(A\) has rank at most the Euler genus of the drawing surface; in the orientable case this is twice its orientable genus. This is the direction of the Gram-rank bounds in their Corollary 11 and proof of Theorem 1.

Assume \(b\ge2\); the cases \(n=1,2\) are planar. Their proof says that there is a common \(b\)-square tournament matrix \(B\) and, for each \(i\ne k\), a scalar \(c_{ik}\) and a diagonal matrix \(D_{ik}\) such that
\[
A_{ik}=B+c_{ik}J_b+D_{ik}.
\]
Here \(J_b\) is the all-ones matrix, and a tournament matrix means merely \(B+B^{\mathsf T}=I_b+J_b\), with unrestricted diagonal. As background for the common-\(B\) condition, a \(K_{3,3}\) on the two anchored triples forces \((A_{ik})_{jl}+(A_{ik})_{lj}=1\) for \(j\ne l\). The comparison of the two temporarily even triples at \(u_0,v_0\) in the same proof (their assertion (*)) gives that, away from the diagonal, any two blocks differ by a constant bit. We use that published comparison, not a global compatibility of the temporarily modified rotations. In particular, **we do not assume \(c\) is transitive**. For \(b\ge2\) the two possible off-diagonal patterns are distinct; symmetry \(A_{ki}=A_{ik}^{\mathsf T}\) gives \(c_{ki}=1+c_{ik}\). Thus \(c\) is the orientation of a three-vertex tournament. The diagonal blocks \(A_{ii}\) are symmetric. No further entry conditions are needed for the lower bound below.

## 3. A two-block parity refinement

We prove \(\operatorname{rank} A\ge b-1\) for every such \(A\). Choose a block index \(k\) and call the other two \(i,l\). Add block row \(l\) to both block rows \(k,i\). Keep block rows and columns \(k,i\), in that order, obtaining the \(2b\)-square matrix
\[
M=\begin{pmatrix}
A_{kk}+A_{lk}&A_{ki}+A_{li}\\
A_{ik}+A_{lk}&A_{ii}+A_{li}
\end{pmatrix}.
\]
Then \(\operatorname{rank} M\le\operatorname{rank} A\). The two diagonal blocks of \(M\) are tournament matrices, being the sum of a symmetric matrix and a tournament matrix. Its lower-left block has constant value \(\delta=c_{ik}+c_{lk}\) off the diagonal. Add \(\delta J_b\) to that block only, giving \(M'\) of the form
\[
 M'=\begin{pmatrix}T&U\\ D&W\end{pmatrix},\qquad D\text{ diagonal},\quad
 \operatorname{rank} A\ge\operatorname{rank} M'-\delta.
\]
Here \(\delta\in\{0,1\}\) in the rank bound, and the whole correction has rank at most one.

Let \(P\subseteq [b]\) be the support of the diagonal of \(D\), \(p=|P|\), \(I=[b]\setminus P\), and \(q=|I|=b-p\). The rows \(P\) of the bottom block against the columns \(P\) of the left block form an identity pivot of size \(p\). After Schur elimination on this identity, keep rows \(I\) in both row blocks and columns \(I\) in both column blocks. This leaves the submatrix
\[
 \begin{pmatrix}
 T[I,I] & U[I,I]-T[I,P] W[P,I]\\
 0 & W[I,I]
 \end{pmatrix}.
\]
Indeed the pivot rows had zero entries against left columns \(I\), and the retained bottom rows \(I\) had zero entries against the pivot columns, because \(D\) is diagonal. Thus neither diagonal tournament subblock was changed. A block upper triangular matrix has rank at least the sum of the ranks of its diagonal blocks (project the range to the bottom coordinates, then include the images of the left block columns). For a \(q\)-square tournament matrix \(R\), subadditivity applied to \(R+R^{\mathsf T}=I_q+J_q\) gives \(\operatorname{rank} R\ge\lfloor q/2\rfloor\): the latter sum has rank \(q\) for even \(q\) and \(q-1\) for odd \(q\). This also holds for \(q=0\). Consequently
\[
 \operatorname{rank} M'\ge p+2\lfloor q/2\rfloor
 =\begin{cases}b,&q\text{ even},\\ b-1,&q\text{ odd}.\end{cases}
\]

If there exists \(k\) with \(c_{ik}=c_{lk}\), then \(\delta=0\) and either parity gives the result. Otherwise the tournament is a directed cycle, and \(\delta=1\) for every choice of \(k\). Set \(d_{ab}=\operatorname{tr} A_{ab}\in\mathbb F_2\) for \(a\ne b\), so \(d_{ab}=d_{ba}\) by symmetry. The trace of the corrected lower-left block, in this cyclic case, is
\[
 p\bmod 2=\operatorname{tr}(A_{ik}+A_{lk}+J_b)
 =d_{ik}+d_{lk}+(b\bmod 2).
\]
Hence \(q\bmod 2=d_{ik}+d_{lk}\). As \(k\) ranges over the three choices this sum takes the values \(d_{12}+d_{13},d_{12}+d_{23},d_{13}+d_{23}\), whose total is zero in \(\mathbb F_2\). For at least one choice it is zero. Use that \(k\) to get \(\operatorname{rank} M'\ge b\), paying the rank-one correction and obtaining \(\operatorname{rank} A\ge b-1\) also in the cyclic case.

Since \(b-1=n-2\), the Gram-rank bound proves the asserted lower bounds in both settings. Embeddings are independently even. Ringel's classical formulas ([orientable](https://doi.org/10.1007/BF02993245), [nonorientable](https://doi.org/10.1515/crll.1965.220.88), both 1965; stated together for Euler and orientable genus in the introduction of Fulek–Kynčl) give these same upper bounds. This proves the theorem.

## 4. Priority and limits

The double-star normalization, common-tournament structure, row subtraction, and diagonalizing correction are from Fulek–Kynčl. The new step is that in this three-row setting the correction can be chosen to have its cost canceled by the even order of **both** remaining tournament subblocks, as forced by the three trace parities. For more than three row blocks there are several corrections and several remaining sizes; the argument here does not bound their net cost.

Targeted searches for the exact \(K_{4,n}\) \(\mathbb Z_2\)-genus, the 2019 question and its citing work found no prior exact derivation. In particular [Fulek–Kynčl's subsequent journal version of the Kuratowski-minor theorem](https://doi.org/10.1007/s00454-022-00412-w) concerns different exact families including \(K_{3,n}\); [Tight Leading-Term Bounds for the ℤ₂-Genus of Complete Graphs, GD 2026](https://doi.org/10.4230/LIPIcs.GD.2026.20) concerns \(K_n\), not \(K_{4,n}\). A search of the [Nistal Conjecture Lab index](https://nist.al/projects/conjecture-lab/) found no relevant Hanani–Tutte or graph-genus entry, nor did the targeted public benchmark searches turn up an overlap. This is not a certification of first discovery.
