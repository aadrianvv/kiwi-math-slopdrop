# Finite-field minimum rank of Kneser complements: diagonal rigidity and the middle split

**Convention and priority.** For a simple graph \(G\), \(\mathrm{mr}_{\mathbb F}(G)\) is the least rank of a symmetric matrix with off-diagonal entry nonzero exactly on each edge; the **diagonal is unrestricted**, including zero. This is the convention of [AIM 2006 matrix spectra report §1, Question Q5, pp.1–2](https://aimath.org/WWN/matrixspectrum/matrixspectrum.pdf#page=2) and of [Barrett–van der Holst–Loewy (2005)](https://scholarsarchive.byu.edu/facpub/395/), who characterize finite-field minimum rank at most 2. It is not Haemers fitting rank. The original AIM question uses real minimum rank and has already been answered (with exact infinite-field and threshold versions) by [Hu–Tang, arXiv:2607.06480](https://arxiv.org/abs/2607.06480). This note concerns finite fields, including a large gap between finite and infinite fields; it does not claim the original close. [Hu–Tang, Remark 5.5](https://arxiv.org/html/2607.06480v2) already records a finite/infinite discrepancy for the intersection graph on the two-subsets of a five-set (binary rank 4 versus infinite-field rank 3). The exponential middle-regime gap and general diagonal rigidity below are different. The polynomial-rank argument in §1 is the standard separating-polynomial device, cf. [Frankl–Wilson (1981)](https://www.cs.umd.edu/~gasarch/TOPICS/CRT/FW.pdf). [Ducey–Engelthaler–Gathje–Jones–Pfaff–Plute (2025)](https://alco.centre-mersenne.org/articles/10.5802/alco.406/) give integer Smith-form methods for fixed matrices in the Johnson algebra, not the arbitrary diagonal minimum. Focused searches did not find the finite-field asymptotics or the diagonal-minimization statements below; no exhaustive novelty claim is made.

## 1. Sharp middle regime over prime fields, sharp exponent over every finite field

Let \(G_N\) be the complete multipartite graph with \(N\) parts of size two, and \(q=p^a\) a fixed prime power. Put \(D=a(p-1)\) and \(c_p=((p-1)!)^{1/(p-1)}\). Then
\[
 c_p(N-1)^{1/D}-(p-2)
 \ \le\ \mathrm{mr}_{\mathbb F_q}(G_N)\
 \le\ a c_p N^{1/D}+a(p-1)+1 .
\]
In particular the order is \(N^{1/D}\), and for a prime field the exact leading equivalent is \(c_p N^{1/(p-1)}\), with additive error \(O_p(1)\). The infinite-field answer is 2 for \(N\ge2\). In \(I(2k,k)=\overline{\mathrm{KG}(2k,k)}\) the parts are complementary pairs and \(N=\frac12\binom{2k}{k}\), so this yields an exponential finite-field/infinite-field gap in the ground-set size. The lower bound applies also to \(I(n,k)\) for \(n\ge2k\) by restricting to all \(k\)-sets of a fixed \(2k\)-set.

To prove the lower bound, let \(M\) be the \(N\times N\) cross-submatrix between the first and second vertices of the \(N\) pairs in any fitting matrix of rank \(r\). Its diagonal is zero and every off-diagonal entry is nonzero. Therefore \(I_N=J_N-M^{\circ(q-1)}\), where \(\circ\) denotes entrywise power. Factor \(M_{ij}=u_i\cdot v_j\) in dimension \(r\). Frobenius gives
\[
 M_{ij}^{q-1}=\prod_{j'=0}^{a-1}\left(\sum_{b=1}^r
              u_{ib}^{p^{j'}}v_{jb}^{p^{j'}}\right)^{p-1}.
\]
Each factor, as a matrix indexed by \(i,j\), has rank at most \(\binom{r+p-2}{p-1}\) by expansion into products of two degree-\((p-1)\) monomials, one on each side. The rank of an entrywise product is at most the product of the ranks by expanding outer products. Thus \(N\le1+\binom{r+p-2}{p-1}^a\). The conclusion follows from the elementary upper bound on the binomial by \((r+p-2)^{p-1}/(p-1)!\).

For the upper bound, let \(\beta_1,\ldots,\beta_a\) be an \(\mathbb F_p\)-basis of \(\mathbb F_q\). Choose \(m\) with \(\binom m{p-1}^a\ge N\), and label each part by a different tuple \(\mathbf S=(S_1,\ldots,S_a)\) of \((p-1)\)-subsets of \([m]\). Give both vertices of a part the same vector \(({\bf1}_{S_1},\ldots,{\bf1}_{S_a},1)\) and use the diagonal bilinear form with weights \(\beta_j\) on block \(j\), \(\sum_j\beta_j\) on the last coordinate. Their pairing is
\(\sum_j\beta_j(|S_j\cap T_j|+1)\).
It is zero exactly when all the subset labels coincide: equal subsets give \(p=0\) in their component, while different subsets give a nonzero residue among \(1,\ldots,p-1\), and the basis prevents cancellation. Thus the off-diagonal pattern is exact; the main diagonal is zero and is allowed by our convention. The rank is at most \(am+1\). Take \(m=\lceil c_p N^{1/D}\rceil+p-2\) and use \(\binom m{p-1}\ge(m-p+2)^{p-1}/(p-1)!\). Over an infinite field, give part \(i\) the two vectors \((1,t_i),(-t_i,1)\) in a dot product, choosing distinct \(t_i\) with \(1+t_it_j\ne0\) for distinct \(i,j\). Rank one cannot fit a noncomplete graph with no isolated vertices, since a symmetric rank-one matrix is a nonzero scalar times a vector outer product.

## 2. A general diagonal rigidity bound

Let \(A\) be symmetric of rank \(r\) over any field, invariant under a transitive group of simultaneous row and column permutations, and of order \(N\). For every diagonal \(D_F\) with support \(F\),
\[
 \operatorname{rank}(A+D_F)\ \ge\ r+|F|(1-2r/N).                 \tag{1}
\]
In particular zero is a minimizing diagonal change if \(r\le N/2\), and is uniquely minimizing when \(r<N/2\).

Factor \(A=V^TSV\) via the nondegenerate symmetric form \(S\) on the quotient by the kernel, with \(V\) of full row rank \(r\). Write \(T=[N]\setminus F\), \(r_T=\operatorname{rank} V_T\). For any \(x\in\ker(A+D_F)\), put \(y=SVx\). The rows in \(T\) give \(V_T^Ty=0\), allowing at most \(r-r_T\) dimensions for \(y\). Given \(y\), the rows in \(F\) uniquely determine \(x_F\) since its diagonal change is invertible, and \(V_T x_T=S^{-1}y-V_Fx_F\) allows at most \(|T|-r_T\) remaining dimensions. Hence the rank is at least \(r+|F|-2(r-r_T)\). The column matroids of \(A\) and \(V\) agree. Averaging the intersection of any one column basis with \(T\) over the transitive group gives \(r_T\ge r|T|/N\): each basis translate is independent, and each coordinate is used with probability \(r/N\). This proves (1).

## 3. Exact reduction of all binary threshold complements when \(n\ge4k\)

On the \(k\)-sets of \([n]\), let \(A\) be the ordinary loopless adjacency of the graph where distinct sets are adjacent when they meet in at least \(s\) elements, \(1\le s<k\). For \(j\le k\), let \(W_j\) have its rows indexed by \(j\)-sets, columns by \(k\)-sets, with entries \(1_{\{J\subseteq K\}}\). Define \(c_j=(-1)^{j-s}\binom{j-1}{s-1}\) for \(s\le j\le k\), reduced modulo two. Binary minimum rank is the rank of the explicit single matrix
\[
 B=A+(1+c_k)I=\sum_{j=s}^{k-1} c_j\, W_j^T W_j,\qquad n\ge4k,
\]
and this is the **unique** minimizing diagonal completion. Indeed \(\mathbf1_{h\ge s}=\sum_{j=s}^h(-1)^{j-s}\binom{j-1}{s-1}\binom h j\) by binomial inversion. The last term \(j=k\) is \(c_k I\) and the diagonal of the full sum is one. The rank of \(B\) is at most \(\sum_{j=0}^{k-1}\binom n j\), which is strictly below \(\frac12\binom n k\) for \(n\ge4k\): bound the sum by \(\binom n{k-1}(n-k+2)/(n-2k+3)\) by geometric comparison, then divide by \(\binom n k\). Apply (1), since every fit differs from \(B\) only on the diagonal over \(\mathbb F_2\). For \(s=1\) the minimizing diagonal is zero. This reduces every such minimum to ordinary rank of one fixed matrix, without optimizing a diagonal.

For \(s=1\) there is a closed evaluation along every congruence \(n\equiv2k-1\pmod{2^\ell}\) with \(2^\ell>2k\) and \(n\ge4k\):
\[
 \mathrm{mr}_{\mathbb F_2}(I(n,k))=\binom n{k-1}
                         -\mathbf1_{\{k\ \mathrm{is\ a\ power\ of\ two}\}}.
\]
Here is a direct calculation. Over \(\mathbb Q\), let \(U_j\) be the span of vectors \(v_J(K)=1_{\{J\subseteq K\}}\), \(|J|=j\). The spaces are nested by summing over \(j+1\)-sets above \(J\), and \(\dim U_j=\binom n j\). For completeness, full incidence rank follows by induction on \(j\): compare two \(k\)-sets differing by a swap \(x,y\) in a putative column dependence. This yields a \((j-1,k-1)\) incidence dependence on \([n]\setminus\{x,y\}\), which vanishes by induction since \(n-2\ge(j-1)+(k-1)\). The coefficients of adjacent \(j\)-sets then agree; the common value is zero by summing in a \(k\)-set. The case \(j=0\) is plain.

The disjointness matrix \(K_0\) acts on \(U_j/U_{j-1}\) by \((-1)^j\binom{n-k-j}{k-j}\): \(K_0v_J\) is \(\binom{n-k-j}{k-j}\) times the disjointness indicator from \(J\), and the latter expands by inclusion–exclusion over all subsets of \(J\). Thus \(A=J_N-I-K_0\) acts there for \(1\le j\le k\) with eigenvalue \(\lambda_j=-1-(-1)^j\binom{n-k-j}{k-j}\), multiplicity \(\binom n j-\binom n{j-1}\); on constants its value is \(\lambda_0=N-1-\binom{n-k}{k}\). On the integral sum-zero sublattice the characteristic polynomial has just the \(j=1,\ldots,k\) factors, and \(\prod_{j=1}^k(A-\lambda_j I)=0\) there, by the quotient filtration modulo constants over \(\mathbb Q\). The identity is integral and reduces on the binary sum-zero space (spanned by differences of coordinate vectors). In the stated congruence, the binomial for \(0\le j<k\) is even by base-two digits: the low digits of its upper argument are \(k-j-1\), whose bits cannot contain those of \(k-j\). At \(j=k\) it equals one. Therefore on the binary sum-zero space the annihilator has a *simple* zero factor, and the rank there is exactly the multiplicity of eigenvalue 1, namely \(\binom n{k-1}-1\). If \(N\) is odd, split off constants with eigenvalue zero; if \(N\) is even, the one-dimensional quotient has eigenvalue 1 and adds one to the rank. Lucas parity gives \(N\) odd exactly when \(k+(k-1)\) has no binary carry, i.e. \(k\) is a power of two. This proves the formula.

The arguments above do not determine all binary threshold ranks at \(2k<n<4k\), or the sharp leading coefficient over nonprime finite fields in §1. Those are distinct from the original real AIM question.
