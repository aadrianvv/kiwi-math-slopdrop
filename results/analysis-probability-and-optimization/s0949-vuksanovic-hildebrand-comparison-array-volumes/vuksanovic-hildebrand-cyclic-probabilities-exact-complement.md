# Exact cyclic comparison feasibility and a sharp noncyclic volume law

Research draft; internally checked, not externally refereed.

For \(n\ge3\), call \(x=(x_1,\dots,x_n)\in[0,1]^n\) cyclic if there are independent real \(U_1,\dots,U_n\) with no pair ties and with \(\mathbb P(U_i<U_{i+1})=x_i\) (indices cyclic). Let \(p_n\) be the cyclic volume as in [Vuksanović–Hildebrand, *On cyclic and nontransitive probabilities* (2021), §6, first question](https://arxiv.org/pdf/2012.05198#page=20). Their question asks whether \(-n^{-1}\log(1-p_n)\) converges, and their bounds give the possible range \([\log(\pi/2),\log 4]\). The answer is
\[
 \boxed{\quad 1-p_n=2^{1-n}\bigl(1+O(e^{-c_0 n})\bigr),\qquad
          \lim_{n\to\infty}-n^{-1}\log(1-p_n)=\log2.\quad}
\tag{1}
\]
Here \(c_0>0\) is absolute. A shorter direct comparison below gives the same exact leading term with \(O(n^{-1})\) relative error. Simple bounds valid for every \(n\ge3\) are
\[
 2\bigl(2^{-n}-(\pi/8)^n\bigr)\le 1-p_n\le 2^{2-n}.
\tag{2}
\]

There is also a finite explicit weak/strict feasibility test. For \(y\in[0,1]^n\), define \(D_n(y)\) to mean that **every cyclic shift** of the \(n\)-edge weighted path with edge weights \(\sqrt{y_1},\ldots,\sqrt{y_n}\) has adjacency spectral radius strictly below \(1\). The two endpoints of the path represent two distinct copies of the chosen cut vertex. Then
\[
 \boxed{\quad x\text{ is noncyclic}\quad\Longleftrightarrow\quad
       D_n(x)\ \text{or}\ D_n(\mathbf1-x).\quad}
\tag{3}
\]
The two regions in (3) are disjoint: every length-two subpath is seen in some cut, so \(D_n(y)\) implies \(y_i+y_{i+1}<1\) for all \(i\). Testing the paths by tridiagonal pivots gives an elementary quadratic-time algorithm.

## 1. Why a one-sided spectral obstruction is necessary

We use the following weighted cycle fact: if a weighted blow-up of a cycle has pair densities at least \(1-y_i\) and has no transversal, then at least one of its \(n\)-edge cut paths with the edge weights \(\sqrt{y_i}\) has spectral radius at least \(1\). This is the weighted cycle star-decomposition theorem of [Csikvári–Nagy, Theorem 5.10, plus their tree criterion Theorem 3.1](https://arxiv.org/pdf/1407.7873#page=16); §4 below records a self-contained proof of the needed direction (the cited cycle proof is printed as a sketch).

If \(U_i\) have finite pair-disjoint supports, regard their outcomes as weighted classes and join consecutive outcomes whenever \(U_i<U_{i+1}\). A cycle transversal is impossible, while the densities are exactly \(x_i\). The weighted cycle fact gives failure of \(D_n(\mathbf1-x)\). The same argument with all signs reversed gives failure of \(D_n(x)\). Arbitrary independent tie-free variables reduce by approximation: use a common bounded increasing transformation and round to a mesh, with fixed different labels for the different variables within each bin. The pair comparison error tends to zero by absence of ties; a maximum of finitely many spectral radii is continuous. Thus both spectral conditions can fail only in the claimed weak direction even at boundary comparisons.

## 2. The cut-path certificate is sufficient on the correct side

On a path with deficits \(y_i\), positive definiteness of \(I-\)adjacency is equivalent to all successive pivots \(s_0=1,\ s_{j+1}=1-y_j/s_j\) being strictly positive. Thus a cut with spectral radius at least \(1\) gives a first nonpositive pivot. Work first on the high side \(x_i+x_{i+1}>1\) for all \(i\), so \(y_i=1-x_i<1\) and \(y_i+y_{i+1}<1\). Rotate indices so the failing cut is the ordered list \((y_n,y_1,\ldots,y_{n-1})\).

Set \(U_n=0\). For \(1\le i<n\), prescribe \(r_i=\mathbb P(U_i>0)\) with
\[
 r_1=1-y_n,\qquad r_{n-1}=y_{n-1}.
\]
For intermediate indices choose greedily \(r_{i+1}=f_{y_i}(r_i)\), \(1\le i\le n-3\), where \(f_y(r)=\max(0,1-y/r)\) for \(r>0\), and \(f_y(0)=0\). The cut-pivot condition ensures
\(r_{n-1}\ge f_{y_{n-2}}(r_{n-2})\): if a pivot failed before the last edge the clipped sequence is already zero; if no earlier failure, the pivot on the last edge is nonpositive exactly when its preceding value is at most \(y_{n-1}\). This assertion includes a zero pivot or a deficit equal to zero; the clipped iteration stays at zero after the first failure.

For every edge \(i\to i+1\) with \(1\le i\le n-2\), independence forces the comparison range
\[
 (1-r_i)r_{i+1}\ \le\ x_i\ \le\ 1-r_i(1-r_{i+1}).
\tag{4}
\]
Its upper bound holds by the pivot construction. For a greedy step its lower bound holds directly: if \(r_i\le y_i\), the next \(r_{i+1}\) is zero; otherwise using \(r_{i+1}=1-y_i/r_i\) reduces the inequality to \(r_i^2-2r_i y_i+y_i\ge0\). **For the final, non-greedy edge \(i=n-2\)**, it holds because \(r_{n-1}=y_{n-1}\le1-y_{n-2}=x_{n-2}\), by the high-side condition. This final inequality is necessary to complete the construction.

Fill in exact values in (4) simultaneously as follows. Independently choose the signs of \(U_i\) with the specified \(r_i\). For each neighboring pair, the probability with opposite signs that is forced successful is \((1-r_i)r_{i+1}\); the mass of equal-sign pairs is \(r_i r_{i+1}+(1-r_i)(1-r_{i+1})\). Pick the same conditional comparison probability on the two equal-sign cases to give \(x_i\) (if this mass vanishes, (4) already forces equality). On a linear chain, arbitrary successive conditional comparison probabilities \(b_i\) are realized by disjoint two-point laws on \(\{-i,i\}\) with \(\mathbb P(W_{i+1}=i+1)=b_i\). Affinely move one such family into a strictly negative interval for the negative conditional laws and another into a strictly positive interval for the positive conditional laws. The two comparisons with the constant \(U_n=0\) are exactly the prescribed \(x_n,x_{n-1}\). All choices can be independent, with no pair ties.

On the low side \(x_i+x_{i+1}<1\) for all \(i\), reflect to the high side. If neither all-high nor all-low holds, [Vuksanović–Hildebrand Lemma 4.2](https://arxiv.org/pdf/2012.05198#page=13) already makes the tuple cyclic for \(n\ge4\), including equal neighboring sums. At the removable endpoint of their construction, when the denominator \(1-x_n\) is zero, the numerator \(x_1\) is also zero by the chosen inequality, and any value for that conditional probability gives the required zero comparison product. For \(n=3\), the Trybuła–Suck criterion in their Lemma 2.3 gives the same conclusion: sort the coordinates \(a\le b\le c\), so \(a+b\le1\le b+c\) in the mixed case; hence \(a+bc\le1\) and \(1-c+(1-a)(1-b)\le1\). On the mixed side neither \(D_n\) holds, by the length-two subpath test. Together with §1 this proves (3) for every tuple, including the boundaries of either array.

## 3. Exact leading volume, with error

For a fixed ordered path with independent uniform \(y_i\), pivot survival on the first step has probability \(1\), and the new pivot is uniform on \([0,1]\). Given the current pivot \(s>0\), the next step survives with probability \(s\); conditional on its survival the new pivot is uniform on \([0,1]\) regardless of \(s\). Induction gives fixed-cut survival probability \(2^{1-n}\), an upper bound for \(\operatorname{vol}(D_n)\).

### 3.1. Exact circular-pivot volume

Let \(E_n\subset[0,1]^n\) consist of \(y\) for which the cyclic adjacency \(W\) with edge weights \(\sqrt{y_i}\) has \(\rho(W)<1\). For \(r_i\in(0,1)\) set \(y_i=r_i(1-r_{i+1})\) cyclically. Then
\[
 I-W=B^{\mathsf T}B,\qquad B_{ii}=\sqrt{r_i},\quad B_{i,i+1}=-\sqrt{1-r_{i+1}},
\]
with cyclic column indices and other entries zero. On \(\prod_i r_i>\prod_i(1-r_i)\), \(B\) is invertible, since \(\det B=\prod_i\sqrt{r_i}-\prod_i\sqrt{1-r_i}\), so \(y\in E_n\).

Conversely take \(y\in E_n\cap(0,1)^n\), and periodically extend its edge weights along the line. Every finite segment's adjacency has spectral radius at most \(\rho(W)\): a positive periodic Perron vector of \(W\) restricted to the segment is a super-eigenvector with this bound, because the two endpoint terms can only decrease. (Equivalently, conjugate by the diagonal of that vector to get the row-sum bound.) Thus every such segment's \(I-\)adjacency dominates \((1-\rho(W))I\). The terminal tridiagonal pivot, which is the reciprocal of the terminal inverse diagonal entry, is at least \(1-\rho(W)>0\).

Start the simultaneous circular recurrence at \(r_i^{(0)}=1\) for all \(i\), and set \(r_{i+1}^{(j+1)}=1-y_i/r_i^{(j)}\). These values are precisely finite-segment terminal pivots of length \(j+1\); they decrease by monotonicity of the update from the all-ones vector, so give a positive fixed vector \(r\), coordinatewise maximal among positive fixed vectors. Its entries are all \(<1\). The scalar fractional linear composition \(F\) around the cycle is defined on \([r_1,1]\) (iterates there dominate the positive orbit), with \(F(1)<1\). Therefore \(F'(r_1)\le1\): a larger derivative would give a second, larger fixed point by the intermediate value theorem, contradicting maximality. By the pivot equations,
\(F'(r_1)=\prod_i(1-r_i)/\prod_i r_i\). Equality would give \(\det B=0\) in the factorization above, contrary to \(y\in E_n\). Thus the fixed vector lies in the stated open set.

The map \(r\mapsto y\) is injective there. A single \(r_1\) determines its entire orbit. Two distinct fixed points of a fractional linear map have reciprocal derivatives, as follows by writing their divided difference (which is \(1\)) from the fractional linear formula; the identity has derivative \(1\). Hence at most one fixed point has derivative \(<1\). The Jacobian in absolute value is \(\prod_i r_i-\prod_i(1-r_i)\) on the open set, from its diagonal and cyclic terms. All coordinate boundaries in \(y\) have measure zero. Changing variables and applying \(r\mapsto1-r\) therefore gives the **exact volume**
\[
 \operatorname{vol}(E_n)
 =\tfrac12\int_{[0,1]^n}\left|\prod_i r_i-\prod_i(1-r_i)\right|dr
 =2^{-n}-\int \min\left(\prod_i r_i,\prod_i(1-r_i)\right)dr .
\tag{5}
\]
The subtracted integral is between \(0\) and \((\pi/8)^n\), by the geometric mean and \(\int_0^1\sqrt{r(1-r)}dr=\pi/8\).

### 3.2. Short comparison with all cuts

Every cut path has spectral radius at most \(\rho(W)\): take a nonnegative path vector and merge the two endpoint values \(u,v\) to \(\sqrt{u^2+v^2}\) at their one cycle vertex. This preserves the squared norm and only increases the quadratic numerator. Thus \(E_n\subset D_n\).

In the reverse direction let \(v\ge0\) be a Perron unit vector of \(W\). On the path cut at \(i\), use the trial vector \(w_jv_{i+j}\), \(0\le j\le n\), where \(w_j=\sin(\pi(j+1)/(n+2))\). Sum Rayleigh numerators as well as denominators over the \(n\) cuts. The denominator sum is \(\sum_j w_j^2\sum_i v_i^2\); the numerator sum is \(2\sum_j w_jw_{j+1}\sum_i\sqrt{y_i}v_iv_{i+1}\). Their ratio is \(\rho(W)\cos(\pi/(n+2))\), because \(w\) is the top eigenvector of the unweighted path. Some cut thus has spectral radius at least this ratio. For \(D_n(y)\), it follows that \(\rho(W)<\sec(\pi/(n+2))\). Scaling every \(y_i\) by \(\cos^2(\pi/(n+2))\) maps \(D_n\) into \(E_n\), losing the volume factor \(\cos^{2n}(\pi/(n+2))=1-O(n^{-1})\). This alone proves \(\operatorname{vol}(D_n)=2^{-n}(1+O(n^{-1}))\) using (5).

### 3.3. Exponential comparison error

For \(n\ge4\), split the cycle at vertices \(0,m=\lfloor n/2\rfloor\) into two paths of lengths \(L_1=m\), \(L_2=n-m\). Let \(G\) be the event that both half-path matrices \(I-\)adjacency are positive definite. The edge sets are independent and \(\mathbb P(G)=2^{2-n}\). Under \(G\) the two half paths are still independent. For one half of length \(L\), its positive path pivots are \(r_0=1,r_1,\ldots,r_L\). The triangular change of variables \(y_j=r_{j-1}(1-r_j)\) has Jacobian \(\prod_{j=1}^{L-1}r_j\), so conditional on its survival \(r_1,\ldots,r_{L-1}\) are independent with density \(2r\) and \(r_L\) is independent uniform on \((0,1)\). The reverse terminal pivot \(r_L^{\mathrm{rev}}\) is uniform as well by reflection symmetry, with no independence from the forward pivot claimed.

For a half path, eliminate its interior vertices and write the Schur complement on its two endpoints as \(\begin{psmallmatrix}u&-z\\-z&v\end{psmallmatrix}\). The tridiagonal inverse cofactor gives
\[
 0\le z=\frac{\prod_{j=1}^L\sqrt{y_j}}{\det(I-W_{\rm interior})}
 \le \sqrt{1-r_L}\prod_{j=1}^{L-1}\sqrt{\frac{1-r_j}{r_j}} .
\]
Here the leading \(L\)-vertex principal determinant is \(\prod_{j=1}^{L-1}r_j\), at most the interior determinant since the Schur pivot for the single added endpoint is at most one. Consequently \(\mathbb E(z\mid G)\le(\pi/4)^{L-1}\), by the beta density. Moreover \(v-z^2/u=r_L\) and \(u-z^2/v=r_L^{\mathrm{rev}}\), by further eliminating the first or last endpoint. Thus each \(u,v\) dominates a uniform pivot and differs from that pivot by a controlled error.

Write the first half's endpoints in order \(0,m\) and the second's in order \(m,0\). On \(D_n\), both half paths survive, and both cut paths at the two splitting vertices are positive definite. Eliminating interior vertices in these two cut paths gives, at their respective unduplicated middle vertices, positive Schur diagonals
\(\mu_0=u_1+v_2-1\), \(\mu_m=v_1+u_2-1\). After both endpoints are identified, the cycle Schur matrix has these diagonals and off-diagonal \(-(z_1+z_2)\). Hence on \(D_n\setminus E_n\) at least one of \(\mu_0,\mu_m\) lies in \((0,z_1+z_2]\).

Set \(\eta=(\pi/4)^{m/4}\). Under \(G\) the probability that some \(z_i>\eta^2\) is \(O(\eta)\) by the expectation bound; the probability that some \(u_i\) or \(v_i\) is less than \(\eta\) is also \(O(\eta)\) by its associated uniform pivot. On the remaining event all four diagonals differ from their associated uniform pivots by at most \(\eta^3\). For either sum defining \(\mu\), replace its first-half term by that uniform pivot. This uniform is independent of the entire second half under \(G\). The probability it lands in an interval of length \(2\eta^2+\eta^3\) given the second half is at most that length. This bounds the probability \(0<\mu\le2\eta^2\) on the remaining event without conditioning on the remaining event itself. Thus \(\mathbb P(D_n\setminus E_n\mid G)=O(\eta)\). Combining with \(\mathbb P(G)=2^{2-n}\) and (5) proves \(\operatorname{vol}(D_n)=2^{-n}(1+O(e^{-c_0n}))\) for an absolute \(c_0>0\). Finally the disjoint symmetry in (3) gives \(1-p_n=2\operatorname{vol}(D_n)\). This proves (1), and (5) with the single-cut upper bound proves (2).

### 3.4. The restricted nontransitive volume

In the notation of Vuksanović–Hildebrand, \(p_n^*\) is the volume of cyclic tuples all of whose coordinates exceed \(1/2\). The same argument determines the leading correction to this cube's volume:
\[
 \boxed{\quad 2^{-n}-p_n^*=
     \lambda_+^{\,n}\bigl(1+O(n^{-1})\bigr),\qquad
 \lambda_+=\frac14+\sqrt{\frac{1-\log2}{8}}.\quad}
\tag{6}
\]
Indeed, on this cube only \(D_n(\mathbf1-x)\) is possible, so \(2^{-n}-p_n^*=\operatorname{vol}(D_n\cap Q)\), where \(Q=[0,1/2]^n\) (its boundary is null). The sine squeeze in §3.2 holds also inside \(Q\), since its scaling maps the cube into itself. Thus \(\operatorname{vol}(D_n\cap Q)=(1+O(n^{-1}))\operatorname{vol}(E_n\cap Q)\).

In the change of variables in (5) restrict to \(\mathcal R=\{r:r_i(1-r_{i+1})\le1/2\ \forall i\}\). The replacement \(r_i\mapsto1-r_{-i}\) preserves this region and swaps the two products. Accordingly,
\[
 \operatorname{vol}(E_n\cap Q)=
 \int_{\mathcal R}\prod_i r_i\,dr-\int_{\mathcal R}\min\Big(\prod_i r_i,\prod_i(1-r_i)\Big)dr ,
\]
with the second integral at most \((\pi/8)^n\). The first is \(\operatorname{tr}(K^n)\), with
\[
 (Kf)(r)=\int_0^1 r\,\boldsymbol 1_{\{r(1-s)\le1/2\}}f(s)\,ds.
\]
For \(n\ge2\), this cyclic-kernel identity follows by taking the trace of the product of the two Hilbert–Schmidt operators \(K\) and \(K^{n-1}\) and using Fubini.

Write \(K=L-N\), where \(Lf(r)=r\int_0^1 f\) and \(Nf(r)=r\,\boldsymbol 1_{\{r>1/2\}}\int_0^{1-1/(2r)}f(s)\,ds\). Then \(N^2=0\); for \(u(r)=r\) and \(w=Nu\), \(K^2\) has image in \(\operatorname{span}(u,w)\). This span is \(K\)-invariant with \(Ku=u/2-w\) and \(Kw=b u\), where
\[
 b=\int_0^1 w(r)\,dr=\frac12\int_{1/2}^1 r(1-1/(2r))^2dr
 =\frac{2\log2-1}{16}.
\]
Thus \(\operatorname{tr}(K^n)=\lambda_+^n+\lambda_-^n\) for \(n\ge2\), where \(\lambda_\pm=1/4\pm\sqrt{(1-\log2)/8}\). Since \(0<\lambda_-<\lambda_+\) and \(\pi/8<\lambda_+\), the subtracted integral is also exponentially smaller than the leading term. This proves (6) via the sine squeeze. Neither a restricted relative exponential error nor a closed formula for the finite-\(n\) volumes is claimed.

## 4. Optional elementary justification of the weighted cycle necessity

This is the one direction of the prior weighted graph result used in §1. First, an ordered path with all positive pivots must have a transversal: if one successively tracks the mass \(r_j\) of reachable vertices in each class, the next unreachable class mass \(1-r_{j+1}\) satisfies \(r_j(1-r_{j+1})\le y_j\), since these pairs are all absent. Thus \(r_j\ge s_j>0\) inductively. This criterion is monotone in the deficits via nonnegative adjacency matrices.

Suppose a weighted \(n\)-cycle blow-up has no transversal. Compress every class to at most two points, preserving or increasing both incident densities: condition on the selected class vertex with all other laws fixed. The incident-density vector is in the convex hull of the conditional planar vectors. Pick a point of that hull dominating it coordinatewise and maximizing the sum of its coordinates, so on the hull boundary; at most two conditional vectors suffice. Repeat for each class. Now add any edges that do not create a transversal until saturated. If a class is singleton, split its vertex into the two endpoints of a cut path, preserving adjacent densities. No path transversal can occur. If an edge block is complete, the path obtained by omitting that block has no transversal, and its failure persists in the longer cut path containing it. An empty block similarly forces path failure (deficit one). All these conclusions persist for the original, possibly larger, deficits.

Otherwise all classes have two positive-weight vertices and every block has density strictly between zero and one. If neither side of any block has an isolated vertex, each block has a perfect matching. The matchings compose either to the identity, giving a transversal, or to a transposition. In the latter case any extra edge in any block reverses the final image for one starting point, again giving a transversal. Thus all blocks are exactly matchings and at least one matches the heavier vertex of its first class to the lighter of its next class (choose a heavier vertex arbitrarily in a tie). Cut a path so that this block is the second of its first three blocks. After the first block the pivot is at most the weight \(r\) of the heavier arrival vertex, because the missing density in a matching block is at least the weight of the lighter arrival vertex. In the second block let \(\ell\le1/2\) be the weight of the matched lighter vertex. Its deficit \(r(1-\ell)+(1-r)\ell\) makes the next pivot at most \(\ell\), if still positive. In the third block, in which this vertex is matched to a vertex of weight \(s\), the deficit \(\ell(1-s)+(1-\ell)s\) is at least \(\ell\), so that pivot fails. This applies also to the three-edge cut path when \(n=3\).

Finally suppose a vertex \(z_1\) in class one has no neighbor in the last class, orienting the cycle accordingly. Write \(w_1\) for the other vertex. From the last-class edge a potential transversal must enter at \(w_1\), so saturation makes \(z_1\) adjacent to both vertices of class two. Because the next block is not complete, \(w_1\) misses at least one vertex. If it misses both, neither vertex of class two can be reached, forcing the next block complete by saturation. Induct: a vertex \(z_i\) unreachable through the preceding links is adjacent to both vertices in class \(i+1\), and the reachable vertex \(w_i\) must connect exactly to the reachable \(w_{i+1}\) and miss \(z_{i+1}\). If both are missed before the last class, the next block is complete. If both last-class vertices are missed, they have identical neighbors in both adjoining classes (the edge to \(w_1\) is safe in either case and hence present); merge them into a singleton. In the remaining case each internal block has three edges and the closing block only the edge \(z_nw_1\): \(w_nw_1\) would complete a transversal and \(z_nw_1\) is safe.

Let \(r_i\in(0,1)\) be the weight of \(w_i\); now the internal deficits are \(y_i=r_i(1-r_{i+1})>0\), \(i<n\), and the closing density is \(r_1(1-r_n)\). Keep all internal deficits fixed and vary \(r_1=t\), setting \(r_{i+1}=1-y_i/r_i\). The allowable interval is \([t_0,1]\) where at \(t_0>0\) the last pivot is \(r_n=0\) and earlier pivots are positive. Indeed each successive fractional linear increasing function has its unique zero beyond the previous zero, by the blow-down to \(-\infty\) immediately above that earlier zero and the known positive value at the original \(r_1\). On this interval the final function is \(F(t)=a-b/(t-p)\), with \(b>0\) and pole \(0\le p<t_0\); this follows from the recursion, the pole being the previous pivot's zero. Therefore the closing density
\(t(1-F(t))=(1-a)t+b+bp/(t-p)\) is convex, and at one endpoint it is at least its original value. At this endpoint there is a singleton (first or last class), and the other densities have not decreased. The singleton case finishes the necessity. This is the weighted version of the saturation and endpoint shift in [Nagy, *A multipartite version of the Turán problem* (2011), §4](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v18i1p46/pdf#page=9), here with a direct fractional-linear argument.

## 5. Priority

Vuksanović–Hildebrand (2021), §6 explicitly asks for the precise exponential limit; their §1 says a complete cyclic tuple characterization for \(n\ge4\) was not known to them. Their mixed-side construction, the Trybuła–Suck triple criterion, and Csikvári–Nagy's prior weighted obstruction are not new. The independent-clock anchor fills the converse in the unmixed sectors, and the path pivots, circular-pivot change of variables, and cut comparisons yield the exact asymptotic. Searches for follow-ups of Vuksanović–Hildebrand's cyclic volume question did not locate the value \(\log2\), the full exact comparison criterion, or the restricted correction (6). The recent [arXiv:2612.23464](https://arxiv.org/abs/2612.23464) concerns different complete bipartite and cycle-flower density-Turán questions.
