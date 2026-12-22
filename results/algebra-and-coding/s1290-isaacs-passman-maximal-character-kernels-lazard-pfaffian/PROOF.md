# The Isaacs–Passman maximal-character kernel conjecture in two logarithmic regimes

Let \(p^e\) be the highest irreducible complex character degree of a finite \(p\)-group \(G\). [Isaacs–Passman, *A characterization of groups in terms of the degrees of their characters II*, pp. 470–471 (1968)](https://msp.org/pjm/1968/24-3/pjm-v24-n3-p08-p.pdf#page=5) conjecture that \(G\) is character regular (the intersection of the kernels at degree \(p^e\) is trivial) if \(e<p\). They also restate the stronger property \((*)\), already posed in their reference [5], Passman's 1966 paper: **given any \(p-e\) nonidentity elements, there is a single degree-\(p^e\) irreducible character with none of those elements in its kernel**. Their 1968 Theorem 1.5 already proves \((*)\) in nilpotence class at most two, and Proposition 1.4 already gives sharp class-two examples. Passman restates character regularity as [Problem 1.4 in his 2010 survey](https://people.math.wisc.edu/~passman/charprob.pdf#page=2); it also appears as [Kourovka Notebook Problem 18.77](https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/11/21tkt.pdf#page=133) in the 21st edition.

**Theorem.** For odd \(p\), both statements hold for every finite \(p\)-group of nilpotence class \(<p\), with no bound on its exponent, and for every finite quotient of a uniform pro-\(p\) group, with no nilpotence-class condition on the quotient. More precisely, if at least one largest orbit in the logarithmic character model below has associated alternating form with \(2k\) nonzero elementary cyclic factors, where \(k<p\), then a single largest-degree irreducible character can avoid any specified list of at most \(p-k\) nonidentity elements. In either case \(k\le e\), which gives the conjectured \(p-e\) guarantee if \(e<p\). No claim is made for unrestricted finite \(p\)-groups.

## 1. The additive character parameter space

We use [Boyarchenko–Sabitova, Theorem 2.6 and formula (2.7)](https://arxiv.org/pdf/math/0608126#page=12). In the first case the group is \(\exp L\), where \(L\) is its finite Lazard Lie ring. In the second case write \(G=U/N\) for a uniform pro-\(p\) group \(U\) and an open normal subgroup \(N\); let \(L=\operatorname{Lie}(U)\). In each case the exponential is a bijection on the indicated ambient Lie object, equivariant for conjugation, and the ambient irreducible characters are indexed by its coadjoint orbits \(\mathcal O\) on the additive dual, with
\[
 \chi_{\mathcal O}(\exp x)=|\mathcal O|^{-1/2}\sum_{\lambda\in\mathcal O}\lambda(x).
 \tag{1}
\]
For the finite Lazard case set \(W=0\). In the uniform case let \(W\) be the closed additive span of \(\log N\). We show \(W=\log N\), and that the allowed orbits for the quotient are exactly those in \(W^\perp\).

Indeed, by (1) a representation kills \(N\) if and only if every \(\lambda\) in its orbit is trivial on \(\log N\): the normalized character is the average of complex units, and equals 1 exactly when every term equals 1. Since \(N\) is normal, \(\log N\) and its additive span are invariant under the adjoint action, so \(W^\perp\) is a union of orbits. Choose \(r\) with \(U^{p^r}\subseteq N\). By the standard uniform logarithm, stated in the proof of [Boyarchenko–Sabitova, Theorem 2.6, PDF p. 13](https://arxiv.org/pdf/math/0608126#page=13), \(\exp(p^rL)=U^{p^r}\) and \(\exp\) induces a bijection \(L/p^rL\to U/U^{p^r}\). In particular \(p^rL\subseteq W\). Summing the squared character degrees of \(G\) using (1) gives
\[
 |U:N|=\sum_{\mathcal O\subseteq W^\perp}|\mathcal O|=|W^\perp|=|L:W|.
\]
Thus \(W/p^rL\) contains precisely as many points as the image of \(\log N\), which is in bijection with \(N/U^{p^r}\); it coincides with that image. Taking preimages under the level-\(r\) logarithm proves \(W=\log N\).

It follows in both cases that the parameter set is the finite dual \(D=(L/W)^*\), that \(|D|=|G|\), and that for every nonidentity element \(g\in G\) a logarithmic representative \(x\) has nonzero class in the finite additive group \(L/W\). In the uniform case choose any lift \(\exp x\) of \(g\); it is outside \(N\), so \(x\notin W\). For any \(\lambda\in D\) with \(\lambda(x)\ne1\), (1) shows that \(g\) is not in the kernel of \(\chi_{\mathcal O(\lambda)}\). This last implication uses only the convex average of unit values, not centrality of \(g\).

For \(\lambda\in D\), let \(B_\lambda(x,y)=\lambda([x,y])\). The coadjoint stabilizer is \(\exp(\operatorname{rad}B_\lambda)\), since
\[
 (\operatorname{Ad}(\exp x)-1)L=(\operatorname{ad}x)L.
 \tag{2}
\]
In the finite Lazard case, \(\exp(\operatorname{ad}x)-1=(\operatorname{ad}x)B\) with \(B\) the identity plus an integral nilpotent polynomial in \(\operatorname{ad}x\), using class \(<p\). In the uniform case \([L,L]\subset pL\); \(B=\sum_{j\ge0}(\operatorname{ad}x)^j/(j+1)!\) converges to an integral automorphism congruent to the identity modulo \(p\), since \(j-v_p((j+1)!)\ge1\) for \(j\ge1\), \(p\) odd. Thus (2) follows in both cases. The group-index and additive-index counts agree: for a finite Lie ring this is cardinality under \(\exp\); in the uniform case take a deep \(p^rL\) contained in the radical and apply the same congruence bijection. Each orbit has size \(|L/\operatorname{rad}B_\lambda|\), and by (1) its degree is its square root. In particular, the term “nonzero elementary cyclic factors” in the theorem means those of the finite abelian group \(L/\operatorname{rad}B_\lambda\).

## 2. One homogeneous polynomial certifies maximal degree

The trivial group is immediate. Write
\[
 L/W\simeq \bigoplus_{j=1}^{m}\mathbb Z/p^{a_j}\mathbb Z,\qquad a=\max_j a_j,
\]
so additive characters are parametrized by \(u=(u_j)\) modulo \(p^{a_j}\), and a character's value on a vector with components \(y_j\) is \(\exp(2\pi i\sum_j u_jy_j/p^{a_j})\). Fix additive generators \(v_1,\ldots,v_s\) of \(L\) (a \(\mathbb Z_p\)-basis in the uniform case). If \(c_{i\ell,j}\) are integer representatives for the coordinates of \([v_i,v_\ell]\) in \(L/W\), with skew signs across the diagonal, form the alternating matrix
\[
 M(u)_{i\ell}=\sum_j p^{a-a_j}c_{i\ell,j}u_j .
\]
This makes sense even if there is no Lie bracket on \(L/W\): only images of brackets from \(L\) are used. The image of the reduction modulo \(p^a\) of \(M(u)\) has size \(|L/\operatorname{rad}B_\lambda|\). Indeed, the column or row span gives all the values of the associated bicharacters \(B_\lambda(v,-)\) on the generators; evaluating on a generating set is injective, and as \(v\) varies the coefficients of the generators fill all combinations modulo \(p^a\).

Over \(\mathbb Z_p\), an alternating matrix is congruent by an invertible matrix to a direct sum of blocks \(p^{w_j}\bigl(\begin{smallmatrix}0&1\\-1&0\end{smallmatrix}\bigr)\), in nondecreasing valuations \(w_j\ge0\), and zero blocks. To see this, pivot on an entry of smallest valuation, rescale by a unit, and clear both entries to every other coordinate by integral simultaneous row and column operations (all those entries are divisible by the pivot). The ideal of principal \(2j\)-Pfaffians is invariant under congruence: they are the coefficients of the \(j\)-th exterior divided power of the alternating two-form, or equivalently use its exterior power and cancel the common factor \(j!\) over \(\mathbb Z_p\). Their least valuation is therefore the sum of the \(j\) smallest block valuations, with \(+\infty\) if there are too few blocks. Consequently the exponent of the irreducible degree at \(u\) is
\[
 \sum_j(a-w_j)_+
 = \max_{0\le j\le s/2}\left(ja-\min_{|I|=2j}v_p(\operatorname{Pf}M(u)_I)\right),
 \tag{3}
\]
where the zeroth Pfaffian is 1, and each block with \(w_j<a\) contributes two cyclic factors of positive exponent to the image.

Choose \(u^0\) of maximal exponent \(e\) with \(2k\) nonzero cyclic factors, \(k<p\); \(k\le e\) holds because each of its \(k\) contributing blocks adds at least one to \(e\). A principal \(2k\)-Pfaffian \(P(u)\) satisfies \(v_p(P(u^0))=ka-e\) by (3). It is homogeneous of degree \(k\) in the additive-dual parameters. Let \(b\) be the minimum valuation of its coefficients. Then \(b\le ka-e\); if \(b<ka-e\), the nonzero polynomial \(\overline{p^{-b}P}\) of degree \(k<p\) has a nonzero value somewhere on \(\mathbb F_p^m\), since a polynomial of degree \(<p\) in each variable cannot vanish on the entire grid. For any lift to integral parameters this would give a degree exponent \(>e\) in (3), a contradiction. Thus \(b=ka-e\). We obtain a nonzero homogeneous polynomial
\[
 P_0=\overline{p^{-(ka-e)}P}\in\mathbb F_p[u_1,\ldots,u_m]
\]
of degree \(k\) such that every parameter whose reduction satisfies \(P_0\ne0\) has maximal degree. The argument includes \(e=k=0\), with \(P_0=1\).

## 3. Simultaneously avoiding kernels

Take \(t\in[1,p-k]\) and nonidentity elements \(g_1,\ldots,g_t\) with logarithmic representatives \(x_i\). By §1 each \(x_i+W\ne0\), so there is \(d_i\ge0\) for which \(p^{d_i}x_i+W\) has additive order exactly \(p\). Its evaluation under \(\lambda\) is a \(p\)-th root of unity whose exponent is a nonzero linear form \(\ell_i(\overline{u})\) on \(\mathbb F_p^m\): in each additive cyclic summand the coordinates of an order-\(p\) vector are multiples of \(p^{a_j-1}\), with at least one multiplier nonzero modulo \(p\). If \(\ell_i(\overline u)\ne0\), then \(\lambda(x_i)\ne1\), so the corresponding irreducible does not kill \(g_i\).

It remains to find \(\overline u\) at which \(P_0\) and all these linear forms are nonzero. Pass by an invertible linear change over \(\mathbb F_p\) to the affine chart \(\ell_1=1\). The homogeneous polynomial \(P_0\) and each remaining homogeneous linear form remain nonzero polynomials after dehomogenization (a homogeneous polynomial is recovered by rehomogenizing its specialization). Their product has total degree at most \(k+t-1\le p-1\), so is nonzero at some point of that chart by the grid nonvanishing property. Any integral lift of that parameter gives the required single maximal-degree character. The empty list is trivial. This proves the theorem, including the simultaneous property \((*)\) in its two group classes when \(e<p\).

The same argument even guarantees at least
\[
 (1-1/p)\left(1-\frac{k+t-1}{p}\right)|G|\,p^{-2e}
\]
distinct largest-degree irreducibles avoiding the list: use the Schwartz–Zippel zero bound separately on each chart \(\ell_1=c\ne0\), lift uniformly to \(D\), and divide by the common maximal orbit size \(p^{2e}\).

## Prior scope

The original 1968 paper, [pp. 471–472, Proposition 1.4 and Theorem 1.5](https://msp.org/pjm/1968/24-3/pjm-v24-n3-p08-s.pdf#page=6), proves \((*)\) in class at most two and constructs class-two examples showing that, for every \(p>e\), one cannot guarantee avoidance of \(p-e+1\) elements (and that regularity itself can fail at \(e\ge p\)). Those are exact antecedents, not new cases here. The new scopes are the full Lazard range above class two and finite quotients of uniform pro-\(p\) groups, with the invariant-factor strengthening and the quantitative avoidance count. The orbit method itself, the stabilizer formula (also [O'Brien–Voll, Theorem 3.1](https://www.math.auckland.ac.nz/~obrien/research/characters.pdf#page=7)), and ordinary alternating-matrix reduction are prior tools. A targeted search did not locate this extension of \((*)\) or a full solution of the original unrestricted conjecture.
