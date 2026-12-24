# Karasev's two-Euclidean Petty problem in all sufficiently large dimensions

Research manuscript, 17 December 2026. Independent proof audit passed; final priority checking remains separate.

**Theorem.** Suppose positive integers \(a,b\) vary so that
\[
a+b\longrightarrow\infty,\qquad
\min(a,b)/\log(a+b)\longrightarrow\infty.
\]
Then \(\mathbb E^a\oplus_1\mathbb E^b\) contains \(a+b+1\) equidistant points for every sufficiently late pair in the sequence. In fact the two projected point sets can be taken to lie on centered spheres except for at most one extra point in the parity case described below.

**Corollary.** For all sufficiently large \(a+b\), with no restriction on the aspect ratio, \(\mathbb E^a\oplus_1\mathbb E^b\) contains \(a+b+1\) equidistant points.

The norm here is \(\|(x,y)\|=\|x\|_2+\|y\|_2\). Roman Karasev proposed this two-Euclidean-summand family as a possible counterexample to the 1971 Petty equilateral-set conjecture, as recorded by [Swanepoel, *Combinatorial distance geometry in normed spaces*, §3](https://arxiv.org/abs/1702.00066) and [Lin, *Equilateral sets in the \(\ell_1\) sum of Euclidean spaces*, 2020](https://doi.org/10.1007/s13366-019-00455-w), [author-accessible PDF](https://eprints.lse.ac.uk/100995/1/Lin2019_Article_EquilateralSetsInTheEll1_1SumO.pdf). Lin proved the bound for several residue classes and a condition for other cases, including all \(b\ge a^2+a\) (up to symmetry). His construction was not generally sufficient in proportional dimensions; his paper leaves the full family open. The result here reduces it to finitely many dimension pairs. We make **no claim** about resolving any specific low missing pair, a numerical universal cutoff, maximum cardinality, or Petty's general normed-space conjecture.

## 1. Random Fourier partition

Assume \(a\le b\), put \(m=a+b+1\), \(u=a/(m-1)\), \(v=b/(m-1)=1-u\). First suppose the nontrivial characters of the cyclic group \(G=\mathbb Z/m\mathbb Z\) can be partitioned into conjugation-invariant sets \(\mathcal A,\mathcal B\) of sizes \(a,b\). This is always possible for even \(m\), since the unique nontrivial real character is put in the odd-sized class. For odd \(m\) it is possible when \(a,b\) are even. The case \(a,b\) both odd is treated in §3.

We use normalized averages \(\mathbb E_g=\frac1m\sum_{g\in G}\), \(\ell^p\) norms with this normalization, and \(\widehat f(\chi)=\mathbb E_g f(g)\overline{\chi(g)}\). For \(\chi\ne1\) define \(\eta_\chi=u-\mathbf1_{\mathcal A}(\chi)\) and put
\[
L(g)=m^{-1}\sum_{\chi\ne1}\eta_\chi\chi(g).
\]
Thus \(L\) is real even, \(L(0)=0\), \(\widehat L(1)=0\), and
\[
\|L\|_2^2=\frac{(m-1)uv}{m^2}. \tag{1}
\]
There exist such partitions for which, with absolute implied constants,
\[
\begin{split}
 \|L\|_\infty &\ll \frac{\sqrt{a\log m}}{m},\qquad
 \|L\|_4^2 \ll \frac{a}{m^2},\\
 \max_{\chi\ne1}|\widehat{L^2}(\chi)| &\ll \frac{\sqrt{a\log m}}{m^2},\qquad
 |\mathbb E_g L(g)^3|\ll \frac{a^{3/2}}{m^{13/4}}. \tag{2}
\end{split}
\]

Here is the fixed-cardinality proof. Choose the required number \(t\) of conjugate pairs for \(\mathcal A\) uniformly from the \(K\) pairs, and treat any nontrivial self-conjugate character deterministically. We have \(t\asymp a\), \(K\asymp m\) in the theorem's regime. If \(r=t/K\), then \(r=u+O(1/m)\). Write \(z_i=r-\mathbf1_{\{i\ {\rm selected}\}}\) for the \(i\)-th pair block, so \(\sum_i z_i=0\), \(\sum_i |z_i|^j=O_j(a)\) for \(j\ge2\), and the list of \(z_i\) is a uniform permutation of a fixed list. For distinct indices,
\[
|\mathbb E z_{i_1}\cdots z_{i_s}|\ll_s a^{\lfloor s/2\rfloor}/m^s \quad (s\le6).
\tag{3}
\]
Indeed the expectation is the elementary symmetric polynomial \(e_s\) of the list divided by \(\binom Ks\); by Newton identities \(e_s\) is a fixed linear combination of power-sum products indexed by partitions of \(s\) with no part 1, each having at most \(\lfloor s/2\rfloor\) factors. For a normal pair block let \(\eta_i=u-\mathbf1_{\{i\ {\rm selected}\}}\). A mixed product on distinct normal blocks with \(s\) singleton appearances and \(j\) double appearances has expectation
\[
O\big((a/m)^j\,a^{\lfloor s/2\rfloor}/m^s\big)
\quad(s+2j\le6). \tag{4}
\]
To see this, expand each singleton \(\eta_i=z_i+O(1/m)\) and each double \(\eta_i^2=c_i z_i+d_i\) with \(|c_i|=O(1)\), \(|d_i|=O(a/m)\), since a squared function on a two-valued variable is affine and \(d_i=\mathbb E\eta_i^2\). Apply (3) to the remaining distinct \(z_i\)'s. If \(s_0\) singleton constants and \(j_0\) double constants were used, the resulting power of \(a\) is \(j_0+\lfloor(s+j-s_0-j_0)/2\rfloor\le j+\lfloor s/2\rfloor\).

The usual bounded-differences inequality for sampling a uniform \(t\)-subset gives subgaussian tails with scale \(O(\sqrt a)\) for any statistic that changes by \(O(1)\) upon one selected/unselected swap. This follows by revealing a uniform ordered \(t\)-sample, coupling the future selections under two choices of the next item by their transposition, and applying Azuma to the \(t\) bounded increments. For fixed \(g\ne0\), \(mL(g)\) has this property (each block contributes at most two terms of modulus 1) and has mean \(O(1)\), as the normal per-character mean is \(O(1/m)\) and there is at most one exceptional term. Integrating the tail implies \(\mathbb E|mL(g)|^4\ll a^2\). Taking the average over \(g\) and then Markov gives the asserted fourth-moment bound with probability, say, \(\ge9/10\). A union bound gives the sup bound with probability \(1-o(1)\).

In additive notation for characters put \(\eta_0=0\). For \(h\ne0\),
\[
m^2\widehat{L^2}(h)=\sum_k\eta_k\eta_{h-k}.
\]
It has swap difference \(O(1)\), since any altered character appears in at most two terms. Its mean is \(O(1)\): except for \(O(1)\) terms involving the exceptional character or a same-block pair, use (4) with \(s=2\). Same-block means \(h-k=\pm k\); the minus sign is impossible and \(2k=h\) has at most two roots in the cyclic group. The same sampling concentration and a union bound prove the stated maximum bound with probability \(1-o(1)\).

Finally let \(S=\sum_{k+\ell+r'=0}\eta_k\eta_\ell\eta_{r'}=m^3\mathbb E_g L(g)^3\). Call a nonzero triple clean if its characters are from three distinct normal pair blocks. For the second moment of the clean sum, a pair of triples sharing \(i=0,1,2,3\) blocks has at most respectively \(O(m^4),O(m^3),O(m^2),O(m^2)\) possibilities. In fact the first triple requires only two characters, and in the second triple knowing one block leaves only one coordinate free, while knowing at least two blocks leaves no coordinate free, apart from bounded permutations/signs. Apply (4) with \(s=6-2i,j=i\): the resulting contributions are \(O(a^3/m^2)\) for \(i=0,1,2\), and \(O(a^3/m)\) for \(i=3\). Thus the clean sum is \(O(a^{3/2}m^{-1/4})\) with probability \(1-o(1)\).

There are \(O(m)\) nonzero exceptional triples, as fixing a self-conjugate character, or stipulating that two characters are equal up to sign, leaves at most one free coordinate. All but \(O(1)\) such triples contain at least two distinct normal blocks: if two normal characters repeat up to sign, then a nonzero third is forced, and it can be in that same block or the exceptional block only if a fixed linear equation with coefficient 2 or 3 holds in the cyclic group. If an exceptional character occurs twice the third is zero. For distinct normal blocks \(\mathbb E|\eta_i|^p|\eta_j|^q=O(u^2)\) for \(p,q\ge1\) of bounded degree, by \(|\eta_i|^p\le \mathbf1_{\{i\ {\rm selected}\}}+u\) and sampling without replacement. The remaining \(O(1)\) exceptional triples cost \(O(u)\) each. The total expected absolute exceptional sum is \(O(mu^2+u)=O(a^2/m+a/m)\), so Markov bounds it by \(O(a^{3/2}m^{-1/4})\) with probability \(1-o(1)\). The four events above have a nonempty intersection. This establishes (2).

## 2. Solving all distances at once

Fix a coloring satisfying (1)–(2). Work in the real vector space of real even functions \(T\) on \(G\) with \(T(0)=0\). Every such \(T\) has the unique expansion
\[
T(g)=\sum_{\chi\ne1}[-\widehat T(\chi)] (1-\chi(g)).
\]
Write \(T_A,T_B\) for the restricted sums over the two color classes, so \(T_A+T_B=T\). Let \(F_A,F_B\) be the ordinary Fourier projections onto those classes (zero constant coefficient), and write \(\bar T=\mathbb E_gT(g)\), \(c(T)=m\mathbb E_g[L(g)T(g)]\). Then
\[
 T_A=F_A+u\bar T+c(T),\qquad T_B=F_B+v\bar T-c(T). \tag{5}
\]
Indeed \(-\sum_{\chi\in\mathcal A}\widehat T(\chi)=-\langle S_A,T\rangle\), where \(S_A(g)=\sum_{\chi\in\mathcal A}\chi(g)\), and \(S_A(g)=-mL(g)-u\) for \(g\ne0\); the value at zero is irrelevant because \(T(0)=0\). Similarly for \(\mathcal B\), or use \(T_A+T_B=T\).

Start with weight \(u/m\) on each \(\mathcal A\)-character and \(v/m\) on each \(\mathcal B\)-character. The corresponding squared distance functions at \(g\ne0\), using basis \(1-\chi(g)\), are \(u^2+uL(g)\) and \(v^2-vL(g)\). Introduce the corrections
\[
X(g)=u^2+2u(L(g)/2+T_A(g)),\qquad
Y(g)=v^2+2v(-L(g)/2+T_B(g)), \quad g\ne0,
\]
and put \(X(0)=Y(0)=0\). For \(|z|\le w/4\) put \(e_w(z)=w+z-\sqrt{w^2+2wz}\). The elementary Taylor bound
\[
e_w(z)=z^2/(2w)+O(|z|^3/w^2)
\tag{6}
\]
has an absolute constant in that range. Set
\[
E(T)(g)=e_u(L(g)/2+T_A(g))+e_v(-L(g)/2+T_B(g)) \quad(g\ne0),
\qquad E(T)(0)=0.
\]
Then \(T=E(T)\) implies \(\sqrt{X(g)}+\sqrt{Y(g)}=1\) for all \(g\ne0\).

We verify a compact convex invariant region for Brouwer. Choose \(K_0>0\) large and fixed, and \(\epsilon_m=a^{-1/4}+m^{-1/8}\), and assume
\[
\|T\|_2\le K_0/m,\qquad |c(T)|\le \epsilon_m\sqrt a/m. \tag{7}
\]
Constants below can depend on \(K_0\). Abbreviate \(q_m=\sqrt{\log m/a}\to0\). In (5) the constants \(\alpha_A=u\bar T+c(T)\), \(\alpha_B=v\bar T-c(T)\) are bounded by \(O(1/m)+\epsilon_m\sqrt a/m\). The projections have \(\|F_A\|_2,\|F_B\|_2\le K_0/m\) and sup norms at most \(K_0\sqrt a/m,K_0\sqrt b/m\), by Parseval and Cauchy–Schwarz. Therefore \(\|L/2+T_A\|_\infty/u=O(q_m+a^{-1/2})=o(1)\), and \(\|-L/2+T_B\|_\infty/v=o(1)\); the square roots and (6) are valid for large \(m\).

Uniformly in (7), expansion (6) gives
\[
E(T)=\frac{L^2}{8uv}
  +L\!\left(\frac{F_A}{2u}-\frac{F_B}{2v}\right)
  +\frac{Lc(T)}{2uv}
  +\frac{T_A^2}{2u}+\frac{T_B^2}{2v}
  +\mathcal R,\tag{8}
\]
where \(|\mathcal R|\ll |L/2+T_A|^3/u^2+|-L/2+T_B|^3/v^2\). The formula also holds at zero. In (8) the first term has \(\ell^2\) norm \(O(1/m)\) with an absolute constant; every remaining term is \(o(1/m)\) in \(\ell^2\). For the nonconstant linear terms use \(\|L\|_\infty/u=O(q_m)\) and \(\|F_A\|_2,\|F_B\|_2=O(1/m)\); for the linear scalar term use \(\|L\|_2=O(\sqrt a/m)\). For the quadratic in \(T_A\), the \(\ell^2\) bound before dividing by \(u\) is \(\alpha_A^2+2|\alpha_A|\|F_A\|_2+\|F_A\|_\infty\|F_A\|_2\), all yielding \(o(1/m)\) after division. The \(T_B\) bound is the same using \(v\ge1/2\) and its indicated sup norm. Finally each cube is controlled by its small relative sup norm times the \(\ell^2\) bound for its square divided by \(u\) or \(v\). Take \(K_0\) strictly greater than the absolute constant for the first term, so \(\|E(T)\|_2\le K_0/m\).

It is essential to control the scalar mode separately. By (1) the \(Lc(T)/(2uv)\) term gives exactly \((m-1)c(T)/(2m)\) to \(c(E(T))\). The first term contributes \(O(\sqrt a/m^{5/4})\) by the cubic estimate in (2). The other linear terms contribute \(O_{K_0}(1/m)\), by \(m\|L^2\|_2\|F_A\|_2/u=O_{K_0}(1/m)\) and its counterpart. In the quadratics the pure \(\alpha_A^2,\alpha_B^2\) terms vanish against \(L\); the mixed term, e.g. \(m|\alpha_A|\|L\|_2\|F_A\|_2/u\), is \(O_{K_0}(1/m)\), as is \(m\|L\|_\infty\|F_A\|_2^2/u=O_{K_0}(q_m/m)\). For the cubic remainder, \(\|L\|_4=O(\sqrt a/m)\), \(\|T_A\|_4=O_{K_0}(\sqrt a/m)\) by the projection \(\ell^2\) and sup bounds, and \(\|T_B\|_4=O_{K_0}(m^{-1/2})\). Hölder therefore gives \(m\langle|L|,|\mathcal R|\rangle=O_{K_0}(1/m)\), using \(u\asymp a/m\) and \(v\ge1/2\). Altogether
\[
\left|c(E(T))-\frac{m-1}{2m}c(T)\right|
 \ll_{K_0}m^{-1}+\sqrt a\,m^{-5/4}
 =o(\epsilon_m\sqrt a/m).
\]
Hence \(|c(E(T))|\le\epsilon_m\sqrt a/m\). Brouwer on the nonempty compact convex set (7) gives a fixed point.

At this fixed point every nonconstant Fourier coefficient of \(T\) is \(o(1/m)\), uniformly: the leading term \(L^2/(8uv)\) has such coefficients by (2), and the remaining \(\ell^2\) norm was \(o(1/m)\). Thus the final squared-distance weights are \(u/m-2u\widehat T(\chi)>0\) for \(\chi\in\mathcal A\), and \(v/m-2v\widehat T(\chi)>0\) for \(\chi\in\mathcal B\), all \(1+o(1)\) times their initial values. A pair \(\chi,\bar\chi\) with common weight \(w>0\) gives two real coordinates \(\sqrt w(\Re\chi(g),\Im\chi(g))\), whose squared distance between indices \(g,g'\) is \(2w(1-\Re\chi(g-g'))\). A self-conjugate character gives the single coordinate \(\sqrt{w/2}\chi(g)\). Hence the two Euclidean factors have exactly the desired available dimensions, and squared distances \(X\) and \(Y\) on differences. All \(m\) indices are equidistant and distinct.

## 3. Parity and all large dimensions

The two Euclidean projections just constructed have constant radii \(R_x,R_y\), with each squared radius half the summed weight of its block. Because the weights are uniformly \(1+o(1)\) times the initial ones,
\[
R_x^2=(1+o(1))u^2(m-1)/(2m),\quad
R_y^2=(1+o(1))v^2(m-1)/(2m),\quad
R_x+R_y\longrightarrow 1/\sqrt2.
\]
If \(a,b\) are both odd, apply §§1–2 in dimensions \(a-1,b\); they satisfy the same growth condition, and the number of cyclic indices is now even. Put the resulting \(a+b\) points in the hyperplane with last \(x\)-coordinate zero. Add the point with \(y=0\) and \(x=t e_a\), where \(t=\sqrt{(1-R_y)^2-R_x^2}>0\) for large dimensions. Its distance from every prior point is \(\sqrt{R_x^2+t^2}+R_y=1\). This proves the theorem also in the parity case.

For the corollary, suppose there were a sequence of counterexamples with unbounded \(a+b\), and exchange the factors so that \(a\le b\). Lin's Lemma 5 and Theorem 4 exclude \(b\ge a^2+a\) (his Proposition 2 also handles \(a=1\)). It would follow that \(a\to\infty\) along a subsequence and \(\log(a+b)=O(\log a)\) there, contradicting the theorem.

## Prior and scope

The main new mechanism uses a Fourier partition of the regular-simplex distance kernel and solves all unit-distance equations by correction. The quadratic error's only potentially large mode is the scalar in (5), with asymptotic multiplier \(1/2\); without treating it separately, the Fourier projection from a distance function to its two color subsums has an apparent norm loss of order \(\sqrt m\). This is not an improvement to Lin's centered orthogonal simplex-cell estimates. Searches of the Petty and equilateral product-space literature, including [Chen–Gui–Tang–Xiong, *Few Distance Sets in \(\ell_p\) Spaces and \(\ell_p\) Product Spaces*](https://math.mit.edu/research/highschool/primes/materials/2020/Chen-Gui-Tang-Xiong.pdf) (upper-bound results), and searches against the 2026 Petty/Kusner literature found no comparable lower bound for all sufficiently large two-Euclidean \(\ell_1\) sums. This priority check is provisional.
