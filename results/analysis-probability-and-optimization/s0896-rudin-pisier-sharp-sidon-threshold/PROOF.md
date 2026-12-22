# Arbitrarily slow super-Gaussian moment growth for a non-Sidon integer set

[Kaczmarz's Scottish Book Problem 130, printed pp. 222–223](https://amarketplaceofideas.com/wp-content/uploads/2024/06/the-scottish-cafe-book-mathematics-with-selected-problems-from-the-new-scottish-book-2ed.pdf#page=235) asks whether a uniformly bounded orthogonal system with finite \(\Lambda(p)\) constants for every finite \(p\) must be Sidon. The bare answer is already negative by [Rudin, *Trigonometric Series with Gaps* (1960), §4.11](https://iumj.org/article/1263/), as credited in the [second-edition commentary, printed p. 223](https://amarketplaceofideas.com/wp-content/uploads/2024/06/the-scottish-cafe-book-mathematics-with-selected-problems-from-the-new-scottish-book-2ed.pdf#page=236). For characters, the stronger bound \(\Lambda(p)=O(\sqrt p)\) does imply Sidonicity, by [Pisier's theorem](https://gradmath.org/wp-content/uploads/2020/10/Pisier-gjm-2016.pdf). The assertion below quantifies the sharpness of that implication: no common, however slowly divergent, enlargement of \(\sqrt p\) suffices even for positive integer characters. The classical negative answer and the threshold theorem themselves are not claimed as new.

**Theorem.** For every nondecreasing \(h:[2,\infty)\to[1,\infty)\) with \(h(p)\to\infty\), there exists a non-Sidon set \(E\subset\mathbb N\) for which
\[
  \left\|\sum_{\nu\in E} a_\nu e^{i\nu t}\right\|_{L^p(\mathbb T)}
       \le C\sqrt p\,h(p)\left(\sum_{\nu\in E}|a_\nu|^2\right)^{1/2},
       \qquad 2\le p<\infty,                                         \tag{1}
\]
for every finitely supported complex coefficient sequence. The circle has normalized Haar measure and \(C\) is absolute. Here non-Sidon means that the ratio of the supremum norm to the coefficient \(\ell^1\)-norm can be arbitrarily small. The proof uses high-girth bipartite graph blocks whose late-block moments have exactly the independent-character law at each fixed even order.

## 1. The graph blocks and their integer frequencies

Choose \(D_j=j+2\) and increasing integers \(g_j\) such that \(h(g_j/2)\ge\sqrt{D_j}\). For every \(j\) use a finite simple bipartite graph \(G_j\) with \(2N_j\) vertices, girth greater than \(g_j\), an edge partition into \(D_j\) matchings, and \(m_j\ge D_jN_j/2\) edges. Here is a direct existence argument. Use the union of \(D_j\) independent uniform perfect matchings between two \(N_j\)-sets, keeping parallel copies and their colors temporarily. For each fixed length \(2s\le g_j\), the expected number of cycles is bounded in \(N_j\). Indeed, there are at most \(N_j^{2s}\) choices of ordered vertices and \(D_j^{2s}\) assignments of colors. Within each color \(b\) distinct specified disjoint pairs occur with probability \(1/(N_j)_b\); conflicting assignments have probability zero. The same count for \(s=1\), requiring two different colors, counts parallel pairs. A realization therefore has only \(O_{D_j,g_j}(1)\) short cycles including parallel pairs. Delete one edge for each such cycle of the original multigraph. This creates no cycles and loses at most that many edges. Take \(N_j\) sufficiently large; the old matching colors still give the partition.

Order all graph vertices consecutively by block and assign positive integer weights \(n_v\), taking
\[
       n_v>(4+g_j)\Bigl(1+\sum_{w<v}n_w\Bigr)
       \quad\text{for a vertex in block }j.
\]
Let \(E\) consist of all \(n_u+n_v\) over graph edges \(uv\). These frequencies are distinct: a nonzero signed relation between two such sums would have largest vertex weight with coefficient in \(\{1,-1\}\), larger than the other weights combined. This same observation shows that a union of one matching from each of any collection of blocks gives a dissociated set of frequencies, in the sense that no nonzero signed relation with distinct edges and coefficients in \(\{-1,0,1\}\) can vanish. Indeed the union is a matching in the disjoint graph union, so all induced vertex coefficients are only \(0,1,-1\).

## 2. Moment bound: early and late blocks

We use the elementary sub-Gaussian estimate for a dissociated set \(F\) of positive frequencies:
\[
      \left\|\sum_{\nu\in F}a_\nu e^{i\nu t}\right\|_{L^q}
      \le C_0\sqrt q\,\|a\|_2,\qquad q\ge2.                             \tag{2}
\]
For completeness apply exponential moments to the real part. At parameter \(\lambda\), the terms with \(|\lambda a_\nu|>1/2\) contribute at most \(2\lambda^2\sum |a_\nu|^2\) to the exponent pointwise; for the others use \(e^y\le(1+y)e^{y^2}\) for \(|y|\le1/2\). The average of the resulting product of \(1+\lambda\operatorname{Re}(a_\nu e^{i\nu t})\) is exactly one, by dissociation. This gives a Gaussian exponential bound for the real part, and the same for the imaginary part, proving (2) by tail integration.

Fix real \(p\ge2\) and even \(q=2\lceil p/2\rceil\le2p\). Call a block early if \(g_j\le q\). All early blocks together partition into at most \(D=\max_{g_j\le q}D_j\) dissociated sets by using the same matching colors in every block. If there are early blocks, \(\sqrt D\le h(p)\) because \(g_j/2\le p\); if not, their contribution is zero. Apply (2), then Cauchy–Schwarz across colors. The early part has \(L^q\)-norm at most \(C_0\sqrt{qD}\) times its coefficient \(\ell^2\)-norm.

For the late part, consider *any* relation \(\sum_e b_e(n_{u(e)}+n_{v(e)})=0\) involving only late edges, with integer coefficients and \(\sum_e|b_e|\le q\). Every induced vertex coefficient has magnitude at most \(q\). If at least one is nonzero, its largest vertex weight dominates the total contribution of the preceding vertices because that vertex belongs to a late block, so \(g_j>q\). Thus every vertex coefficient vanishes, simultaneously in every block. But the nonzero edge support uses at most \(q\) edges and is a forest by the girth condition. At a leaf the induced vertex coefficient is that nonzero edge coefficient, contradiction. Therefore all \(b_e\) vanish.

In \(q\)-th moments the latter absence of relations says that exactly the same multinomial terms survive as for independent uniform unit complex numbers \(Z_e\). If \(q=2r\), the surviving sum is
\[
 \mathbb E\left|\sum_e a_eZ_e\right|^{2r}
 =\sum_{\sum_e s_e=r}\left(\frac{r!}{\prod_e s_e!}\right)^2
                  \prod_e |a_e|^{2s_e}
 \le r!\left(\sum_e |a_e|^2\right)^r .
\]
This gives a bound \(\sqrt r\) times the late coefficient \(\ell^2\)-norm. The triangle inequality between early and late parts and \(\|F\|_p\le\|F\|_q\) prove (1), with an absolute constant.

## 3. No Sidon bound

In a single block with \(v=2N_j\) vertices and \(m=m_j\) edges, choose independent random coefficients \(\epsilon_e=\pm1\). For any fixed choice of vertex signs, \(\sum_{uv}\epsilon_{uv}s_us_v\) is a sum of \(m\) independent signs. A union bound over the \(2^v\) choices gives a deterministic choice of coefficients for which
\[
 \max_{s\in\{\pm1\}^v}\left|\sum_{uv}\epsilon_{uv}s_us_v\right|
       \le 3\sqrt{vm}.
\]
The graph is bipartite. For real coordinates in \([-1,1]\) on each side, the bilinear form has absolute value at most this maximum, by maximizing a linear function separately in every coordinate. For complex phases on the two sides, expand into their real and imaginary parts; their modulus is bounded by four times that maximum. In particular we may take the complex coordinate at vertex \(v\) to be \(e^{in_v t}\); hence the supremum norm of the block's integer-frequency polynomial is at most \(12\sqrt{vm}\). Its coefficient \(\ell^1\)-norm is \(m\); the ratio is \(O(D_j^{-1/2})\to0\). This finishes the proof.