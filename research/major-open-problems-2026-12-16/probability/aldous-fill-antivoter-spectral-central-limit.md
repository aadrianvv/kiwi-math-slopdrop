# An antivoter central limit criterion from the bottom adjacency eigenvalue

Research draft, 18 December 2026. This is a spectral sufficient condition for Aldous–Fill Open Problem 14.25, not the first sufficient condition for that problem.

**Theorem.** Let \(G\) be a connected simple \(r\)-regular graph on \(n\ge3\) vertices, let \(P\) be its random-walk matrix, and suppose \(\epsilon=1+\lambda_{\min}(P)>0\). In the stationary antivoter model, put \(S=\sum_v\eta_v\), with spins \(\eta_v\in\{-1,1\}\), and \(\sigma^2=\operatorname{Var}S\). For a universal constant \(C\),
\[
 \sigma^2\ge \epsilon n/2,\qquad
 d_W\!\left(\frac{S}{\sigma},\,\mathcal N(0,1)\right)
 \le C\sqrt{\frac{\log(n/\epsilon)}{n\epsilon^3}}.                 \tag{1}
\]
In particular \(n\epsilon^3/\log(n/\epsilon)\to\infty\) suffices for the stationary CLT. The degree can stay bounded, and no lower bound on \(1-\lambda_2(P)\) is required. The statements hold for every stationary spin law.

## 1. The quadratic noise quantity

One spin transition chooses a uniform oriented edge \((I,J)\) and sets \(\eta_I\leftarrow-\eta_J\). This is the discrete version of the usual continuous model with a constant total update rate. For
\[
 Q=\sum_i\sum_{j\sim i}\eta_i\eta_j
\]
the increment \(D=S'-S=-\eta_I-\eta_J\) satisfies
\[
 \mathbb E(D\mid\eta)=-2S/n,\qquad
 \mathbb E(D^2\mid\eta)=2+2Q/(nr).
\]
Hence \(\mathbb E S=0\). Expanding \((S+D)^2\) and using stationarity gives \(4\sigma^2/n=2+2\mathbb E Q/(nr)\). Pointwise \(Q/r=\eta^{\mathsf T}P\eta\ge(-1+\epsilon)n\), proving the first part of (1). The crucial estimate, uniform in the degree, is
\[
 \frac{\operatorname{Var}Q}{n^2 r^2}
 \le C\frac{\log(n/\epsilon)}{n\epsilon}.                         \tag{2}
\]

## 2. A signed killed-walk estimate for the connected fourth moment

Let
\[
 C_{ab}=\mathbb E(\eta_a\eta_b),\qquad
 H(a,b,c,d)=\mathbb E(\eta_a\eta_b\eta_c\eta_d)-C_{ab}C_{cd}.
\]
Let \(K_j=\frac1j\sum_{i=1}^jP_i\) on \(V(G)^j\): in one step choose a coordinate uniformly and take a random walk step in that coordinate, the other coordinates fixed. If the \(j\) coordinates are distinct, stationarity of their spin product \(F_j(x_1,\ldots,x_j)=\mathbb E\prod_i\eta_{x_i}\) gives \(F_j=-K_jF_j\) there: with probability \(1-j/n\) the update changes no selected site; each one of the \(j\) updates otherwise replaces one factor by the negative of a neighbor factor. This identity uses the product also at repeated coordinates. For \(C_{ab}C_{cd}\), when \((a,b,c,d)\) are distinct, the two pair recurrences separately give \(K_4(C_{ab}C_{cd})=-C_{ab}C_{cd}\). Therefore \(H=-K_4H\) on the set \(U\) of tuples of four distinct vertices.

Everywhere \(|H|\le2\), and \(H=0\) when \(a=b\) or \(c=d\), since spin squares equal one. Thus nonzero boundary values on \(U^c\) require a collision between a member of \((a,b)\) and a member of \((c,d)\). Put \(R=K_4|_{U\times U}\), the walk killed at exit from \(U\), and \(g=(K_4(\mathbf 1_{U^c}H))|_U\). Then
\[
 (I+R)H|_U=-g,\qquad
 H|_U=-\tfrac12\sum_{k\ge0}B^k g,\qquad B=(I-R)/2.              \tag{3}
\]
Indeed, in the \(\ell^2\) space of the restriction of uniform probability on \(V^4\) to \(U\), \(R\) is self-adjoint, \(R\le I\), and \(R\ge(-1+\epsilon)I\): these follow by compression of the same inequalities for \(K_4\), whose factors \(P_i\) are symmetric. Hence \(0\le B\le(1-\epsilon/2)I\); the series converges. If \(U\) is empty the interior contribution below is just zero.

Let \(\mu\) be the law of two independently sampled uniform oriented edges \((a,b),(c,d)\), with restriction \(\mu_U\) not renormalized. Expanding \(Q^2\) gives \(\mu H=\operatorname{Var}(Q)/(nr)^2\). The four cross equalities of either first-pair coordinate with either second-pair coordinate each have probability \(1/n\) under \(\mu\), so \(|\mu(\mathbf1_{U^c}H)|\le8/n\).

For every \(j\ge0\),
\[
 |\mu_U R^j g|\le\mu_U R^j|g|\le 8/n.                          \tag{4}
\]
To see this, realize \(R^j|g|\) by the full \(K_4\) walk with initial state in \(U\) and all times up to \(j\) in \(U\), followed by one step to the boundary with the boundary payoff bounded by twice the cross-collision indicator. Dropping all intervening constraints only increases the bound. Conditional on the entire coordinate schedule through \(j+1\), the two edge groups are independent, since the choices of their initial edges and of the separate transitions are independent. Each coordinate is still uniform because its number of steps is prescribed and \(P\) preserves the uniform law. Thus each cross equality at time \(j+1\) has probability \(1/n\), proving (4). The no-exit constraints were dropped before conditioning; they need not preserve independence.

The coefficients of the polynomial \(B^k=2^{-k}\sum_{j=0}^k\binom kj(-1)^jR^j\) have absolute sum 1. Therefore \(|\mu_U B^k g|\le8/n\) for every \(k\). For the large-\(k\) tail we use the spectral norm instead. The density of \(\mu_U\) against the restricted uniform product measure has \(\ell^2\)-norm at most \(n/r\), since on all \(V^4\) there are exactly \((nr)^2\) equal-weight allowed edge tuples. Also \(\|g\|_2\le2\). Truncate (3) at \(L=\lceil 8\epsilon^{-1}\log(n/\epsilon)\rceil\), using \(\epsilon\le1\) (the graph is loopless, so \(P\) has trace zero). The first \(L\) terms cost at most \(4L/n\); the remaining series in the pairing is bounded by
\[
 \frac{2n}{r\epsilon}(1-\epsilon/2)^L
 \le \frac{2n}{r\epsilon}(\epsilon/n)^4=O(1/n).
\]
Adding the boundary contribution establishes (2). The use of the signless resolvent in (3) is what gives a short effective time without requiring that the ordinary random walk mix quickly.

## 3. Normal comparison

Here is the short stationarity version of the standard Stein argument. Let \(W=S/\sigma\), \(\Delta=D/\sigma\), and \(\lambda=2/n\). Then \(\mathbb E(\Delta\mid\eta)=-\lambda W\) and \(\mathbb E\Delta^2=2\lambda\). For a 1-Lipschitz test \(h\) choose the normal Stein solution \(f\), satisfying \(f'(w)-wf(w)=h(w)-\mathbb Eh(Z)\) for \(Z\) standard normal. Its first derivative is bounded and Lipschitz with universal constants (e.g. Ross, Lemma 2.2); one can first take smooth \(h\). With \(F'=f\), stationarity gives \(\mathbb E[F(W+\Delta)-F(W)]=0\). Taylor expansion with remainder at most \(C|\Delta|^3\) therefore gives
\[
 |\mathbb Eh(W)-\mathbb Eh(Z)|
 \le C\lambda^{-1}\left[
       \sqrt{\operatorname{Var}(\mathbb E(\Delta^2\mid\eta))}
       +\mathbb E|\Delta|^3\right].
\]
This uses only equality of the two laws, not reversibility of the spin chain. Since
\[
 \operatorname{Var}(\mathbb E(\Delta^2\mid\eta))
   =4\operatorname{Var}(Q)/(nr\sigma^2)^2
 \quad\hbox{and}\quad
 \mathbb E|\Delta|^3\le(2/\sigma)\mathbb E\Delta^2=4\lambda/\sigma,
\]
the bound is \(C[\sqrt{\operatorname{Var}(Q)}/(r\sigma^2)+\sigma^{-1}]\). Now (2) and the variance lower bound give (1).

## 4. Scope, example, and exact comparison

A concrete bounded-degree family need not expand in the ordinary sense: take an even number \(m\) of disjoint triangles \(\{a_j,b_j,c_j\}\), add \(a_jb_{j+1}\) with subscripts cyclic, and match \(c_{2j}\) to \(c_{2j+1}\). This is connected and cubic. Its adjacency is the sum of disjoint triangle and perfect matching adjacencies, each bounded below by \(-I\), so \(\epsilon\ge1/3\). The cut consisting of a consecutive half of the triangles has only \(O(1)\) crossing edges, so the centered indicator test gives \(1-\lambda_2(P)=O(1/m)\). No growth of degree or bounded diameter is used. More generally the theorem stands on the spectral condition itself and does not assert that condition is necessary.

- [Aldous–Fill, Chapter 14 §14.4.2, Open Problem 14.25, dated 1994](https://www.stat.berkeley.edu/~aldous/RWG/Book_Ralph/Ch14.S4.html) asks for sufficient conditions for asymptotic normality of the stationary sum. Its preceding unnumbered variance-extremum question is separate.
- [Rinott–Rotar (1997), Theorem 1.3, Proposition 1.1, and §2](https://dornsife.usc.edu/larry-goldstein/wp-content/uploads/sites/221/2023/06/antivoter.pdf) already reduce normal approximation to \(\operatorname{Var}Q\); they prove CLTs for specific graph families, including under growing-degree distance-regular or near-clique conditions. Their Lemma 2.2 credits the signed-particle moment representation to Donnelly–Welsh (1984), and their equations (2.11)–(2.12) are the pair and fourth-moment update equations. The new part here is the connected-covariance resolvent estimate (2) using only the bottom spectral gap. The \(\sigma^2\) lower bound in §1 is also an immediate spectral version of the usual max-cut lower bound.
- [Ross (2011), Lemma 2.2 and Theorem 3.8](https://arxiv.org/abs/1109.1880) gives the standard Stein derivatives and analogous Wasserstein comparison in terms of \(\operatorname{Var}Q\); he also explains why the scalar sum pair happens to be exchangeable even though the full spin pair need not be. [Röllin (2007), Theorem 4.5](https://doi.org/10.1214/105051607000000258) supplies discrete translated-Poisson and local estimates in terms of the same \(\operatorname{Var}Q\), and these can use (2); the present proof does not introduce a new Stein or Poisson comparison method. [Huber–Reinert (2004)](https://doi.org/10.1214/lnms/1196283801) is another approximation reference cited there; the full chapter was not independently recovered in the priority scan.
- Targeted primary and exact-title searches, plus direct code searches of both comparison repositories, did not locate this bottom-eigenvalue criterion or estimate (2). This is a priority screen, not an exhaustive claim that nobody has derived it.
