# Central sections of sublinear codimension and dual affine quermassintegrals

Research draft. Proposed proof, pending independent review. This companion uses the codimension-one theorem in [the main draft](PROOF.md) only for the dual affine quermassintegral result. The section stability theorem is independent of it.

## Statements

For an origin-symmetric convex body \(K\subset\mathbb R^n\), let
\[
 L_K=|K|^{-1/n}(\det{\rm Cov}(K))^{1/(2n)}
\]
where covariance is for uniform probability. For a section, use its own dimension and intrinsic Euclidean volume. Isotropic position means \({\rm Cov}(K)=I_n\). All Grassmann measures here are invariant probabilities.

**Theorem A (uniform section stability).** For \(j=o(n)\), uniformly over all such \(K\) and all linear subspaces \(H\) of codimension \(j\),
\[
                   L_{K\cap H}/L_K\longrightarrow1.
 \tag{1}
\]
Moreover, if \(K\) is put in isotropic position and \(\lambda_1,\ldots,\lambda_{n-j}\) are the covariance eigenvalues of \(K\cap H\) in \(H\), then
\[
             \frac1{n-j}\sum_{i=1}^{n-j}|\log\lambda_i|\longrightarrow0.
 \tag{2}
\]
This concerns all central sections, not only a randomly chosen subspace. It does not control the extreme eigenvalues individually.

**Theorem B.** Uniformly for volume-one origin-symmetric convex \(K\) and \(1\le k=o(n)\),
\[
 \boxed{\quad
 L_K\left(\int_{G(n,k)} |K\cap E^\perp|_{n-k}^{\,n}\,dE\right)^{1/(kn)}
      \longrightarrow\frac1{\sqrt{2\pi}} .\quad}
 \tag{3}
\]
Equivalently one can replace the section in (3) by
\(|K\cap E^\perp|_{n-k}/|K|^{(n-k)/n}\) and remove the volume restriction. Compare the constant-factor estimates for normalized dual affine quermassintegrals in [Dafnis–Paouris, *Estimates for the affine and dual affine quermassintegrals of convex bodies*, Theorem 1.3 and §3](https://doi.org/10.1215/ijm/1399395821). The conclusion concerns the indicated root, not asymptotic equivalence of the integrals, and makes no assertion at proportional codimension.

## 1. Inputs

For any even log-concave random vector in \(\mathbb R^r\) with nonsingular covariance \(C\) and density \(p\) taken continuous on the interior of its support, we use
\[
            c^r\le p(0)\sqrt{\det C}\le C_0^r
 \tag{4}
\]
with universal constants, from [Klartag–Lehec, (5)–(6)](https://arxiv.org/pdf/2412.15044#page=3). Also, for every fixed \(b<1\), \(b>0\), if the covariance is the identity,
\[
               \mathbb P\{|X|\le b\sqrt r\}\le e^{-c(b)r}
 \tag{5}
\]
with \(c(b)>0\), by [Brazitikos–Milman, *Thin-Shell implies small-ball deviation via Gaussian tilts*, Theorem 1.1](https://arxiv.org/pdf/2608.20816v1#page=3). Only the even case is needed. The strength of (5) is exponential decay in \(r\) at **every** fixed relative deficit. All the distributions to which these facts are applied are linear images of uniform probabilities on symmetric convex bodies, with log-concavity by Prékopa's theorem.

For a symmetric convex body \(B\) in dimension \(d\), let \(p_{B,F}\) denote the density of the orthogonal projection of its uniform probability to a subspace \(F\). By disintegration and continuity of interior fiber volumes,
\[
            p_{B,F}(0)=\frac{|B\cap F^\perp|}{|B|}.
 \tag{6}
\]
We use the identity also in dimension \(0\) with density and determinant 1.

## 2. Section stability

An invertible linear map preserves isotropic constants, including for the restricted isomorphisms of subspaces. Thus assume \(K\) isotropic. Write \(d=n-j,\ S=K\cap H,\ U=H^\perp\). Let \(Y,Z\) be uniform on \(K,S\), respectively. By (4) and (6),
\[
                       c^j\le |S|/|K|\le C_0^j .
 \tag{7}
\]
We may take \(j\ge1\). For a fixed \(0<\epsilon<1\) we first prove that each of the sets \(\{\lambda_i\le1-\epsilon\}\) and \(\{\lambda_i\ge1+\epsilon\}\) has cardinality \(o(n)\). Otherwise, along some sequence the corresponding eigenvectors span a space \(F\subset H\) of dimension \(r\ge\alpha n\), \(\alpha>0\). Write \(P_F\) for the orthogonal projection.

**Small eigenvalues.** Then \(\mathbb E|P_F Z|^2\le(1-\epsilon)r\). Choose \(\sqrt{1-\epsilon}<b_1<b_2<1\). By Markov,
\[
        A=S\cap\{|P_F x|\le b_1\sqrt r\},\qquad |A|\ge c_\epsilon |S|.
\]
Also \(B=K\cap\{|P_F x|\le2\sqrt r\}\) has volume at least \(3|K|/4\), so \(|P_U B|\ge(3/4) C_0^{-j}\) by (4) and the maximality of the marginal density at 0. Put \(\delta=j/n\). For large \(n\), \((1-\delta)A+\delta B\) lies in \(K\cap\{|P_F x|\le b_2\sqrt r\}\). Each fiber of the sum above a point of \(\delta P_U B\) contains a translate of \((1-\delta)A\). Thus
\[
 \mathbb P\{|P_F Y|\le b_2\sqrt r\}
 \ge (1-\delta)^d\delta^j |A|\,|P_U B|/|K|
 \ge \exp(-o(n)),
\]
since \(j\log(n/j)=o(n)\) and (7) holds. This contradicts (5) for \(P_F Y\).

**Large eigenvalues.** Choose \(1<b<\sqrt{1+\epsilon}\). Markov gives probability at least \(\eta=1-b^{-2}>0\) for \(|P_F Y|\le b\sqrt r\). As \(\mathbb E|P_UY|^2=j\), imposing also \(|P_UY|\le M\sqrt j\), with \(M\) chosen so \(M^{-2}\le\eta/2\), leaves probability at least \(\eta/2\). The \(j\)-volume of this latter projection ball is at most \(C_\epsilon^j\) by the ball-volume formula. Some \(t\in U\) therefore has
\[
 A=\{x\in H:x+t\in K,\ |P_Fx|\le b\sqrt r\},
 \qquad |A|_d\ge(\eta/2) C_\epsilon^{-j}|K|.
\]
Now \((A-A)/2\subset S\cap\{|P_F x|\le b\sqrt r\}\) by convexity and symmetry, and its volume in \(H\) is at least \(|A|_d\) by Brunn–Minkowski. Thus \(\mathbb P\{|P_F Z|\le b\sqrt r\}\ge\exp(-o(n))\) by (7). But the covariance \(C_F\) of \(P_F Z\) satisfies \(C_F\ge(1+\epsilon)I_F\), so on this event \(|C_F^{-1/2}P_F Z|\le b\sqrt{r/(1+\epsilon)}\), contradicting (5) for the whitened projection.

**Exceptional spectra.** Small multiplicity alone would not control a determinant. For any collection of \(r\) eigenvectors with span \(F\), (6) gives
\[
 p_{S,F}(0)=\frac{p_{K,U\oplus F}(0)}{p_{K,U}(0)} .
\]
Apply (4) to each of these three densities, using isotropy of \(K\) and the fact that the covariance of \(P_F Z\) has exactly the selected eigenvalues. We obtain
\[
       \left|\sum_{i\ {\rm selected}}\log\lambda_i\right|\le C(j+r).
 \tag{8}
\]
Apply (8) separately to the low and high sets just considered. On their complement \(|\log\lambda_i|\le-\log(1-\epsilon)\). First let \(n\to\infty\), then \(\epsilon\downarrow0\), proving (2). Finally \(\log |K|=O(n)\) by (4), and \(\log|S|=\log|K|+O(j)\) by (7). Substitution in the formula for \(L_S/L_K\) proves (1). The proof by arbitrary sequences gives uniformity.

## 3. Affine rule

For any symmetric convex \(B\) in dimension \(d\) set
\[
 Q_{d,t}(B)=\int_{G(d,t)}p_{B,E}(0)^d\,dE,\qquad Q_{d,0}=1 .
\]
For invertible \(T\),
\[
             Q_{d,t}(TB)=|\det T|^{-t}Q_{d,t}(B).
 \tag{9}
\]
Here are details to fix the exponent. For an orthonormal frame \(R\) with span \(E\), the projected density of \(TB\) at 0 is \(\det(R^tTT^t R)^{-1/2}p_{B,T^t E}(0)\), by the linear map from coordinates in \(T^t E\) to the \(R\)-coordinates. In the frame formula \(R^t,T^t\) denote transposes. If \(G\) is a \(d\)-by-\(t\) matrix of independent standard Gaussians, write \(G=R(G^tG)^{1/2}\); conditional on the Gram matrix, \(R\) is uniform by rotation invariance. In particular \(R\) and the Gram matrix are independent. For bounded \(F\), the expectation
\[
 \mathbb E\, F({\rm im}(T^tG))
               \exp\big(-(\|T^tG\|_{\rm HS}^2-\|G\|_{\rm HS}^2)/2\big)
\]
equals \(|\det T|^{-t}\int F(E)\,dE\) by change of variables. Conditional on \(R\), the exponential integrates to \(\det(R^tTT^t R)^{-d/2}\) by writing the Gram matrix as a sum of \(d\) independent Gaussian row outer products. This gives (9) with \(F(E)=p_{B,E}(0)^d\).

## 4. Flags and the growing power

Suppose \(B\) is isotropic of dimension \(d\); for a hyperplane \(H=u^\perp\) put \(S=B\cap H\), \(p_u=p_{B,\mathbb Ru}(0)\), \(C_H={\rm Cov}(S)\) on \(H\), and \(\widehat S=C_H^{-1/2}S\). By (4), \(c\le p_u\le C_0\). If \(F\subset H\) has dimension \(t-1\), then
\[
 p_{S,F}(0)=p_{B,\mathbb Ru\oplus F}(0)/p_u\le C_1^t
 \tag{10}
\]
for an absolute \(C_1\). Choose \(u\) uniformly, then \(F\) uniformly in \(H\); their combined span is Haar. Hence, with all \(d\)-dimensional powers retained until the first inequality,
\[
 \begin{split}
 Q_{d,t}(B)
   &= \int p_u^d\int_{G(H,t-1)}p_{S,F}(0)^d\,dF\,d\sigma(u)\\
   &\le C_1^t Q_{d,1}(B)\,
       \sup_{H} Q_{d-1,t-1}(S) \\
   &\le C_2^t Q_{d,1}(B)\,
       \sup_H \left[
          \left(\frac{L_B^d}{L_S^{d-1}}\right)^{t-1}
                        Q_{d-1,t-1}(\widehat S)\right].
 \end{split}
 \tag{11}
\]
The first inequality uses (10) for precisely the extra power above \(d-1\). The second uses (9) and
\[
       (\det C_H)^{1/2}=L_S^{d-1}|S|
                             =L_S^{d-1}p_u L_B^{-d}.
\]
Thus no isotropy of the sections prior to whitening is assumed.

Start with isotropic \(K\) in dimension \(n\) and iterate (11). Each successive isotropic body is a linear image of an actual central section of the initial \(K\), by pulling the next hyperplane back under the previous isomorphism. Write \(L_j\) for its isotropic constant after \(j\) steps, \(L_0=L_K\). Along every flag the product of factors involving \(L\) telescopes to
\[
       \prod_{j=0}^{k-2}
       \left(\frac{L_j^{n-j}}{L_{j+1}^{n-j-1}}\right)^{k-j-1}
       =L_0^{n(k-1)}\prod_{j=1}^{k-1} L_j^{-(n-j)}
       =\exp(o(nk)).
 \tag{12}
\]
Indeed (1) gives \(\sup_{j<k}|\log(L_j/L_0)|=o(1)\) over all flags and \(\log L_0=O(1)\) by (4), leaving also a term \(O(k^2)=o(nk)\). The product of \(C_2^t\) costs \(\exp(O(k^2))\) as well. By (1) of [the main draft](PROOF.md), uniformly for isotropic \(B\) in dimension \(d\),
\(Q_{d,1}(B)^{1/d}=(2\pi)^{-1/2}+o(1)\).
As \(\sum_{j=0}^{k-1}(n-j)=nk-O(k^2)\), (11)–(12) yield
\[
               Q_{n,k}(K)^{1/(nk)}\le (2\pi)^{-1/2}+o(1).
\]

For the reverse bound, spherical polar coordinates and rotation invariance give, with \(s_d=d\kappa_d\) and \(Y\) uniform on \(K\),
\[
  \int_{G(n,k)}p_{K,E}(0)\,dE
       =\frac{s_{n-k}}{s_n}\mathbb E |Y|^{-k}
       \ge\frac{s_{n-k}}{s_n}\,n^{-k/2}.
\]
The last step is Jensen using \(\mathbb E|Y|^2=n\). Taking the \(1/k\)-power and applying the power-mean inequality yields \(Q_{n,k}(K)^{1/(nk)}\ge(2\pi)^{-1/2}-o(1)\), since \(s_{a-1}/s_a\sim\sqrt{a/(2\pi)}\) uniformly for \(n-k<a\le n\). This proves the assertion in isotropic position. For volume-one \(K\), the normalizing map \(T={\rm Cov}(K)^{-1/2}\) has determinant \(L_K^{-n}\); (9) now gives (3).
