# Centrally symmetric failure of monotonicity of mean simplex volume

**Theorem.** For each integer \(d\ge4\), there are full-dimensional origin-symmetric, in fact unconditional, convex bodies \(K\subsetneq L\subset\mathbb R^d\) such that the expected volume of the simplex of \(d+1\) independent uniform points in \(K\) is strictly greater than the corresponding expectation for \(L\). The pair can be chosen arbitrarily close in the Hausdorff topology to the cube for \(d\ge5\), and to the cylinder \([-1,1]\times B_2^3\) for \(d=4\). Sections 1–3 prove the elementary \(d\ge6\) range and a cap-transfer lemma; the exact \(d=4,5\) comparators are in [the low-dimensional supplement](sylvester-symmetric-inclusion-45.md). Section 4 gives a fixed unconditional polytope pair implying exponential reversal factors in all large dimensions.

The unrestricted inclusion question was posed by Meckes; [Rademacher, Theorem 1 and Lemma 12](https://arxiv.org/abs/1008.3944) settled the negative answer in \(d\ge4\) using an asymmetric half-ball construction, and [Reichenwallner–Reitzner](https://arxiv.org/abs/1601.07295) extend the negative answer to \(d=3\). The point of this note is that symmetry (even unconditionality) does not restore monotonicity. The absolute-volume first moment is at issue, not just its covariance-determinant second moment. There is no claim here that Meckes explicitly singled out the symmetric restriction, nor that the symmetric first-moment behavior in dimension 3 is settled. A targeted search has not located this symmetric counterexample in prior work.

Write \(F(K)=d!\mathbb E\operatorname{vol}_d\operatorname{conv}(X_0,\ldots,X_d)\) and \(G_K(a)=\mathbb E|\det(X_1-a,\ldots,X_d-a)|\), using independent uniform samples from \(K\).

## 1. A universal symmetric anchoring lower bound

Let \(\mu\) be any origin-symmetric probability with enough integrability for the displayed determinants. For independent \(X_0,\ldots,X_d\sim\mu\) let \(a_j=(-1)^j\det(X_0,\ldots,\widehat X_j,\ldots,X_d)\). For independent Rademacher signs \(\varepsilon_0,\ldots,\varepsilon_d\), replacing each \(X_j\) by \(\varepsilon_j X_j\) preserves the joint law. The determinant of the affine matrix with first row all ones is therefore, up to a common sign \(\prod_j\varepsilon_j\), a sum \(\sum_j\varepsilon_j a_j\). Hence if
\[
H(v)=\mathbb E_\varepsilon\Big|\sum_{j=0}^d \varepsilon_jv_j\Big|,
\]
the mean affine determinant in absolute value is \(\mathbb E_X H(a)\). The function \(H\) is convex and invariant under sign changes and permutations of its coordinates. Average all permutations of the nonnegative vector \(|a|\) and apply Jensen:
\[
 H(a)\ge \frac{\sum_j|a_j|}{d+1}\,
               \mathbb E_\varepsilon\left|\sum_{j=0}^d\varepsilon_j\right|.
\]
For uniform origin-symmetric \(K\) this gives
\[
 F(K)\ge G_K(0)\,c_{d+1},\qquad
 c_j=\mathbb E\left|\sum_{i=1}^{j}\varepsilon_i\right|.                 \tag{1}
\]
The sequence \(c_j\) is nondecreasing (condition on the previous partial sum and use convexity of absolute value), and \(c_7=35/16>2\).

## 2. Cylinder computation at the midpoint of a base

Let \(K=[-1,1]\times C\) with \(C=-C\subset\mathbb R^{d-1}\), and write \(X_i=(U_i,W_i)\). The \(U_i\) are independent uniform on \([-1,1]\), independent of the symmetric tangential columns \(W_i\). Let \(b_i\) be the signed cofactors in the first-row expansion of a \(d\times d\) matrix with remaining rows given by \(W_1,\ldots,W_d\). For any independent Rademacher signs \(\sigma_i\), the sign change \(W_i\mapsto\sigma_iW_i\) preserves their law and changes each \(b_i\) to \((\prod_j\sigma_j)\sigma_i b_i\). Consequently
\[
 G_K(e_1)=\mathbb E\left|\sum_i (U_i-1)b_i\right|
         =\mathbb E\left|\sum_i \sigma_i(U_i-1)b_i\right|
         =2\,G_K(0),                                               \tag{2}
\]
since the variables \(\sigma_i(U_i-1)\) are independent uniform on \([-2,2]\) and independent of the original cofactors. This applies to the cube \(Q=[-1,1]^d\). There \(G_Q(0)>0\) by absolute continuity and the determinant polynomial, so (1)–(2) give \(G_Q(e_1)<F(Q)\) for \(d\ge6\).

## 3. Symmetric cap addition

For real \(p>1\) let \(K_p=\{x:\sum_i|x_i|^p\le1\}\). It is unconditional and strictly convex, with \(e_1\) on its boundary. Its uniform density converges almost everywhere and in \(L^1\) to that of \(Q\) as \(p\to\infty\), because the bodies are contained in \(Q\) and their indicator functions tend to one on the interior of \(Q\). All integrands are bounded on \(Q\), so the strict gap \(G_{K_p}(e_1)<F(K_p)\) persists for sufficiently large \(p\). Fix such \(K=K_p\).

Let \(L_\delta=\operatorname{conv}(K,\pm(1+\delta)e_1)\). These bodies are also unconditional. Their added part \(A_\delta=L_\delta\setminus K\) is contained in the union of neighborhoods of \(e_1,-e_1\) whose radii tend to zero. To prove this, take a sequence \(\delta\downarrow0\) and \(y_\delta\in A_\delta\) converging to \(y\in K\) (Hausdorff convergence). A separating unit normal \(u_\delta\) has \(\langle u_\delta,y_\delta\rangle>h_K(u_\delta)\). Thus one of the apexes \(\pm(1+\delta)e_1\) has support value greater than \(h_K(u_\delta)\). Extract a subsequence so that the normal converges to a unit \(u\) and the sign is fixed. Then both \(y\) and the corresponding \(\pm e_1\) attain \(h_K(u)\). Strict convexity forces them to be equal, proving concentration.

Put \(\eta_\delta=|A_\delta|/|K|\). This is positive because the new apex is strictly outside and the cone to an interior ball has positive exterior volume; it tends to zero by Hausdorff convergence and zero boundary volume. The uniform law on \(L_\delta\) is the measure mixture of the uniform law on \(K\) and on \(A_\delta\), with weights \(1/(1+\eta_\delta)\) and \(\eta_\delta/(1+\eta_\delta)\). All determinant contributions with at least two points outside \(K\) are \(O(\eta_\delta^2)\), since the integrands are bounded on a fixed compact set. The one-outside coefficient tends to \(G_K(e_1)\) by the concentration just proved, continuity of \(G_K\), and \(G_K(e_1)=G_K(-e_1)\). Thus
\[
 F(L_\delta)=F(K)+(d+1)\eta_\delta\,[G_K(e_1)-F(K)]+o(\eta_\delta).
\]
The bracket is strictly negative. Taking \(\delta>0\) small completes the proof. The same choice \(p\) can be made arbitrarily large, so both bodies can be arbitrarily close to \(Q\). This normalized first variation is the usual Crofton-type argument as in Rademacher's boundary-point criterion, but the explicit symmetric construction (1)–(2) provides the required new comparison.

## 4. Explicit exponential reversal in the unconditional class

Let \(k=19\), \(Q=[-1,1]^k\),
\[
 L=\operatorname{conv}(Q,\pm2e_1,\ldots,\pm2e_k),
 \qquad K=L\cap[-21/20,21/20]^k.
\]
Both laws have scalar covariance, by coordinate permutations and sign changes. The outer body is precisely the cube and its \(2k\) face-based pyramids of height 1. In fact the inequalities \(|x_i|+|x_j|\le2\) for distinct \(i,j\) hold on \(Q\) and on all apexes. Thus if \(|x_i|>1\), every other \(|x_j|\) is at most \(2-|x_i|\), the section of the indicated pyramid; inside the cube there is nothing to check. The pieces' interiors are disjoint.

The total volume of the pyramids equals \(|Q|\). On one pyramid, at depth \(U=|x_i|-1\in[0,1]\), the remaining \(k-1\) coordinates are independent uniform on \([-(1-U),1-U]\) and \(U\) has density \(k(1-U)^{k-1}\). In particular \(\mathbb EU=1/(k+1)\), \(\mathbb EU^2=2/[(k+1)(k+2)]\), and \(\mathbb E(1-U)^2=k/(k+2)\). The mean squared radius on the whole pyramid is therefore \(k/3+4/(k+1)\), and on \(L\) it is
\[
 t_L=k/3+2/(k+1)=193/30.
\]
The tips removed to form \(K\) are the parts \(U>1/20\); their volume fraction within \(L\) is \(\theta=(19/20)^{19}/2\). Conditional on this tip, replace \(U\) by \(1/20+(19/20)U_0\) with the original depth law for \(U_0\). The radial-square mean is thus
\[
 t_{\rm tip}
 = (21/20)^2+\frac{2(21/20)(19/20)}{k+1}
  +\frac{2(19/20)^2}{(k+1)(k+2)}
  +\frac{k(k-1)(19/20)^2}{3(k+2)}
 =7327/1200<t_L .
\]
Hence the scalar-coordinate covariance ratio is
\[
 \rho:=\frac{t_L-\theta t_{\rm tip}}{(1-\theta)t_L}
 =1+\frac{393}{7720}\frac{19^{19}}{2\cdot20^{19}-19^{19}},
 \qquad \sqrt{\rho}=1.0059018\ldots>1.0059.                         \tag{3}
\]
The strict rational comparison follows by squaring \(10059/10000\) and cross-multiplying.

In dimension \(d\), take \(\lfloor d/19\rfloor\) copies of the pair and append identical intervals on both sides for the remainder. These products are unconditional and nested, and their covariance-determinant ratio is \(\rho^{19\lfloor d/19\rfloor}\). The [uniform first/second moment comparison](sylvester-inclusion-exponential-rate.md), or directly the product estimate of [Ferudun, Theorem 6.1](https://eulersolve.org/papers/owr-15215-006/paper.pdf?v=a021c9dbef4f#page=10), shows that the d-th root of their first-moment reversal ratio tends to \(\sqrt{\rho}\). Thus the liminf of the optimal unconditional reversal factors to the \(1/d\) power is at least (3). Ferudun's October 2026 result already proves an unrestricted exponential lower bound with a larger base using a simplex-based asymmetric pair; (3) is a symmetry-restricted strengthening, not an unrestricted numerical record.
