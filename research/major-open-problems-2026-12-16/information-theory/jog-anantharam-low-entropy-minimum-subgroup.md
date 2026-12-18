# Jog–Anantharam minimum subgroup principle at low entropy: exact reduction and all extremizers

Let \(G\) be any nontrivial **finite group**, not necessarily abelian, and use natural logarithms. Define
\[
 f_G(x,y)=\min\{H(XY):X,Y\ {\rm independent},\ H(X)=x,\ H(Y)=y\}.
\]
Let \(p\) be the smallest prime divisor of \(|G|\). For each fixed \(K\ge1\) there exists \(\epsilon=\epsilon(G,K)>0\) such that, whenever \(0<x,y<\epsilon\) and \(K^{-1}\le x/y\le K\),
\[
 \boxed{f_G(x,y)=f_{\mathbb Z/p\mathbb Z}(x,y).} \tag{1}
\]
**Every** minimizing pair has \({\rm supp}(X)=x_0 C,\ {\rm supp}(Y)=C y_0\), where \(x_0,y_0\) are the unique heavy atoms and \(C=\langle g\rangle\) is cyclic of order \(p\). After translating and identifying the shared unique leading rare atom \(g\) with \(1\), the two minimizing laws are uniquely determined by \((x,y,p)\). The canonical shapes and value are real-analytic locally in this region, and the shapes coincide if \(x=y\).

Quantitatively, write \(P,Q,R=P*Q\) for the normalized input/output distributions, \(a=P(g)\), \(b=Q(g)\), and \(a_0=h^{-1}(x),b_0=h^{-1}(y)\) for the small inverse of binary entropy. Uniformly over the above ratios as \(x,y\downarrow0\), \(a\sim a_0,\ b\sim b_0\) and
\[
 P(g^j)\sim\frac{a^j}{j!},\qquad
 Q(g^j)\sim\frac{b^j}{j!},\qquad
 R(g^j)\sim\frac{(a+b)^j}{j!}\qquad(1\le j<p). \tag{2}
\]
These are the corresponding leading powers of the Poisson law reduced mod \(p\); not an assertion that wrapped Poisson is the exact minimizer. In particular for even-order \(G\) the value is exactly the binary formula \(h(a_0+b_0-2a_0b_0)\) throughout this window.

**Source and scope.** Jog–Anantharam formulate the equality-constrained \(f_G\), explicitly determine it for groups of order \(2^n\), and state the minimum-subgroup/coset principle as an intuition in their [ISIT 2013 paper, p. 2](https://people.eecs.berkeley.edu/~ananth/2011%2B/JogAnantharam_ISIT2013_EPI_MGL.pdf#page=2), and [arXiv:1207.6355, pp. 3–4](https://arxiv.org/pdf/1207.6355#page=4) (arXiv version states abelian, published [IEEE TIT 2014, DOI](https://doi.org/10.1109/TIT.2014.2317692) and ISIT version state general \(2\)-groups). Their exact binary/\(2\)-group case is prior. This proves the stated support principle over **arbitrary** finite groups for sufficiently low comparable entropies. It is not the global separately-convex conjecture: [Roullet–Rioul 2026, Theorems 2–3](https://arxiv.org/pdf/2612.21934) analyze near the maximum entropy and disprove that conjecture already on \(\mathbb Z_3\); [Mergen 2026](https://doi.org/10.5281/zenodo.25266609) independently treats composite/finite abelian groups and the second-order law below **nontrivial subgroup entropy thresholds**, distinct from tending to zero. A targeted exact-phrase and nearby-source check did not find the low-entropy minimum-order support theorem or its unique-shape/Poisson profile. No claim for \(x=0\) or \(y=0\) (then a marginal is unconstrained apart from fixed entropy), unbounded ratios, or arbitrary entropies.

## 1. Locate the common rare atom

All implied bounds are uniform as \(t=a_0+b_0\downarrow0\) in the stated ratio cone, allowed to depend on \(G,K\); write \(L=\log(1/t)\). Compactness gives minimizers, and any small-entropy law concentrates on a unique atom (e.g. \(H(P)\ge-\log\max_i P_i\)). Normalize \(X\mapsto x_0^{-1}X,\ Y\mapsto Yy_0^{-1}\); this normalizes their heavy atoms to the identity \(e\) and translates the output on the left and right, without needing commutativity. Set \(A=1-P_e,\ B=1-Q_e\). The entropy split \(x=h(A)+A H(P_{\rm tail})\), and its \(Q\)-analogue, give \(A\le a_0,\ B\le b_0,\ A\sim a_0,\ B\sim b_0\). Here \(h(A)=A\log(1/A)+O(A)\), and \(|G|\) is fixed, so binary inversion (or elementary monotonicity of this asymptotic) gives the equivalents uniformly. In particular \(A,B,a_0,b_0\asymp t\).

For \(u,v\ge0\) let \(\ell(u,v)=(u+v)\log(u+v)-u\log u-v\log v\), with \(0\log0=0\). Let \(D\) be the event that both inputs are nonidentity. It is measurable given \(X,XY\), so \(H(X|XY)=H(D|XY)+H(X|XY,D)\). On \(D^c\) each output \(s\ne e\) has the two contributions \((s,e),(e,s)\), of weights \(P_sQ_e,P_eQ_s\). The unconditioned entropic term of this event is their sum of \(\ell\)'s. The remaining terms lie between \(0\) and \(h(AB)+AB\log|G|=O(t^2L)\). By monotonicity and degree-one homogeneity of \(\ell\), the factors \(P_e,Q_e=1-O(t)\) change the sum by \(O(t^2)\). Thus
\[
 H(X|XY)=\sum_{s\ne e}\ell(P_s,Q_s)+O(t^2L). \tag{3}
\]
For fixed input entropies the objective is to maximize (3), because \(H(X,Y)=H(XY)+H(X|XY)\). Test binary masses \(a_0,b_0\) at one common nonidentity atom. For any optimizer,
\[
 0\le [\ell(a_0,b_0)-\ell(A,B)]
       +[\ell(A,B)-\textstyle\sum_{s\ne e}\ell(P_s,Q_s)]\le O(t^2L).
\]
The second bracket is nonnegative by concavity of binary entropy: it is \((A+B)\) times the weighted Jensen–Shannon divergence between the two normalized tails, with weight \(A/(A+B)\) bounded away from 0 and 1. The first derivatives \(\partial_A\ell=\log(1+B/A)\), \(\partial_B\ell=\log(1+A/B)\) are bounded below along the comparable segment, so \(a_0-A,b_0-B=O(t^2L)\). Hence \(A H(P_{\rm tail})=h(a_0)-h(A)=O(t^2L^2)\), and analogously for \(Q\). If \(\eta\) denotes a normalized tail's mass off its largest atom, then \(h(\eta)\le H(P_{\rm tail})=O(tL^2)\). First \(\eta=O(tL^2)\) since \(\eta\to0\); then \(\log(1/\eta)\ge L-O(\log L)\) gives \(\eta=O(tL)\). The JS bound tends to zero, so the two nearly point-mass tails have the same dominant atom \(g\ne e\) for sufficiently small \(t\) (separated point masses have a uniformly positive JS here). Write \(a=P_g\sim a_0,b=Q_g\sim b_0\). Thus
\[
 \sum_{i\notin\{e,g\}}P_i+\sum_{i\notin\{e,g\}}Q_i=O(t^2 L). \tag{4}
\]

## 2. Exact support, including super-tiny coordinates

First optimize within each law's own positive face. The entropy constraint is regular since \(\log(P_e/P_g)>0\), and the output support stays fixed under variations within those faces. For all positive \(P_i\), \(i\ne e\), the exact stationary equation is
\[
 D_i^P:=\sum_{j:Q_j>0}Q_j\log(R_j/R_{ij})
      =\lambda_P\log(P_e/P_i). \tag{5}
\]
For \(Q\), replace \(Q_j\) by \(P_j\) and \(ij\) by \(ji\), with multiplier \(\lambda_Q\). Positivity in (5) follows from \(R_j\ge P_eQ_j,\ R_{ij}\ge P_iQ_j\). Since \(R_e=1-O(t)\), \(R_g=a+b+O(t^2)\), and the weighted log terms with \(j\ne e\) for \(i=g\) have absolute sum \(O(tL)\) by these bounds, evaluation at \(g\) yields
\[
 \lambda_P=1-\frac{\log(1+b/a)}{\log(1/a)}+O(t),\qquad
 \lambda_Q=1-\frac{\log(1+a/b)}{\log(1/b)}+O(t). \tag{6}
\]
In particular both are near \(1\).

**Support opening.** If \(P_i=0\) but \(R_i>0\), give \(P_i\) a small amount \(\xi\) from \(P_e\), and transfer \(\eta\) from \(P_g\) back to \(P_e\) to keep \(H(P)\) fixed. Taylor expansion at the originally positive entries (or the implicit function theorem there) gives
\[
 \eta=\frac{\xi\log(1/\xi)}{\log(P_e/a)}+o(\xi\log(1/\xi)).
\]
In this variation \(\xi\to0\) at a fixed optimizer, so all positive output entries can be Taylor-expanded. Newly positive output coordinates can only arise from the new \(P_i\), with total coefficient \(\sum_{j:R_{ij}=0}Q_j\). Because \(R_i>0\), this excludes \(j=e\) and the coefficient is at most \(B\). The resulting output entropy change has leading coefficient at scale \(\xi\log(1/\xi)\) at most \(B-\lambda_P<0\): the decrease from \(\eta\) is \(-\lambda_P\) by (5) at \(g\). Contradiction. The same argument for \(Q_i=0\) uses \(A-\lambda_Q<0\). Thus \({\rm supp}(P)={\rm supp}(Q)={\rm supp}(R)\), a subgroup since it contains the identity and equals its own product, inside a finite group.

**Exponential-ratio estimate without any lower bound on positive masses.** In (5), for \(j\ne e\) use the one-sided bound \(Q_j\log(R_j/R_{ij})\ge Q_j\log R_j\), whose sum is \(\ge-O(tL)\) because \(R_j\ge P_eQ_j\). Rearranging gives
\[
 \log(R_i/P_i)\ge (1-\lambda_P/Q_e)\log(1/P_i)-O(tL).
\]
By (6), \(1-\lambda_P/Q_e=\log(1+b/a)/\log(1/a)+O(t)>0\). Combining with (4) shows, uniformly at every \(i\notin\{e,g\}\) in the support,
\[
 P_i/R_i\le (a/(a+b))^2+o(1),\qquad
 Q_i/R_i\le (b/(a+b))^2+o(1).
\]
Because \(a/b\) is comparable, the sum of these bounds is less than \(1-\kappa\) for some fixed \(\kappa>0\). Dropping the two single-input terms \(Q_eP_i\), \(P_e Q_i\) in the convolution then gives the key uniform inequality
\[
 R_i\le C_{G,K}\sum_{j,k\ne e:\,jk=i}P_jQ_k\qquad(i\notin\{e,g\}). \tag{7}
\]
Outside the support it also holds. Sum (7) over \(i\notin \langle g\rangle\). At least one of \(j,k\) is outside that cyclic subgroup, so the result is at most \(C_{G,K}(B P(\langle g\rangle^c)+A Q(\langle g\rangle^c))=O(t)R(\langle g\rangle^c)\), using \(P_i\le R_i/Q_e,\ Q_i\le R_i/P_e\). Thus the support is exactly \(\langle g\rangle\).

## 3. All layers have Poisson leading powers

Let \(m=\operatorname{ord}(g)\), index by \(0,\dots,m-1\) and now use cyclic additive indices. By (7), every nonleading tail \(R_i=O(t^2)\). More generally bound \(P_i,Q_i\) by \(O(t^{\min(i,h)})\) for \(i\ge1\), starting at \(h=1\). For \(i\ge h+1\), if \(j,k\ge1\) and \(j+k\equiv i\bmod m\), then \(j+k\ge h+1\) and \(\min(j,h)+\min(k,h)\ge h+1\). Equation (7) improves the bound to \(O(t^{h+1})\) on these layers, using \(P_i\le R_i/Q_e,Q_i\le R_i/P_e\). Iterate to get \(P_i,Q_i,R_i=O(t^i)\) for \(1\le i<m\).

Whenever \(R_i\gg t^M\) at a fixed exponent, (5) also gives \(\log(1/P_i),\log(1/Q_i)=O(L)\): the absolute sum of \(j\ne e\) terms is at most \(B\log(1/P_i)+O(tL)\) using \(R_{ij}\ge P_iQ_j\), which is absorbed into the left side since \(\lambda_P-B\) is bounded below. In that range \(\log(R_i/P_i)=(1-\lambda_P)\log(1/P_i)+O(tL)\) and similarly for \(Q\). Inductively \(R_i\ge P_1Q_{i-1}\gg t^i\), with the starting \(P_1=a,Q_1=b\), and these log equations give \(P_i,Q_i\asymp R_i\). Thus for \(\alpha=a/(a+b)\), \(\beta=1-\alpha\),
\[
 P_i/R_i=\alpha^i(1+o(1)),\qquad Q_i/R_i=\beta^i(1+o(1)).
\]
For \(2\le i<m\), wrap terms with \(j+k=i+m\) have order \(O(t^{i+m})\). Consequently
\[
 (1-\alpha^i-\beta^i+o(1))R_i
  =\sum_{j=1}^{i-1}P_jQ_{i-j}+O(t^{i+m}).
\]
With the starting \(R_1\sim a+b\), the binomial identity proves \(R_i\sim(a+b)^i/i!\) and the two input equivalents. All \(o(1)\)'s are uniform because the order is at most \(|G|\), each required lower bound follows from a finite induction, and \(1-\alpha^i-\beta^i\) is bounded below for \(i\ge2\). This includes \(m=2\), with no layers past the first.

## 4. Why the minimizing order is the smallest available one

Suppose a smaller element order \(2\le d<m\) is available in \(G\). Fold the laws on \(0,\ldots,m-1\) to residues mod \(d\) via \(\pi\), placing them in this subgroup for an alternative feasible family. Denote the folded input laws by \(P^\flat,Q^\flat\). The input entropy drops satisfy
\[
 x-H(P^\flat)\sim (d/d!)a^d L,\qquad y-H(Q^\flat)\sim(d/d!)b^d L .
\]
Indeed the exact drop under folding is \(\sum_k P_k\log(P^\flat_{k\bmod d}/P_k)\); the term \(k=d\) gives the displayed leading term, \(k<d\) in total gives \(O(t^d)\) by \(\log(1+v)\le v\), and \(k>d\) gives \(O(t^{d+1}L)\) by the layer bounds. The same calculation on \(R\) gives a drop \(\sim(d/d!)(a+b)^d L\). Though folding need not be a homomorphism, the two cyclic output laws \(\pi_*R\) and \(P^\flat*Q^\flat\) coupled by the original input indices disagree only if their ordinary sum is at least \(m\). This has probability \(O(t^m)\) by the layer bounds, so their entropies differ by \(O(t^mL)=o(t^d L)\), by bounding each of the two conditional entropies by \(h(O(t^m))+O(t^m)\log d\).

Restore \(x,y\) by moving a small amount from residue \(0\) to residue \(1\) in each folded input law. For \(P^\flat\), the derivative of its entropy for that move is \(\log(P^\flat_0/P^\flat_1)\sim L\), uniformly along a move of order \(t^d\), and similarly for \(Q^\flat\). The required masses are \((d/d!)a^d(1+o(1))\) and \((d/d!)b^d(1+o(1))\), by monotonicity and the mean value theorem. Along both moves the derivative of output entropy with respect to the moved mass is \(L(1+o(1))\): in its formula (5) the \(j=0\) contribution is \((1-O(t))\log(R_0'/R_1')\sim L\), and all \(j\ne0\) have total weight \(O(t)\) and logs \(O(L)\) (the folded positive masses of each residue \(0,\dots,d-1\) have polynomial lower bounds from the first \(d\) original layers, unaffected by these moves). Measured on the output entropy, this restored pair improves the optimizer by
\[
 (d/d!)L\,\big((a+b)^d-a^d-b^d+o(t^d)\big)>0,
\]
since comparability bounds the positive cross-term sum below at scale \(t^d\), including \(d=2\). Contradiction. By Cauchy's theorem the smallest available order is \(p\). Minimizers must therefore have the claimed support; conversely \(\mathbb Z_p\) embeds in \(G\), so (1) follows as an exact equality.

## 5. Exact normalized uniqueness

There is nothing to prove for \(p=2\). For \(p\ge3\), fix the normalized cyclic indexing \(g=1\). Put \(\alpha_0=a_0/(a_0+b_0),\ \beta_0=1-\alpha_0\). Every normalized optimizer is described by higher layer coordinates
\[
 u_k=P_k/a_0^k,\quad v_k=Q_k/b_0^k,\quad 2\le k<p,
\]
which lie in an arbitrarily small fixed positive box about \(u_k=v_k=1/k!\) as the entropies get small, by §3. On such a box solve the two entropy constraints for \(P_1,Q_1\), taking \(P_0,Q_0\) by normalization. Existence and uniqueness of these near \(a_0,b_0\) follow from monotonicity in \(P_1,Q_1\) with derivatives \(\sim L\) and entropy discrepancy \(O(t^2L)\) at \(a_0,b_0\), by a bracket of \(O(t^2)\) in each first mass. Moreover \(P_1=a_0+O(t^2)\) and its \(u_k\)-derivative is
\[
 -a_0^k\,\frac{\log(P_0/P_k)}{\log(P_0/P_1)}=O(a_0^k),
\]
similarly for \(Q\). Thus the first scaled entries tend to \(1\) in \(C^1\). Polynomial convolution now gives \(R_k/t^k=C_k+O(t)\) in \(C^1\) on the box, where
\[
 C_k=\sum_{i+j=k}\alpha_0^i\beta_0^j u_i v_j,\qquad u_0=v_0=u_1=v_1=1.
\]
The bounds follow by differentiating the finite sums, and terms with wrap have strictly higher degree. The leading \(C_k\)'s are bounded above and away from zero on the box uniformly in the compact ratio range. In (5), \(D_k^P=\log(1/R_k)+O(tL)\) in \(C^1\) (the nonzero \(j\)'s have \(Q_j=O(t)\) in \(C^1\), each output log is \(O(L)\) and has \(O(1)\) derivative, and \(R_0=1+O(t)\) in \(C^1\)). Evaluating at \(k=1\) gives (6) in \(C^1\) with \(a_0,b_0\) in place of \(a,b\). Hence the exact KKT vector \((D_k^P-\lambda_P\log(P_0/P_k),\ D_k^Q-\lambda_Q\log(Q_0/Q_k))_{2\le k<p}\) converges in \(C^1\), uniformly in the ratios, to
\[
 (\log u_k-\log C_k,\ \log v_k-\log C_k)_{2\le k<p}.
\]
At the common Poisson coefficients \(u_k=v_k=C_k=1/k!\), the limiting Jacobian is block lower triangular, with \(k\)-th diagonal block
\[
 k!\begin{pmatrix}1-\alpha_0^k&-\beta_0^k\\-\alpha_0^k&1-\beta_0^k\end{pmatrix}.
\]
Its determinant is \((k!)^2(1-\alpha_0^k-\beta_0^k)>0\). The inverses of the full limiting matrices are uniformly bounded by compactness. Shrink the positive box once, and then take \(t\) small, so that the exact Jacobian times the inverse of the limiting central Jacobian (in the appropriate order) differs from the identity by less than \(1/2\) in norm throughout the box. Integrating along any segment proves injectivity of the exact KKT vector there. All optimizers are in the box and are zeros, so there is only one normalized pair. The exact entropy solving and residual equations are real analytic at positive masses and have invertible relevant Jacobians, so the real-analytic IFT gives the asserted local regularity. Exchanging \(P,Q\) on the now cyclic group when \(x=y\) proves equality of the two shapes. Translations and copies of the common order-\(p\) subgroup give precisely the original minimizers.
