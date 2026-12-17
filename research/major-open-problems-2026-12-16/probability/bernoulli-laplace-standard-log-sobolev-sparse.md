# Sharp standard log-Sobolev asymptotics for every sparse Boolean slice

17 December 2026. Research draft, independently proof-checked.

Same package as the logarithmically balanced multislice result, but with a different leading constant and a different exposure. Research manuscript, 17 December 2026; independent cold check requested.

Let \(\pi\) be uniform on the \(k\)-subsets of \([n]\) and give each unordered swap rate one. Thus
\[
 \mathcal E(f)=\tfrac12 \mathbb E_\pi\sum_{a<b}(f(S^{ab})-f(S))^2,
 \qquad C(n,k)=\sup \operatorname{Ent}_\pi(f^2)/\mathcal E(f).
\]
The supremum is over positive energies; use \(C(n,0)=0\). For every \(1\le k\le n/2\),
\[
 \frac{c(k/n)}{n}\ \le\ C(n,k)\
 \le\ \frac1k\sum_{j=1}^k \frac{\log((n-k+j)/j)+3}{n-k+j}
 \ \le\ \frac{\log(n/k)+4}{n-k},
 \qquad c(p)=\frac{\log((1-p)/p)}{1-2p}
 \tag{1}
\]
with \(c(1/2)=2\). Therefore for **every** sequence \(k/n\to0\), \(nC(n,k)\sim\log(n/k)\), including fixed \(k\) and \(k\) diverging arbitrarily close to linear. By complement symmetry this also holds with \(k\) replaced by \(k_*=\min(k,n-k)\). In the normalization with rate \(1/n\) for each unordered transposition, the constant \(\tau_{\rm LS}=nC(n,k)\) has leading factor one. For attempted total rate one, the entropy-to-energy constant is \(\binom n2 C(n,k)\sim(n/2)\log(n/k)\).

For the lower bound use \(f(S)=b(\mathbf1_{\{i\in S\}})\) at one fixed coordinate \(i\). Conditional on occupancy, exactly \(n-k\) partners change it; conditional on emptiness, exactly \(k\) do. Thus the energy is \(n p(1-p)(b(1)-b(0))^2=n\operatorname{Var}_{\mathrm{Bern}(p)}b\), \(p=k/n\). Apply the exact variational constant of the two-state refresh chain (Diaconis–Saloff-Coste, Theorem A.1/A.2).

For the upper bound normalize \(\mathbb E_\pi f^2=1\). From \(S\) choose \(A\) uniformly among its \(k\) occupied sites. Then \(A\) is uniform on \([n]\), and \(S\setminus\{A\}\) is a uniform \((k-1)\)-set of the remaining \(n-1\) sites given \(A\). With \(g_a^2=\mathbb E[f^2\mid A=a]\),
\[
 \operatorname{Ent}_\pi(f^2)
 =\mathbb E[\operatorname{Ent}(f^2\mid A)]+\operatorname{Ent}_{A}(g^2).
 \tag{2}
\]
Given \(S\), each active swap survives the conditional Dirichlet form unless \(A\) is its occupied endpoint, with probability \(1/k\). Thus the first term is at most \((k-1)C(n-1,k-1)\mathcal E(f)/k\).

The map \(S\mapsto S^{ab}\) bijects the conditional uniform law \(A=a\) onto the conditional uniform law \(A=b\); if both \(a,b\in S\) the map fixes \(S\). The \(L^2\) reverse triangle inequality gives
\[
 (g_a-g_b)^2\le \mathbb E[(f(S^{ab})-f(S))^2\mid A=a].
\]
Use \(\mathbb E[\cdot\mid A=a]=(n/k)\mathbb E_\pi[\mathbf1_{\{a\in S\}}\cdot]\) for functions of \(S\). Hence
\[
 \operatorname{Var}_A(g)
 \le \frac1{2nk}\mathbb E_\pi\sum_{a\in S,\ b\notin S}(f(S^{ab})-f(S))^2
 =\frac{\mathcal E(f)}{nk}.
 \tag{3}
\]
For each fixed \(S\) the oriented sum occupied-to-empty lists every nonzero unordered-swap term exactly once.

Crucially, \(0\le g_a^2\le n/k=:M\), because conditioning on \(A=a\) for functions of \(S\) is just conditioning on \(a\in S\). Put \(\phi(x)=x^2\log x^2\), \(\phi(0)=0\). Its derivative extends continuously to zero, and \(\phi''(x)=2\log x^2+6\le2(\log M+3)\) on \(0<x\le\sqrt M\). The difference \(\phi(x)-(\log M+3)x^2\) is concave on the closed interval (continuity at zero), so the upper Taylor inequality holds everywhere there. Taking it at \(\bar g=\mathbb E_A g\) and averaging the linear term away,
\[
 \operatorname{Ent}_A(g^2)=\mathbb E_A\phi(g)\le
 \phi(\bar g)+(\log M+3)\operatorname{Var}_A(g)
 \le(\log M+3)\operatorname{Var}_A(g),
\]
because \(\mathbb E_A g^2=1\) and \(0\le\bar g\le1\). Combine (2)–(3):
\[
 k C(n,k)\le (k-1)C(n-1,k-1)+(\log(n/k)+3)/n .
\]
Iterate with \(n-k\) fixed. Use \(\sum_{j=1}^k\log(k/j)\le k\) (e.g. the lower integral bound for \(\log(k!)\)) to prove the last upper bound in (1). The lower and upper bounds have the same leading term whenever \(k/n\to0\).

**Priority and scope.** [Diaconis–Saloff-Coste (1996), Appendix A](https://doi.org/10.1214/aoap/1034968224) provide the exact lower comparison. [Lee–Yau (1998), Theorem 5 and §4](https://doi.org/10.1214/aop/1022855885) established the sharp order with constants, conditioning on a site instead of a size-biased occupied site. [Salez (2021), Theorem 1.6](https://doi.org/10.5802/ahl.99) quotes that order, and [Bristiel–Caputo, Theorem 1.12 and Remark 1.13](https://arxiv.org/abs/2109.06009) obtain the exact entropy-factorization coefficient, not this squared-increment coefficient; the comparison gives constant factors. The [sharp uniform modified-LSI preprint](https://www.gokhanmergen.com/agentic-information-theory/papers/boolean-slice-sharp-mlsi.html) concerns a different form \(\mathcal E(f,\log f)\). This theorem does not claim the best leading constant for \(k/n\to p\in(0,1)\) or the best finite second term. A [current problem catalogue](https://www.gokhanmergen.com/agentic-information-theory/problems/log-sobolev-slice-sharp-constant.html) lists the standard problem as related and reports known order; its December modified-LSI development is distinct.