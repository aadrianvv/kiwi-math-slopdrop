# A small-divisor cutoff in the unrestricted small sieve

Research draft, 14 December 2026. We prove a uniform truncation lemma for the Erdős–Ruzsa small sieve. Here "small" means small relative to the endpoint, and the cutoff concerns selected elements of the exceptional set \(\mathcal A(x)\), not arbitrary selected divisors.

Write \(P^-,P^+\) for the smallest and largest prime factor, with \(P^-(1)=\infty,P^+(1)=1\). Set \(F(1)=1\), \(F(n)=\max_{d\mid n,\,d>1}dP^-(d)\) otherwise,
\[
 \mathcal A(x)=\{n:F(n)\le x\},\quad
 \mathcal B(x)=\{n\le x:F(n)>x,\ F(d)\le x
              \text{ for every proper divisor }d\mid n\}.
\]
For \(x\ge 3\), let \(L=\log x,\ N=x/L\). For **any** \(S\subseteq [2,x]\cap\mathbb Z\) put
\[
 D(n)=\#\{s\in S:s\mid n\},\quad
 U=\#\{n\le x:D(n)=0\},\quad W=\sum_{n\le x}(D(n)-1)_+ .
\]

**Cutoff lemma.** For \(J\) sufficiently large, uniformly in \(x,S\),
\[
 \sum_{\substack{s\in S\cap\mathcal A(x)\\
               J\le\log(x/s)<2J}}
 \frac{x/s}{J}\ll (N+U+W)J^{-1/5}.                                      \tag{1}
\]
In particular for any sufficiently large \(J_0\) one can modify \(S\) so that all remaining selected elements of \(\mathcal A(x)\) exceed \(x e^{-J_0}\), without increasing \(W\) or \(\sum_{s\in S}1/s\), and increasing \(U\) by at most \(O((N+U+W)J_0^{-1/5})\).

We use [Weingartner, *The Schinzel–Szekeres function*, Theorems 1, 2 and 8](https://arxiv.org/pdf/2310.13038v2), as well as standard prime estimates (Mertens and the prime number theorem suffice). All constants in (1) are absolute. We assume \(J\le L\), as otherwise the sum is empty.

## 1. Rough parents and smooth parts

Let \(K=\exp(\sqrt J)\). We use the estimate
\[
 M=\sum_{\substack{r\in\mathcal A(x),\ P^-(r)>K\\ 1\le x/r\le e^{6J}}}
        x/r\ll N J^{3/2}.                                                \tag{2}
\]
For \(J\ge L/16\) this follows from the Euler product over \(K<p\le x\), which gives \(M\ll x L/\sqrt J\). If \(J<L/16\), split into bins \(j\le\log(x/r)<j+1\), integer \(0\le j\le 6J\). There is no contribution for \(e^{j+1}<K\). In general, for \(0\le j\le 3L/8\) and \(3/2\le z\le e^{j+1}\), the count in such a bin with \(P^-(r)>z,\ F(r)\le x\) is at most
\[
 D_{\rm W}(x e^{-j},e^{j+1},z)
 \ll \frac{x e^{-j}(j+1)}{L\log z}.                                    \tag{3}
\]
Here \(D_{\rm W}(X,y,z)\) counts \(r\le X\) with \(F(r)\le yr,\ P^-(r)>z\). Use Weingartner's Theorem 8, (14) and (19), with \(\Pi(z)\ll1/\log z\). The terms \(1+\pi(y,z)\le 1+y\) are absorbed since \(y/X\le e^{1-L/4}\). Summation gives (2).

Write each \(s\) in (1) uniquely as \(s=ur\), \(P^+(u)\le K<P^-(r)\). Since \(F\) is monotone under divisibility, \(r\in\mathcal A(x)\). We discard \(u>e^{J/3}\) at negligible total cost. Indeed, for fixed \(u\),
\[
 \sum_{\substack{r\in\mathcal A(x)\\ J+\log u\le\log(x/r)<2J+\log u}}x/r
       \ll N J(J+\log u).                                               \tag{4}
\]
Use (3) with \(z=3/2\) if \(J<L/16,\ \log u\le L/8\); otherwise the trivial \(O(xJ)\) works. With \(\alpha=1/\sqrt J\) we have
\[
 \sum_{P^+(u)\le K}u^{\alpha-1}=\prod_{p\le K}(1-p^{\alpha-1})^{-1}\ll\sqrt J .
\]
Indeed \(\sum_{p\le K}(p^\alpha-1)/p\ll\alpha\sum_{p\le K}(\log p)/p\ll1\), and higher powers are uniformly summable. Thus \(\sum_{P^+(u)\le K,\,u>e^{J/3}}(J+\log u)/u\ll e^{-c\sqrt J}\) for some absolute \(c>0\), by absorbing the polynomial factor in \(u^{\alpha/2}\) with a polynomial in \(J\). This proves the assertion via (4).

## 2. A collision estimate for each parent

For each \(r\) let \(\mathcal U_r\) consist of the remaining \(u\) in this block. Put \(X=x/r\), so \(e^J\le X\le e^{3J}\) for nonempty groups. On the multiples \(rm\le x\) count the excess
\[
 W_r=\sum_{m\le X}\big(\#\{u\in\mathcal U_r:u\mid m\}-1\big)_+ .
\]
Then \(\sum_r W_r\le W\): groups partition a subset of the selected elements, and \(\sum_i(d_i-1)_+\le(\sum_i d_i-1)_+\) for nonnegative integer counts. This pointwise accounting also applies to any regrouping used below.

We need a uniform comparison for functions of the \(K\)-smooth part of \(m\). With weight \(1/X\) per integer \(1\le m\le X\), this part has, up to total absolute error \(O(e^{-c\sqrt J})\), the law of \(\prod_{p\le K}p^{V_p}\) with independent \(\Pr(V_p\ge k)=p^{-k}\) for \(k\ge0\). Indeed parts \(v>e^{J/2}\) in either model have mass at most \(\sum_{P^+(v)\le K,\, v>e^{J/2}}1/v\ll e^{-c\sqrt J}\) by the preceding product. For the others put \(Y=X/v\ge e^{J/2}\). The fraction, normalized by \(Y\), of integers through \(Y\) free of primes up to \(K\) differs from \(\prod_{p\le K}(1-1/p)\) by at most
\[
 O\left(\frac{(\sum_{p\le K}1/p)^h}{h!}+
                   \frac{(h+1)K^h}{Y}\right),\qquad h=\lfloor\sqrt J/10\rfloor .
\]
Use the two consecutive Bonferroni truncations \(h-1,h\) in each model and at most one floor error per product. The estimate is \(O(e^{-c\sqrt J})\); multiplying by \(1/v\) and summing costs \(O(\sqrt J)\), absorbed by decreasing \(c\).

Let \(\mu_u=1/u\), \(\sigma=\sum_{u\in\mathcal U_r}\mu_u\), and \(b=\sigma-\max\mu_u\), for a nonempty group. In the independent model the probability of avoiding every \(u\) is at least \(\prod_u(1-\mu_u)\) by positive association of decreasing events. For completeness, two decreasing functions of one coordinate have nonnegative covariance by comparing independent copies; induction conditioning on one coordinate proves the same for a product law, and iteration gives the assertion for indicators. The union probability transfers by the preceding comparison; the sum of individual probabilities transfers with floor error at most \(e^{J/3}/X\). Subtraction gives
\[
 W_r/X\ \ge\ \sigma-1+\prod_u(1-\mu_u)-O(e^{-c\sqrt J})
       \ \gg\ \min(b,b^2)-O(e^{-c'\sqrt J}).                             \tag{5}
\]
To see the second bound, if \(\sigma>2\) use \(\sigma-1\ge\sigma/2\); otherwise telescope the product to write the main expression as \(\sum_i\mu_i(1-\prod_{j<i}(1-\mu_j))\gg\sum_{j<i}\mu_i\mu_j\ge b^2/2\).

Hence all except one largest \(\mu_u\) per \(r\) contribute to (1) at most
\[
 \ll J^{-1}\big(W+\sqrt{WM}+M e^{-c''\sqrt J}\big)
\]
by Cauchy–Schwarz and (2). If the remaining representative has \(u>J^2\) its total contribution, summed over such parents, is at most \(M/J^3\). These bounds fit (1).

## 3. Representatives

We have \(s=ur\), one representative per \(r\), with \(u\le J^2\). Write \(T=x/s\), \(q=P^-(r)\).

**Case \(q\le T\).** Regroup these representatives by the pair \((u,v)\), \(v=r/q\), and put \(Y=x/(uv)\). Inside this group we have distinct primes \(K<q\le\sqrt Y\), since \(Y=Tq\). Also \(v\in\mathcal A(x)\), \(P^-(v)>K\), and \(x/v=uTq\le J^2 e^{4J}\le e^{6J}\). Consequently the sum of \(Y\) over groups is \(O(M\log J)\), by summing \(1/u\) through \(J^2\).

Write \(\sigma=\sum_q1/q\) in one group and \(W_{u,v}\) for its excess, computed on multiples of \(uv\) as before. If \(\sigma\le1\),
\[
 \frac{W_{u,v}}Y
 \ \ge\ \frac{\sigma^2-\sum_q1/q^2}{4}-\frac{\sigma^3}{6}
 \ \ge\ \frac{\sigma^2}{12}-\frac{\sigma}{4K}.
\]
Indeed \((d-1)_+\ge\binom d2-\binom d3\), each pair product is at most \(Y\) so the pair counts are at least half their unrounded values, and the triple counts are at most their unrounded values. If \(\sigma>1\), split into groups of harmonic mass in \([1/2,1]\) and a remainder of mass below \(1/2\) by stopping greedily at \(1/2\). Summing the preceding bound over the complete groups gives \(W_{u,v}/Y\gg\sigma\). Thus the contribution of this case, the sum of \(Y\sigma/J\), is
\[
 \ll J^{-1}\left(W+\sqrt{WM\log J}+M(\log J)/K\right),
\]
as required. Here again the excesses for the disjoint groups sum to at most \(W\); the two separate estimates of §§2–3 cost at most two uses of this same bound.

**Case \(q>T\)** (including \(r=1\)). We must have \(u>1\), because \(s>1\), \(sP^-(s)\le x\). Fix \(p=P^-(u)\le J^2\). There are \(\gg T\) integers \(m\le T\) with \(p\nmid m\) and \(P^+(m)\le e^J\). In fact, among integers not divisible by \(p\), those divisible by some prime \(\ell>e^J\) number at most
\[
 (1-1/p)T\sum_{e^J<\ell\le T}\ell^{-1}+O(\pi(T))
 \le (1-1/p)T(\log 2+o(1))+o(T),
\]
where the sum is over primes and \(e^J\le T<e^{2J}\).

For each such \(m\), either \(sm\) has at least two selected divisors, or \(sm/p\) is unsieved. Indeed \(s\nmid sm/p\), while any selected divisor of \(sm/p\) also divides \(sm\). Pairs of the first kind number at most \(\sum_{D(n)\ge2}D(n)\le2W\), since \(s,n=sm\) determine \(m\). Pairs of the second kind are **injectively** charged to unsieved integers within this block: the part of \(sm/p\) supported on primes above \(e^J\) equals \(r\), because \(q>T\ge e^J\) and \(u\le J^2\). The unique representative for \(r\) determines \(s,p\) and hence \(m\). Therefore \(\sum T\ll U+W\) here, and division by \(J\) completes (1). No assertion of injectivity between different \(J\)'s is needed; in the application the errors are summed over a geometric sequence.

## 4. Finite descending replacement

For all sufficiently large real \(T\), the following facts hold:
\[
 \sum_{b\in\mathcal B(T)}1/b\le1,\qquad
 |\mathcal A(T)|\ll T/\log T,\qquad
 b>\sqrt T\quad(b\in\mathcal B(T)).
\]
The first two are Weingartner's Theorems 2 and 1. For the last, \(bP^-(b)>T\) by minimality. Moreover the sets of multiples of \(b\in\mathcal B(T)\) through \(T\) partition \([1,T]\cap\mathbb N\setminus\mathcal A(T)\). Existence follows by taking a minimal violating divisor. For disjointness, if distinct \(b,c\) have lcm at most \(T\), neither divides the other, and with \(g=\gcd(b,c)\) one gets
\(T\ge b(c/g)\ge bP^-(c)\), whence \(P^-(c)<P^-(b)\), contradicting symmetry.

Choose \(J_0\) sufficiently large for (1) and these facts. If \(L<J_0\) do nothing; otherwise let \(h\) be the largest nonnegative integer with \(2^h J_0\le L\). For \(J=2^hJ_0,2^{h-1}J_0,\ldots,J_0\), use the **current** set and replace every \(s\) in the block on the left of (1) by the set of all \(sb\), \(b\in\mathcal B(x/s)\). Take the union, removing duplicates also against unchanged elements. This does not increase reciprocal cost. Each replacement covers a subset of the old multiples with multiplicity at most one, so no degree increases, even before removing duplicates. The increase in \(U\) is at most
\[
 \sum_{s\ {\rm replaced}}|\mathcal A(x/s)|
 \ll \sum_{s\ {\rm replaced}}\frac{x/s}{J}
 \le C (N+U+W)J^{-1/5}
\]
with \(U,W\) before this step. A new term \(t=sb\) has
\(\log(x/t)<\tfrac12\log(x/s)<J\). Thus no completed block can be re-entered. The half-open convention assigns a lower endpoint to its own block, including \(J_0\).

Writing \(E=N+U+W\), at each step \(E_{\rm after}\le(1+C J^{-1/5})E_{\rm before}\). The product of the factors is at most \(\exp(CJ_0^{-1/5}/(1-2^{-1/5}))\). Summing the individual bounds on \(U\) using this uniform control gives a total increase \(O(E_{\rm initial}J_0^{-1/5})\). This proves the cutoff lemma.
