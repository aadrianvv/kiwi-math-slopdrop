# Clique sums for Brenti's τ-polynomial: cographs and join–clique-sum classes

**Theorem.** Let \(P_G(t)\) be the usual chromatic polynomial of a finite simple graph \(G\), and \(\omega(G)\) its clique number. Put \(F_G(t)=(-1)^{|V(G)|}P_G(-t)\), and let \(T:\mathbb R[t]\to\mathbb R[x]\) send each falling factorial \(t_{\underline j}\) to \(x^j\). Define
\[
Q_{G,k}(x)=T\left(F_G(t)/t^{\overline k}\right),\qquad 0\le k\le\omega(G),
\]
where \(t^{\overline k}=t(t+1)\cdots(t+k-1)\), and the \(k=0\) quotient is \(F_G\). The class of graphs for which **every \(Q_{G,k}\) has all zeros real and nonpositive** is closed under arbitrary clique sums and graph joins. It contains all cographs, all cycles, and hence all graphs built from single vertices and cycles by arbitrarily interleaving joins and clique sums (with the empty clique allowed). More generally, it contains any graph whose nonreal chromatic roots \(s+it\) satisfy \(4t^2\le1+4s\).

Consequently, if \(G,H\) meet in any clique, \(\tau_G\) is real-rooted, and \(H\) belongs to the displayed class, then \(\tau_{G\cup H}\) is real-rooted, where \(\tau_G=Q_{G,0}\) is Brenti's polynomial. In particular any cograph can be glued along any clique of matching size to any \(\tau\)-real graph. This answers the \(\tau\) half of Brenti–Royle–Wagner (1994), Conjecture 6.5, for this one-sided family; it is **not** the full conjecture. No general equivalence between real-rootedness of \(\tau_G\) and all its normalized \(Q_{G,k}\) is asserted.

## 1. Two transport products

Denote by PF a nonzero polynomial with nonnegative leading coefficient and all zeros real and nonpositive. The quotient in \(Q_{G,k}\) exists: a clique of size \(k\) requires \(k\) distinct colors, so \(t_{\underline k}\) divides \(P_G(t)\). Substituting \(-t\) gives the rising divisor. The usual expansion \(P_G(t)=\sum_j(-1)^{n-j}c_jt^{\overline j}\) is equivalent to \(F_G(t)=\sum_j c_jt_{\underline j}\), so \(Q_{G,0}=\tau_G\). Its coefficients are nonnegative, by the chromatic broken-circuit sign theorem for \(F_G\) and the nonnegative ordinary Stirling transform \(T(t^n)\). In particular \(\tau\)-real implies PF and for nonempty graphs \(x\mid\tau_G\) since \(F_G(0)=0\).

Let \(f\diamond g=T(T^{-1}f\cdot T^{-1}g)\). This preserves PF (Brenti–Royle–Wagner, Proposition 4.4). One direct proof: on \(x^p,x^q\) the falling factorial product counts matchings \(M\) of \(K_{p,q}\), with monomial \(x^{p+q-|M|}\). For \(f=\prod_i(x+a_i)\), \(g=\prod_j(x+b_j)\), add a private leaf at each real vertex, with its edge of weight \(a_i\) or \(b_j\). Selecting the private edges removes those vertices from the complete bipartite matching problem, and expansion by the selected private edges gives \(\diamond\). All weights are nonnegative. The weighted Heilmann–Lieb matching theorem yields PF: if \(d=p+q\), the usual signed matching polynomial on a graph with \(N\) vertices is \((-1)^d z^{N-2d}D(-z^2)\), where \(D(x)=\sum_M w(M)x^{d-|M|}\); any nonzero nonreal or positive zero of \(D\) would yield a nonreal zero of the matching polynomial. The relation is used only at \(z\ne0\), so does not require \(N\ge2d\). A positive leading scalar factors out.

For an integer \(a\ge0\), use the generalized Lah transform
\[
L_a(y^j)=T\bigl((t+a)^{\overline j}\bigr).
\]
This is degree-preserving unitriangular, and its formal exponential formulas are
\[
L_a(e^{yu})=(1-u)^{-a}\exp(xu/(1-u)),\qquad
L_a^{-1}(e^{xu})=(1+u)^{-a}\exp(yu/(1+u)).
\]
Indeed the rising-factorial exponential series is \((1-u)^{-t-a}\), and \(T(e^{t z})=e^{x(e^z-1)}\) by the falling factorial binomial identity. Substitution gives the inverse. Define \(f*_{a,b}g=L_{a+b}(L_a^{-1}f\,L_b^{-1}g)\). The main bridge is:
\[
f,g\text{ PF }\Longrightarrow f*_{a,b}g\text{ PF},
\tag{1}
\]
provided \(x\) divides an input whenever its own parameter is zero, except that a scalar at parameter zero is allowed as an identity up to scaling. The \(a=b=0\) case with these divisibility requirements is precisely the product theorem of Kang–Liu–Sun–Zhang (September 2026); the positive/mixed parameter cases provide the extra needed transport.

## 2. Exact matching model for the generalized product

Write \(D=1-uv\), \(A=(1+u)(1+v)\), and \(\Phi=(u+v+2uv)/D\), so \(1+\Phi=A/D\). The exponential formula above gives, for arbitrary parameters \(a,b\ge0\),
\[
\sum_{p,q\ge0}(x^p*_{a,b}x^q)\frac{u^pv^q}{p!q!}
  =e^{x\Phi}\,(1+u)^b(1+v)^a/D^{a+b}=:E_{a,b}.
\tag{2}
\]

For monomial \(x^p*_{a,b}x^q\), use \(p\) labeled red and \(q\) labeled blue real source vertices (left part), each with a same-color target copy (right part), **except** that when \(a=0\) a fixed distinguished red source has no target copy, and when \(b=0\) a fixed distinguished blue source has no target copy. In a zero-parameter color with this restriction assume its degree is positive. Add \((a-1)_+\) red and \((b-1)_+\) blue ghost targets and one universal uncolored target. Sources connect to all opposite-color targets and to the universal target; no other edges yet. Each matching has weight \(x^{p+q-|M|}\). We verify this is the polynomial in (2).

First omit the universal target. Read an edge from a source to a real partner as a directed arc on the two-colored real labels, and an edge to a ghost as an arc terminating there. Each real label has indegree and outdegree at most one, so components are directed alternating cycles and paths, including isolated real vertices and ghost-ending paths. Each unmatched real source contributes one \(x\), so every real-ending path contributes \(x\), and cycles and ghost-ending paths contribute none. Ordinary alternating cycles of length \(2\ell\) have exponential series term \((uv)^\ell/\ell\): labels within the colors determine the cycle up to its \(\ell\) choices of first red label. Their set therefore contributes \(D^{-1}\). The exponential series for one ordinary real-ending path is \(x\Phi\), by counting its alternating color word, strictly ordered along its arcs. Their set contributes \(e^{x\Phi}\). A labeled red ghost, if used, terminates a path of real vertices whose last label is blue; with the unused possibility its factor is \(1+(v+uv)/D=(1+v)/D\). A blue ghost has factor \((1+u)/D\). Restore the universal target by applying \(1+\partial_x\): there are exactly \(p+q-|M|\) available sources in a core matching, each new edge reducing the exponent by one.

* **Both parameters positive.** The core series is \(B=e^{x\Phi}(1+u)^{b-1}(1+v)^{a-1}/D^{a+b-1}\). Applying \(1+\partial_x\) multiplies it by \(A/D\), precisely (2).
* **\(a\ge1,b=0\) (other case by exchanging colors).** The distinguished blue source begins a path, since its incoming target copy is absent. It does not contribute a variable of its own; the series is now normalized with \(v^{q-1}/(q-1)!\). Its path ends in a real label with factor \(x(1+u)/D\), or ends at one of the \(a-1\) red ghosts with factor \((a-1)/(1+v)\): the actual extra real word for a red ghost ends blue, giving \(1/D\), and the chosen ghost’s ordinary factor \((1+v)/D\) must be removed. The other components contribute \(B=e^{x\Phi}(1+v)^{a-1}/D^a\). Thus the core series is \(B[x(1+u)/D+(a-1)/(1+v)]\). Applying \(1+\partial_x\) gives
\[
 B\left[x(1+u)^2(1+v)/D^2+a(1+u)/D\right]=\partial_v E_{a,0},
\]
as required.
* **Both parameters zero.** Both distinguished sources begin real-ending paths; these cannot coincide, since neither can have an incoming arc. They contribute \(x(1+v)/D\) and \(x(1+u)/D\), and nothing for their own marked labels in the series. The core series is \(e^{x\Phi}x^2 A/D^3\). Restoring the universal target gives \(\partial_u\partial_v e^{x\Phi}\), since \(\Phi_u=(1+v)^2/D^2\), \(\Phi_v=(1+u)^2/D^2\), and \(\Phi_{uv}=2A/D^3\). This also independently recovers the previously known monomial identity.

To pass to general inputs \(f=\prod_{i=1}^p(x+\lambda_i)\), \(g=\prod_{j=1}^q(x+\mu_j)\), add a private edge from each real source to its own target copy of weight \(\lambda_i\) or \(\mu_j\). A distinguished color-zero source represents a forced factor \(x\), so has no such edge. Fixing which private edges are chosen removes precisely both copies of each selected label. The remaining graph is the monomial graph with decreased exponents, and every distinguished source remains. Expansion by private selection is therefore exactly \(f*_{a,b}g\), using bilinearity. Weighted Heilmann–Lieb as in §1 proves (1). Positive leading scalars factor out. For a scalar at parameter zero, \(L_0^{-1}(1)=1\) and the product is a scalar multiple of the other factor, as claimed.

An independent integer replay of the direct \(L\)-transform product against the unweighted matching model over \(0\le a,b\le4\), \(0\le p,q\le5\), with positive degree at the zero parameters, gives 841 cases / 5191 coefficient comparisons. The [replay script](brenti-tau-clique-sum-replay.md) is supplied separately; the component proof is uniform and does not use this replay.

## 3. Graph operations and seed classes

Let \(\sigma_G(y)=\sum_j A_j y^j\), where \(A_j\) counts partitions of \(V(G)\) into \(j\) nonempty independent color classes, so \(P_G(t)=\sum_j A_jt_{\underline j}\). For any clique size \(k\) set \(s_{G,k}(y)=\sum_i(-1)^{n-k-i}A_{i+k}y^i\). Dividing \(P_G\) by \(t_{\underline k}\) turns the \(j\)-th basis into \((t-k)_{\underline{j-k}}\), and changing \(t\) to \(-t\) yields \(Q_{G,k}=L_k(s_{G,k})\). A clique in a graph join \(G\vee H\) has its two intersections of sizes \(a,b\), and no color class crosses the two graphs. Thus \(\sigma_{G\vee H}=\sigma_G\sigma_H\) and \(s_{G\vee H,a+b}=s_{G,a}s_{H,b}\). By (1), \(Q_{G\vee H,a+b}=Q_{G,a}*_{a,b}Q_{H,b}\) is PF whenever the two inputs are; the zero parameters meet their extra divisibility by §1.

If \(G\cap H=K_k\), counting colorings with the common clique pinned yields \(F_{G\cup H}=F_GF_H/t^{\overline k}\). Any clique \(C\) of \(G\cup H\) lies entirely on one side, say \(G\), because no edge joins exclusive vertices on opposite sides. Therefore
\[
  Q_{G\cup H,|C|}=Q_{G,|C|}\diamond Q_{H,k}.
\]
This proves arbitrary clique-sum closure of the whole class. Taking \(C=\varnothing\) proves the claimed one-sided result with any other \(\tau\)-real graph. One can check the class property only at maximum \(k=\omega(G)\), if convenient: the quotients for smaller \(k\) differ in the \(t\)-ring by multiplying by linear factors \(t+j\) with \(j\ge0\); their transforms \(x+j\) are PF.

A vertex has normalized polynomials \(x,1\). Any graph with all nonreal chromatic roots \(s+it\) in \(4t^2\le1+4s\) has every normalized polynomial PF: all real chromatic roots are nonnegative, and the rising divisor only removes real linear factors. For a nonreal pair the factor of \(F_G\) is \(t_{\mathrm{var}}^2+2s\,t_{\mathrm{var}}+(s^2+t^2)\); its \(T\)-transform is \(x^2+(1+2s)x+s^2+t^2\) with discriminant \(1+4s-4t^2\ge0\), positive linear coefficient, and positive constant. Combine all factors by \(\diamond\). For a cycle, any nonreal chromatic root is \(1+e^{i\theta}\), and the discriminant is \((1+2\cos\theta)^2\ge0\). Thus all cycles are valid seeds, including equality in the closed parabola. Cographs are the class generated from one vertex by joins and disjoint unions, and disjoint union is a clique sum of size zero.

## 4. Exact range beyond the classical sufficient criterion

The normalized theorem applies to arbitrary clique sums of two copies of \(K_{2,4}\) along an edge. Their common clique has size two. Neither factor satisfies the old root-location sufficient condition of BRW Proposition 5.13. In fact the nontrivial chromatic factor is \(P(z)=(z-1)^3+(z-2)^4\), since coloring the size-two part in one color or two gives \(\chi_{K_{2,4}}(z)=z(z-1)P(z)\). At \(z_0=(41+33i)/20\), the successive Taylor coefficients are
\[
 \frac{-7532+10824i}{160000},\
 \frac{-51944-60192i}{8000},\
 \frac{-5268+2376i}{400},\
 \frac{24+132i}{20},\ 1 .
\]
Their moduli are respectively \(<1/8,>15/2,<20,<8,1\). On \(|z-z_0|=1/40\) the linear term dominates all other terms (\(3/16>1/8+20/40^2+8/40^3+1/40^4\)); Rouché gives one root in the disk. There \(\Re z\le83/40\) and \(\Im z\ge65/40\), so \((\Im z)^2>\Re z+1/4\). This exact witness separates the sufficient conditions; it is not itself the main result.

**Proof-route limit.** An argument based only on real-rooted transforms and the prescribed clique divisor cannot give all of Conjecture 6.5. Indeed \(F(t)=t(t+1)(t^2+t+7)\) has \(T(F)=x(x+2)(x+3)^2\), but \(T(t(t+1)(t^2+t+7)^m)\) fails coefficient log-concavity at index two for all sufficiently large \(m\). For \(\phi=t^2+t+7\) and \(F_m=t(t+1)\phi^m\), the first coefficients are \(c_1=F_m(1)\), \(2c_2=F_m(2)-2F_m(1)\), \(6c_3=F_m(3)-3F_m(2)+3F_m(1)\). Thus \(c_2^2/(c_1c_3)\sim (9/4)(169/171)^m\to0\). The actual graph constraint matters: any graph whose signed chromatic polynomial were \(F\) would have four vertices and two edges by its two leading coefficients, so it would be a forest with \(F_G(1)=4\), whereas \(F(1)=18\). This is **not** a graph counterexample.

## 5. Primary overlap

* [Brenti–Royle–Wagner, *Location of zeros of chromatic and related polynomials of graphs*, Canad. J. Math. 46 (1994)](https://doi.org/10.4153/CJM-1994-002-3), Proposition 4.4 (falling product PF), Proposition 5.12 (empty or single-vertex clique sums), Proposition 5.13 (root-parabola one-sided criterion), Theorem 5.16 (different general formula/its operator obstacle), Conjecture 6.5 p. 76 (both \(\tau\) and \(w\) closure).
* [Kang–Liu–Sun–Zhang, arXiv:2609.07457v1](https://arxiv.org/html/2609.07457v1), Theorems 1.2, 3.2, 4.1 prove ordinary Lah product PF with both inputs divisible by \(x\), and hence ordinary \(\tau\)-real join closure (BRW Conj. 6.6), not closure of the normalized system. The weighted matching mechanism is credited; positive/mixed normalization parameters and their application to clique-sum closure are the point here.
* [Tang–Liu, arXiv:2611.00912v1](https://arxiv.org/html/2611.00912v1), Theorem 1.2 proves the \(w\) half of Conj. 6.5 only. [Zhang–Dong, arXiv:2611.11056v2](https://arxiv.org/html/2611.11056v2) show that ordinary \(\tau\) is not real-rooted on all graphs (high-girth regular counterexamples); their method explains the low-coefficient diagnostic in §4 but not the exact clique-closure question. Targeted searches for normalized \(\tau\) clique sums, cograph cutsets, and parameterized Lah matching products did not find the stated positive/mixed bridge.
