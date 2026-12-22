# Pettis differentiability is not determined by the range, even with perfect variation

We answer the Rodríguez–Piazza–Romero–Moreno problem in the negative. There are two countably additive vector measures with **exactly the same range** in a real Banach space, both with perfect probability variations, such that exactly one has a Pettis derivative with respect to its variation. The variation measure algebras are both the Lebesgue measure algebra. The example uses no additional set-theoretic axioms.

## 1. A perfect extension with invisible countable fibres

Let \(T=(0,1)\) with completed Lebesgue probability \(m\), and let \(U\) be any uncountable set. For \(C\subseteq T\times U\), write \(C_t=\{u:(t,u)\in C\}\). Let \(\mathcal I\) be the sigma-ideal of all sets \(C\) whose sections \(C_t\) are at most countable for \(t\) outside a Lebesgue-null set. On \(T\times U\), let
\[
 \Sigma_1=\{A:\ A\mathbin{\triangle}(B\times U)\in\mathcal I
                  \text{ for some Lebesgue measurable }B\subseteq T\},
 \qquad
 \mu_1(A)=m(B).
 \tag{1}
\]
This is a complete probability space. In fact equality modulo \(\mathcal I\) is compatible with complements and countable unions; two representations \(B\) agree modulo \(m\)-null sets because \(U\) is uncountable. If the \(A\)'s are disjoint, the representative \(B\)'s have null pairwise overlaps, so (1) is countably additive. A set of \(\mu_1\)-measure zero belongs to \(\mathcal I\), every subset thereof still belongs, and conversely. The projection to \(T\) induces the isomorphism of the completed measure algebras.

The probability \(\mu_1\) is **perfect**. For a real \(\Sigma_1\)-measurable function \(F\), represent each rational cut \(\{F<q\}\) by a base cylinder as in (1). Their exceptional sets have union \(E\in\mathcal I\). Outside a null set \(N\subset T\), each \(E_t\) is countable; hence on \(\{t\}\times(U\setminus E_t)\) there are points, and \(F\) is constant there because all its rational cuts are fixed. Denote that value \(F_0(t)\), assigning any value on \(N\). The rational cuts also give measurability of \(F_0\), and \(F\) under \(\mu_1\) has the same law as \(F_0\) under \(m\). Crucially, \(F_0(T\setminus N)\subseteq F(T\times U)\) as an actual set of values. For each \(\epsilon>0\) there is a compact \(K\subset T\setminus N\) with \(m(K)>1-\epsilon\) on which \(F_0\) is continuous (ordinary Lusin on the Lebesgue interval). A countable union of these compact images \(F_0(K)\) is a Borel subset of \(F(T\times U)\) of full image measure, proving perfection. Equivalently, in the stronger cut definition, if \(H\subseteq\mathbb R\) and \(F^{-1}(H)\in\Sigma_1\), representing that cut gives \(F_0^{-1}(H)\) Lebesgue measurable up to a null set by the same surviving-fibre argument. A Borel subset of \(H\) of the same inverse-image measure follows by perfection of \(m\).

## 2. A Banach space with detectable diagonal jumps

Let \(D\) denote the bounded càdlàg functions on \([0,1]\) with the supremum norm; this is a Banach space by uniform preservation of right continuity and left limits. For \(t\in T\) write \(h_t(s)=\mathbf1_{\{s\ge t\}}\) and \(J_t h=h(t)-h(t-)\). Consider the two Banach spaces of coordinate arrays
\[
 W_1=\ell^1(T;c_0(U)),\qquad
 W_2=c_0(T;\ell^1(U)),\qquad
 W=W_1\cap W_2,\quad
 \|a\|_W=\max(\|a\|_{W_1},\|a\|_{W_2}).
 \tag{2}
\]
These are sums over possibly uncountable sets; \(c_0(T;V)\) means that for each positive threshold only finitely many coordinates have norm above it. The intersection is complete under the displayed norm, since both coordinates of a Cauchy sequence have limits with the same individual array entries. Put
\[
 X=\big\{(h,a)\in D\oplus_\infty W:
            J_t h=\textstyle\sum_{u\in U}a_{t,u}\ \text{for every }t\in T\big\}.
 \tag{3}
\]
For each \(t\) the sum is a bounded functional via \(W_2\), and \(J_t\) is bounded on \(D\). Thus \(X\) is closed. It contains \((H,0)\) for every continuous \(H\), and it contains \((h_t,e_{t,u})\) for every \((t,u)\), where \(e_{t,u}\) has just one nonzero array entry, equal to one.

Any \(L\in W^*\) is the sum, on \(W\), of the restrictions of \(L_1\in W_1^*\) and \(L_2\in W_2^*\): embed \(W\) as its diagonal in \(W_1\oplus_\infty W_2\) and apply Hahn–Banach. The usual coordinate duals, from finite-support testing and density, are
\[
 W_1^*=\ell^\infty(T;\ell^1(U)),\qquad
 W_2^*=\ell^1(T;\ell^\infty(U)).
\]
Consequently \(L_1(e_{t,u})\ne0\) for at most countably many \(u\) at each \(t\), and \(L_2(e_{t,u})\ne0\) only for countably many \(t\). Thus \((t,u)\mapsto e_{t,u}\) is scalarly measurable and scalarly zero almost everywhere for \(\mu_1\) (the exceptional null set may depend on \(L\)). This is not true after replacing \(u\) by a single choice \(s(t)\) on the Lebesgue interval. To see the obstruction, for each function \(s:T\to U\), with no measurability requirement, the fixed linear map
\[
 D_s:W\longrightarrow\ell^1(T),\qquad
 (D_s a)_r=a_{r,s(r)}
 \tag{4}
\]
is bounded by \(\|a\|_{W_1}\). The space \(\ell^1(T)\) has a **countable norming family** of bounded functionals: use signs equal to \(-1\) on a finite union of rational intervals and \(+1\) off it. These can match any prescribed signs on any finite subset of \(T\), and finite subsets capture arbitrarily nearly the full \(\ell^1\) norm. In particular a function into \(\ell^1(T)\) that is scalar-null for all bounded linear functionals is zero on a single full-measure set.

## 3. Identical vector ranges and opposite differentiability

For a Lebesgue measurable set \(B\subseteq T\), let \(\phi_B(s)=m(B\cap(0,s])\) for \(s\in[0,1]\). It is continuous and nondecreasing. Define the measures
\[
 \nu_2(B)=(\phi_B,0),\qquad
 \nu_1(A)=\nu_2(B) \quad
 \text{if }A\mathbin{\triangle}(B\times U)\in\mathcal I .
 \tag{5}
\]
They take values in \(X\); the second definition is independent of the representative and respects disjoint unions modulo null sets. Moreover \(\|(\phi_B,0)\|=m(B)\) (evaluate at \(1\)), so both measures are countably additive in norm and their variations are exactly \(m\) and \(\mu_1\), respectively. Equation (5) gives equality of their actual ranges in \(X\), not just their convex hulls or closures.

The map \(F_1(t,u)=(h_t,e_{t,u})\) is a bounded Pettis derivative of \(\nu_1\) with respect to \(\mu_1=|\nu_1|\). To verify the first coordinate, every \(\ell\in D^*\) yields a bounded-variation function \(t\mapsto\ell(h_t)\): for \(t_0<\cdots<t_m\), the \(h_{t_i}-h_{t_{i-1}}\) are minus indicators of disjoint half-open intervals, and one may multiply by their scalar evaluation signs before applying \(\ell\) to bound the sum of absolute increments by \(\|\ell\|\). This scalar function is Borel and continuous except at countably many points. With \(t_n=\lceil nt\rceil/n\) and \(h_1=\mathbf1_{\{1\}}\) permitted in \(D\), the finite-valued step functions \(h_{t_n}\) satisfy
\[
 \int_B h_{t_n}\,dm\ \longrightarrow\ \phi_B
 \quad\text{in the supremum norm}.
\]
Indeed, at any \(s\), the integrand \(1_{\{t_n\le s\}}\) differs from \(1_{\{t\le s\}}\) only in a base interval of length at most \(1/n\). For \(\ell\), evaluating these finite sums and using dominated convergence of \(\ell(h_{t_n})\to\ell(h_t)\) gives the desired scalar integral for \(h_t\). Under \(\mu_1\) on \(A\), this scalar integral is the same as under \(m\) on \(B\) from (1). The other coordinate of \(F_1\) is scalar-null by §2. Finally any functional on \(X\) extends by Hahn–Banach to \(D\oplus_\infty W\), where it is a sum of one functional of each type. This proves weak measurability and all scalar identifications with \(\nu_1(A)\), which is the definition of a Pettis derivative.

On the other hand, suppose that a Pettis derivative \(F_2(t)=(H(t),a(t))\in X\) exists for \(\nu_2\) with respect to \(m=|\nu_2|\). Testing (5) by evaluation of the first component at each point of a fixed countable dense set in \([0,1]\) including \(1\), uniqueness of scalar Radon–Nikodym derivatives gives \(H(t)(q)=h_t(q)\) for all these \(q\) on one \(m\)-full set. Right continuity and the endpoint evaluation then give \(H(t)=h_t\) there. Hence \(\sum_u a(t)_{t,u}=1\) there by (3). Choose \(s(t)\) with \(a(t)_{t,s(t)}\ne0\) on that set and define it arbitrarily on its complement. The coordinate projection \(X\to W\) composed with (4) sends every value of \(\nu_2\) to zero. Therefore \(D_s a(t)\) is scalar-null almost everywhere (test by any bounded functional on \(\ell^1(T)\) and use uniqueness of the scalar derivative). The countable norming family in §2 gives \(D_s a(t)=0\) on a single full set, contradicting its nonzero \(t\)-coordinate. This proves nonexistence.

## 4. Exact target and priority scope

José Rodríguez, [*Open problems in Banach spaces and measure theory* (2016), Problem 4.3, p. 12](https://arxiv.org/pdf/1607.07787#page=12), explicitly asks whether equal-range finite-variation vector measures have the same Pettis differentiability when both variations are perfect, attributing the question to Luis Rodríguez-Piazza and María del Carmen Romero-Moreno, [*Conical measures and properties of a vector measure determined by its range*](https://doi.org/10.4064/sm-125-3-255-270), Studia Math. **125** (1997), 255–270. The survey distinguishes the prior nonperfect example, based on [Fremlin–Talagrand (1979)](https://doi.org/10.1007/BF01214191), from the remaining perfect question. Their 2001 [*The bounded vector measure associated to a conical measure and Pettis differentiability*, Theorem 3.3](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/210D9648EEB08217FD6A290193C0F5FD/S1446788700002251a.pdf/div-class-title-the-bounded-vector-measure-associated-to-a-conical-measure-and-pettis-differentiability-div.pdf#page=24) characterizes when a conical measure has *some* Pettis-differentiable realization, not whether every realization with a given range is Pettis differentiable. The Bochner-derivability theorem for equal ranges is also distinct. A targeted search of follow-up vector-measure and Pettis-integration literature did not locate a counterexample with both variations perfect. The decisive point is precisely the perfect, measure-algebra-preserving fibre extension together with the linear diagonal detector.
