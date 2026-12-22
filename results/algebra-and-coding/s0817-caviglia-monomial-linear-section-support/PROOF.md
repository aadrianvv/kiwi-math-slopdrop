# Exact fixed-support growth for a linear section of a monomial ideal

**Theorem.** Fix \(m\ge2\). Among monomial ideals \(I\) in polynomial rings over any fixed field \(k\), and linear forms \(L\) supported on precisely \(m\) of the monomial-coordinate variables, the optimal order of \(\operatorname{reg}(S/(I,L))\) as a function of \(r=\operatorname{reg}(S/I)\) is
\[
                               \Theta_m(r^m).
\]
The constants can be taken independently of \(k\) and of the number of ambient variables. More precisely, if \(D\) is the largest degree in the support variables of any minimal generator of \(I\) (take \(D=0\) for \(I=0\)), then
\[
 \operatorname{reg}(S/(I,L))
 \le (2r+1)\binom{D+m-1}{m-1}+mD,\qquad D\le r+1.                       \tag{1}
\]
For every \(d,t\ge1\) our example has \(r=d+t-1\) and
\[
          \operatorname{reg}(S/(I,L))
                      \ \ge\ d+(t-1)\binom{d+m-1}{m-1}.                \tag{2}
\]
For \(m=1\) the section never increases regularity, and equality is achievable. No exact leading constant is asserted. The [two-term companion](caviglia-special-hyperplane-two-term-monomial-quadratic-order.md) has tighter explicit bounds for \(m=2\), including exact values on its lower examples.

[Caviglia's Problem 3.7 in Peeva–Stillman's author problem list](https://pi.math.cornell.edu/~irena/papers/finiteRes.pdf#page=4) asks about a polynomial bound for arbitrary special linear sections. [Nguyen, Remark 7.9](https://arxiv.org/pdf/1311.2572#page=22) already proves no function of the regularity works in general, via a nonmonomial example. The exact support bounds for squarefree and squarefree quadratic ideals are different regimes, recorded in the associated companions. Here the new scope is the fixed-support growth exponent for unrestricted monomial ideals, not a new negative answer to Caviglia. Targeted searches did not locate an earlier exact exponent.

## 1. Multigraded regularity tools

Write \(S=T[x_1,\ldots,x_m]\) with the \(x_i\) the supported variables, and scale them to take \(L=x_1+\cdots+x_m\). The rescaling does not change the monomial ideal. For an exponent \(\alpha\in\mathbb Z_{\ge0}^m\) let \(J_\alpha=(I:x^\alpha)\cap T\). The \(x\)-multidegree-\(\alpha\) slice of \(S/I\), with the other degrees unshifted, is \(T/J_\alpha\). In a minimal multigraded \(S\)-resolution a free shift \(S(-\gamma)\) becomes either \(T(-\gamma_T)\) if \(\gamma_x\le\alpha\) coordinatewise, or zero. The slice is exact and the discarded degree is nonnegative, so \(\operatorname{reg}_T(T/J_\alpha)\le r\). Consequently \(\operatorname{reg}_T J_\alpha\le r+1\) for nonzero \(J_\alpha\) (including \(J_\alpha=T\)). The same slice at degree zero in one variable proves the claimed \(m=1\) bound; adjoining a free variable before cutting attains it.

We also use the multidegreewise tensor: at a common multidegree take the tensor of the corresponding vector-space pieces over \(k\), and let each variable act simultaneously on all tensor factors. The degreewise tensor total complex of multigraded free resolutions is a free resolution of this tensor, by Künneth at each multidegree and the free-shift rule \(T(-a)\odot T(-b)=T(-\max(a,b))\) with componentwise maximum. Thus regularity is subadditive under this tensor. This is the least-common-multiple resolution construction, familiar for ordinary monomial sums/intersections (cf. [Herzog, 2005](https://arxiv.org/abs/math/0512021)).

## 2. Upper bound: only antichain many tests per type

Put \(Q=\{\alpha\ge0:|\alpha|\le D\}\) and \(A=k[x_1,\ldots,x_m]/(L)\), a polynomial ring. For a monomial \(z^\eta\) in the variables \(z\) of \(T\), define its type
\[
                      F(\eta)=\{\alpha\in Q:z^\eta\in J_\alpha\}.
\]
It is an upset of \(Q\) because \(J_\alpha\) increases coordinatewise. Since \(D\) bounds the support degrees of the minimal generators, the degree-\(\eta\) slice of the section in the outside variables is \(z^\eta A_F\), where \(F=F(\eta)\) and \(A_F=A/(\overline{x^\alpha}:\alpha\in F)\). Multiplication by an outside variable enlarges the type and acts on these pieces by the natural quotient map, and multiplication by \(A\) preserves the type.

Filter the section by submodules supported on \(\eta\) with \(|F(\eta)|\ge h\), for the integer values of \(h\) from zero through \(|Q|+1\). Each successive layer is the direct sum, over types \(F\) of the indicated size, of \(N_F\otimes_k A_F\), where \(N_F\) has one monomial basis vector at each outside degree of exact type \(F\), and multiplication that leaves the type is its usual monomial multiplication (multiplication exiting the type is zero). For the identification, an increased type of the same size must be identical, so the outside-variable multiplication within a fixed type acts only on its monomial basis factor.

Let \(P_F\) be the minimal elements of \(F\) and \(M_F\) the maximal elements of its complement in \(Q\). To have exact type \(F\) it is necessary and sufficient to belong to \(J_\alpha\) for \(\alpha\in P_F\) and to avoid \(J_\alpha\) for \(\alpha\in M_F\). Thus \(N_F\) is the multidegreewise tensor of those \(J_\alpha\) and \(T/J_\alpha\), respectively. Any antichain in \(Q\) injects into rank \(D\) by \(\alpha\mapsto\alpha+(D-|\alpha|)e_1\), since a collision would leave equal other coordinates and give comparable inputs. Consequently each of the two test sets has size at most \(w=\binom{D+m-1}{m-1}\). The tensor bound and the slices from §1 give \(\operatorname{reg}N_F\le (2r+1)w\).

To control the inside factor, set \(B=k[x_1,\ldots,x_m]/(x^\alpha:\alpha\in F)\), so \(A_F=B/(L)\). All nonmaximal associated primes of \(B\) are proper coordinate primes. The full-support \(L\) belongs to none of them, so its annihilator on \(B\) has finite length. In particular \(\operatorname{reg}(B/(L))\le\operatorname{reg}B\): quotient \(B\) first by its finite-length \(H^0_{\mathfrak m}(B)\), where the induced \(L\) is regular; the kernel of the resulting map on sections is a quotient of that finite-length module. The regular-section equality and the exact-sequence inequalities give the bound. The Taylor resolution of \(B\) uses only least common multiples with every exponent at most \(D\), so \(\operatorname{reg}B\le mD\). Zero factors cause no problem.

Over the disjoint variables of \(T\) and \(A\), tensoring minimal free resolutions adds regularities. Applying the middle-term regularity inequality through the filtration proves (1); \(D\le r+1\) follows from the generator shifts in the first syzygy module of \(S/I\).

## 3. Lower bound: a connected matroid forces a full-degree Betti number

For \(d,t\ge1\), set \(E=\{\alpha\in\mathbb Z_{\ge0}^m:|\alpha|=d\}\), \(N=|E|=\binom{d+m-1}{m-1}\), and take disjoint single outside variables \(u_\alpha\) with \(f_\alpha=u_\alpha^t\). Put
\[
            I=(x_1,\ldots,x_m)^{d+1}+(x^\alpha f_\alpha:\alpha\in E),
                      \qquad L=\sum_{i=1}^m x_i .
\]
In inside total degrees less than \(d\), \(S/I\) is a direct sum of shifted free outside modules. At degree \(d\), there is a direct sum of \(T/(f_\alpha)(-d)\), so the outside regularity is \(d+t-1\). This is also the ambient regularity: the inside variables are nilpotent, so all Čech localizations involving an inside variable vanish and the complexes for the two irrelevant ideals agree. The same applies after cutting.

After cutting, let \(V=A_d\), and \(g_\alpha=\overline{x^\alpha}\in V\). The top inside layer of the quotient, omitting its shift by \(d\), is
\[
                M=(V\otimes_k T)/\sum_{\alpha\in E} T f_\alpha g_\alpha .
\]
Consider first \(M_0=(V\otimes_k P)/\sum_\alpha P z_\alpha g_\alpha\) over \(P=k[z_\alpha:\alpha\in E]\). Its fine-squarefree multidegree \(F\subseteq E\) has dimension \(\dim(V/\operatorname{span}(g_\alpha:\alpha\in F))\). In the full multidegree \(\mathbf 1_E\), the \(i\)th Koszul chain group is the direct sum of these quotients over complements \(F\) of \(i\)-subsets. Thus its Euler characteristic is
\[
 \sum_{F\subseteq E}(-1)^{N-|F|}\bigl(\dim V-\operatorname{rk} F\bigr)
          =(-1)^N\chi_{\mathcal M}'(1),                                  \tag{3}
\]
where \(\mathcal M\) is the vector matroid of the \(g_\alpha\) (which span \(V\)) and \(\chi_{\mathcal M}(\lambda)=\sum_{F\subseteq E}(-1)^{|F|}\lambda^{\dim V-\operatorname{rk}F}\). This Euler characteristic is an integer computed from chain dimensions over \(k\), not an element of \(k\) that could vanish after reduction.

The labelled configuration is connected. The \(g_\alpha\) with \(\alpha_m=0\) are the monomial basis of \(A_d\). For any \(\alpha_m>0\),
\[
                     g_\alpha=-\sum_{j=1}^{m-1}g_{\alpha-e_m+e_j}.
\]
The right-side vectors are independent: they are the distinct linear variables of \(A\) multiplied by a common nonzero product of degree \(d-1\). Hence the displayed \(m\) labels form a circuit, including a parallel two-element circuit when \(m=2\). All degree-\(d\) monomials are connected by transferring one exponent between variables; two such monomials share a degree-\((d-1)\) factor and lie in the same one of the displayed circuits. For \(m=2\) there is just one basis monomial. Repeatedly decreasing \(\alpha_m\) connects every other label to a basis label. Since \(N\ge2\), [Crapo's connected-matroid beta-invariant theorem](https://doi.org/10.1016/S0021-9800(67)80051-6) now says \((-1)^{\dim V-1}\chi_{\mathcal M}'(1)>0\). By (3) at least one full-multidegree Koszul homology, hence a Betti number of \(M_0\), is nonzero at some \(i\le N\).

The substitution \(z_\alpha\mapsto u_\alpha^t\) makes \(T\) a free \(P\)-module (use the independent exponents \(0,\ldots,t-1\) in each \(u_\alpha\)). Extend a minimal multigraded free resolution of \(M_0\); it stays exact by freeness and minimal since all entries of positive degree still have positive degree. The full multidegree becomes outside degree \(Nt\), and adding back the inside shift \(d\) gives regularity at least \(d+Nt-i\ge d+N(t-1)\). This proves (2). For fixed \(m\), take \(t\sim r/m\) and \(d=r+1-t\sim (m-1)r/m\); the lower bound is of order \(r^m\) over every field, matching the exponent in (1).