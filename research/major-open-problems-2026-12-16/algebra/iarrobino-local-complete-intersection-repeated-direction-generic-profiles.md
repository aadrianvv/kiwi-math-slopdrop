# Repeated tangent directions: generic local section profiles with smooth branches

Research manuscript, 19 December 2026 UTC. This is a same-package extension of the [uniform ordinary tangent](iarrobino-local-complete-intersection-ordinary-tangent-hilbert-profiles.md) and [line-pair tangent](iarrobino-local-complete-intersection-reduced-conic-line-pair.md) classifications toward the [Iarrobino local complete-intersection question](https://doi.org/10.1090/MEMO/0514); see [Jelisiejew–Masuti–Rossi 2023, introduction](https://arxiv.org/pdf/2202.04021#page=2) for the scope of the classical question and their different \(h_2=3\) result. This extension allows nontransverse or repeated tangent directions but assumes the **actual analytic branches are smooth**, and asserts a **generic section profile** for independently variable leading branch units at sufficiently high prescribed orders. There is no claim about ramified branches, arbitrary section units, a doubled tangent conic, or the symmetric decomposition outside the uniform theorem.

**Setup.** Over an infinite split field, or after algebraic closure, let \(B=K[[x,y,t]]/(f,g)\) be a reduced one-dimensional complete intersection and suppose \(f^*\) is a reduced conic. Every branch is assumed smooth, and \(t\) is chosen nonzero on all its tangent directions. For a smooth conic take the line \(t=0\) transverse to it; for a pair of lines take \(t\) nonzero also at their crossing. The same formal splitting of the other two coordinates as in the [line-pair theorem](iarrobino-local-complete-intersection-reduced-conic-line-pair.md) puts \(f\) into \(xy-t^m\), \(m=2\) in the smooth-conic case, \(m\ge3\) or \(m=\infty\) in the line-pair case. For the smooth conic the initial quadratic is transformed to \(xy-t^2\) by choosing the two factors on \(t=0\), removing cross terms with \(t\) by shifts, and scaling a nonzero remaining coefficient. The higher shifts fix \(t\) and work in any characteristic under these split assumptions.

Write \(T=\bigoplus_s K[[t]]\) for the normalization, with \(N\) factors indexed by branches. The parameter \(t\) has order one on each smooth branch. We use \(\mathfrak m_B\) for the maximal ideal; it need not be the cut by minimum normalization order. For a subset \(J\) and \(q\ge0\), put
\[
           \tau_J(q)=\operatorname{length}_{K[[t]]}
                           \bigl(K[[t]]^J/\pi_J\mathfrak m_B^q\bigr).
\]
The following formulas for these colengths depend only on a finite set of branch contact data. The empty subset has colength zero.

**Finite \(m\).** On each branch let \(v_s=\operatorname{ord}_t x_s\in[1,m-1]\) and \(\alpha_s=x_s/t^{v_s}\), a unit. Put
\[
 \gamma_J=\sum_{\substack{s<s'\ \text{in }J\\v_s=v_{s'}}}
                        \operatorname{ord}_t(\alpha_s-\alpha_{s'}).
\]
Here the ordering of branch labels only avoids double counting. On a given \(J\) order the \(k=|J|\) values \(v_1\ge\cdots\ge v_k\). Then
\[
 \tau_J(q)=\gamma_J+\min_{0\le b<k}
       \sum_{a=1}^k\left[m(b+1-a)_++(q-|a-1-b|)_++v_a(a-1-b)\right].             \tag{1}
\]
For \(m=2\) this simplifies to \(\gamma_J+\sum_{a=1}^k\max(q,\lfloor a/2\rfloor)\).

**Infinite \(m\).** Separate the branches into those with \(x_s\ne0\), those with \(y_s\ne0\), and the possible single branch with \(x_s=y_s=0\). Within each nonzero group use the orders \(v_s\) of the nonzero coordinate and the unit quotients \(\alpha_s\), and again add the contact sum \(\gamma\) over pairs of equal \(v_s\) within each group. Compute the remaining exponent cost by the following finite choices. In either nonzero group of size \(k\), its cost using only positive powers is
\(\sum_{a=1}^k[v_a a+(q-a)_+]\) with \(v_a\) descending. Its cost using the common constant column is \(\sum_{a=1}^k[v_a(a-1)+(q-(a-1))_+]\). If the zero-coordinate branch is absent, minimize over no constant or a constant assigned to exactly one nonempty group. If it is present, assign the constant to that branch at cost \(q\), and use positive powers in both nonzero groups. Add the within-group \(\gamma\)'s in every case.

**Generic profile.** Fix any branch orders \(\nu_s\) high enough that \(t^{\min\nu_s}T\subset B\). Then all independent leading coefficients \(c_s\in K^\times\) are available for \(h_s=c_s t^{\nu_s}+O(t^{\nu_s+1})\). For a nonempty Zariski open set of these leading coefficients, independently of the higher coefficients,
\[
 \begin{split}
       L(q)&:=\operatorname{length}\bigl(B/(\mathfrak m_B^q+hB)\bigr)\\
            &=\min_{J\subseteq [N]}\left\{\sum_{s\in J}\nu_s+\tau_J(0)+
                                     \tau_{J^{\rm c}}(q)\right\}
                                         -\tau_{[N]}(0),\\
       H_{B/(h)}(q)&=L(q+1)-L(q).
 \end{split}                                                                    \tag{2}
\]
This handles repeated directions without replacing the intrinsic maximal-ideal filtration by minimum branch order. The contact sums of unit coordinates are used explicitly, unlike the ordinary transverse case.

## 1. Exact projected maximal-ideal colengths

For finite \(m\), each monomial \(t^a x^b y^c\) with \(a+b+c\ge q\) reduces by \(xy=t^m\). Cancelling \(r=\min(b,c)\) pairs raises the parameter exponent by \(mr\ge2r\). Thus as a \(K[[t]]\)-module \(\mathfrak m_B^q\) is generated by \(t^{(q-|\ell|)_+}\) times the pure \(x^\ell\) or \(y^{-\ell}\) monomial for each integer \(\ell\), including \(1\) at \(\ell=0\); these generators themselves come from monomials of total degree at least \(q\). Equivalently their evaluation columns are
\[
                    \bigl(t^{\,m(-\ell)_++(q-|\ell|)_+}x_s^\ell\bigr)_s .
\]
As in the transverse argument, formal sums are included because a submodule of the finite free normalization module over the complete DVR is finitely generated and closed. The branch series \(x_s\) are distinct: \(t,x_s\) determine \(y_s=t^m/x_s\), and equal series would give the same branch. Vandermonde implies full lattice rank. For \(m=\infty\) the same generation statement holds with the two sets of positive powers and the common constant, mixed monomials being zero; the group Vandermondes and the constant give full rank. Thus there is a conductor cutoff \(t^CT\subset B\), as used in (2).

Choose increasing distinct exponents for a minor on a subset \(J\). Expanding the determinant by equal-\(v_s\) row groups, the least basic valuation assigns the smallest exponents to the largest \(v_s\), with a unique division into exponent groups. Each group determinant, after removing exponent costs, is a Laurent alternating polynomial in the units, divisible by their ordinary Vandermonde: clear Laurent powers by multiplying rows by units, and each difference divides the polynomial because it vanishes when the two variables coincide. Therefore **every** term of the grouped expansion has in addition at least the same contact sum \(\gamma_J\), including terms from nonoptimal divisions. For each indexed exponent \(\ell\) and valuation \(v_a\) the basic cost is
\[
                  m(-\ell)_++(q-|\ell|)_++v_a\ell .
\]
On each side of zero this is nondecreasing away from zero, since the slope in absolute value is based on \(v_a\ge1\) or \(m-v_a\ge1\), less at most one from the correction. Closing a gap by shifting a whole prefix or suffix toward zero thus cannot increase the rearranged sum and does not change the index of any exponent. If all exponents lie to one side of zero, translate toward zero as well. A minimum is attained by consecutive \(-b,\ldots,k-1-b\) containing zero. Its minimizing block division now has a genuine Vandermonde in **each** group (times powers of units), so its order equals basic cost plus \(\gamma_J\), regardless of whether units share leading coefficients. All nonoptimal divisions have larger basic cost and at least the same contact contribution. This proves sharpness and hence (1) by Smith normal form.

For \(m=\infty\), columns of positive powers have support only in the appropriate nonzero group. The chosen numbers of columns either assign the common constant to just one group or to the zero-coordinate branch, or omit it, exactly as stated. In each resulting group the basic costs are nondecreasing for positive exponents, so the first consecutive exponents, with zero included if given the constant, are optimal. The same ordered-valuation group expansion and exact Vandermonde argument gives precisely the contact correction. This proves all asserted \(\tau_J(q)\).

## 2. Generic no-cancellation and the Hilbert function

Use a generator matrix in \(T\) for \(\mathfrak m_B^q+hB\), consisting of the two indicated families of columns for \(\mathfrak m_B^q\) and for \(B\) multiplied branchwise by \(h_s\). In any full-size minor, expand by the subset \(J\) of rows assigned to the \(hB\) columns. Its contribution has order at least \(\sum_{s\in J}\nu_s+\tau_J(0)+\tau_{J^{\rm c}}(q)\). Choose a minimizing \(J\) over all subsets, and choose the two column lists attaining the displayed projection colengths in that row partition. In this fixed full minor the corresponding leading coefficient at the minimizing order includes a nonzero multiple of \(\prod_{s\in J}c_s\). Every other row partition has a different squarefree monomial in the independent variables \(c_s\), so cannot identically cancel it. Terms of higher order in any \(h_s\) cannot enter that leading coefficient. Thus the valuation equals the minimum generically, and Smith normal form gives precisely that minimum as \(\operatorname{length}(T/(\mathfrak m_B^q+hB))\).

The finite generic conditions can be imposed simultaneously: if \(q\ge C+\max_s\nu_s\) then \(\mathfrak m_B^q\subset t^qT\subset hB\), so all quotients have stabilized. Subtracting \(\operatorname{length}(T/B)=\tau_{[N]}(0)\) proves the length formula and differencing proves the Hilbert formula. This proof neither assumes transversality for the tangent directions nor asserts that special cancellations in the \(c_s\) cannot occur.
