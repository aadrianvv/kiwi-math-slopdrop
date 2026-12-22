# Primitive monodromy from the maximal-prime overlap graph

Research draft, 18 December 2026. Same Saito package as the separate four-weight classification; this result has **arbitrarily many weights**. Independent checking pending.

## 1. Statement and scope

Let \(0<w_i=s_i/t_i<1/2\) be reduced fractions, \(d=\operatorname{lcm}_i t_i\), and suppose that the weight quotient \(\rho_{(\mathbf v;d)}\) is a polynomial, where \(v_i=dw_i\). This condition includes the weight systems of isolated quasihomogeneous singularities of multiplicity at least three. Write
\[
 D_{\mathbf w}=\prod_i(\Lambda_{t_i}/s_i-1)=\sum_m \nu(m)\Psi_m,
\]
using the Milnor–Orlik root divisors. For each prime \(p\mid d\) put \(S_p=\{i:v_p(t_i)=v_p(d)\}\), where \(v_p\) here denotes the prime-adic valuation. Delete duplicates and sets strictly containing another \(S_q\), retaining one prime label for each surviving set. Form their intersection graph: two vertices are adjacent if the corresponding sets intersect.

1. If \(d\) has at most two distinct prime divisors, then \(\nu(d)>0\).
2. More generally, suppose each index belongs to at most two surviving sets, and no connected component of the intersection graph contains both retained labels \(2,3\). Then \(\nu(d)>0\) except for the following explicit configuration. The component at label 2 is a star with a positive **even** number of leaves, no index private to the center, and, for each leaf, precisely one index \(i\) in its intersection with the center and precisely one index \(j\) private to that leaf. Their weights satisfy \(2w_i+w_j=1\) and \(t_i=2t_j\). In this configuration \(\nu(d)=0\) and \(\nu(d/2)>0\). In particular **all odd** \(d\) in this overlap scope have \(\nu(d)>0\), even if the intersection graph has cycles or high degree.

In statement 2 it suffices that there is a choice of labels meeting its premise. Any component containing both labels \(2,3\) but having only those two vertices can also be allowed, by the direct calculation in §3. The theorem concerns cases of Saito's primitive-or-half question, not the unrestricted conjecture. For genuine isolated singularities its conclusions are about actual monodromy eigenvalues; the argument needs only polynomiality and the displayed strict weight bound.

[Hertling–Zilke 2019, Conjecture 5.4 and Open Problem 5, pp. 470–472](https://link.springer.com/content/pdf/10.1007/s10801-018-0864-9.pdf#page=24) credit the question to [Saito 1988, (3.13) and (4.2)](https://doi.org/10.1016/0021-8693(88)90298-0). Their Lemma 3.12 gives the **order of the operator** for these strict weights, which does not imply that an individual eigenvalue realizes that order. Their Examples 5.5 already give the two-leaf exception for suitable two-variable factors. [Hertling–Mase 2022, Remarks 6.8 and 6.10](https://link.springer.com/article/10.1007/s10801-022-01138-x) clarify the multiplicity-three regime and leave the weak general conjecture open. Their Theorem 6.7 on excellent orders and integral monodromy addresses a different property. Focused searches for the two-prime assertion and for this maximal-prime overlap criterion did not find either result in these sources or subsequent work.

## 2. Exact prime-set expansion and activity bounds

Polynomiality implies, for every \(i\), that the denominator zero at a primitive \(v_i\)-th root is cancelled in the weight quotient. Hence \(a_iw_i+w_{\sigma(i)}=1\) for some index \(\sigma(i)\) and integer \(a_i\ge2\); here the strict weights force the lower bound, and \(v_i=1\) gives the same statement directly. In lowest terms
\[
 t_{\sigma(i)}=t_i/\gcd(t_i,a_i).
\]
In particular a maximal prime level can be lost by this arrow only at a prime dividing \(a_i\), and no level can be gained.

Put \(\mu=\prod_i(1-w_i)/w_i>0\) and \(r_i=w_i/(1-w_i)\in(0,1)\). Expanding the divisor product, the coefficient at each primitive \(d\)-th root is
\[
 \frac{\prod_i 1/w_i}{d}
 \sum_{K:\;S_p\not\subset K\ \forall p\mid d}\prod_{i\in K}(-w_i).
\]
Indeed the retained factors contribute their product masses divided by the lcm of their periods, and that lcm equals \(d\) exactly as indicated. Inclusion–exclusion, factoring \(\prod_i(1-w_i)\), gives
\[
 \nu(d)=\frac{\mu}{d}
    \sum_{T}(-1)^{|T|}\prod_{i\in\bigcup_{p\in T}S_p}(-r_i),                 \tag{1}
\]
where \(T\) ranges over the retained labels only. Duplicate and superset deletion is valid before inclusion–exclusion since avoiding all containments is unchanged.

For each nonempty membership profile \(J\) (the retained sets to which an index belongs), let \(g_J=\prod_{i:\,\mathrm{profile}(i)=J}(-r_i)\), with empty product one. For a nonempty profile class,
\[
 |g_J|\le\frac{1}{\min(J)-1}.                                               \tag{2}
\]
To see this, fix a permissible singleton arrow for each index. If an arrow from the class leaves it, it loses a prime \(p\in J\), so \(a_i\ge p\) and \(1/r_i=a_i/(1-w_{\sigma(i)})-1>a_i-1\). Otherwise there is a directed cycle in the class. On a cycle of length \(L\), the product of \(1/r_i\) is \(A=\prod a_i\), and iterating the affine relations shows each cycle denominator divides \(A-(-1)^L\). It is divisible by the product of the primes in \(J\). In particular \(A\ge\min(J)-1\). The other factors have magnitude \(<1\). For a two-label class \(\{3,q\}\) with \(q\ge5\) the bound \(1/2\) is strict: the exit bound is strict, and a cycle includes the product \(3q\) in its denominator.

## 3. The direct two-set calculation

If only one minimal set survives, (1) has factor \(1-\prod_{i\in S_p}(-r_i)>0\). For two sets with labels \(p,q\), let \(c\) be the signed product for their common class and \(x,y\) for their respective exclusive classes. The factor is
\[
 1-cx-cy+cxy=1-c+c(1-x)(1-y).                                               \tag{3}
\]
Both exclusive classes are nonempty by minimality, so \(|x|,|y|<1\); \(c=1\) is allowed for disjoint sets. If \(c\ge0\), (3) is positive. For \(c<0\) it is also positive whenever \(x\ge0\) or \(y\ge0\), since \((1-x)(1-y)<2\).

In the remaining case write \(C=|c|,X=|x|,Y=|y|\), and label things so \(q\) is odd. If \(C\le1/2\), (2) gives \(Y\le1/2\), so \(C(X+Y+XY)<1\). If \(C>1/2\), (2) forces \(p=2\), and every index in the common class has \(w_i>1/3\). Its singleton arrow has \(a_i=2\) and goes to a weight below \(1/3\), so it cannot stay in that class. It loses the maximal \(2\) level and lands in the exclusive \(q\) class. For this pair \(r_i r_{\sigma(i)}=(1-r_i)/2\), so \(CY\le(1-C)/2\). Since \(X<1\), again \(CX+CY(1+X)<1\). This proves (3) is positive.

## 4. An unrestricted-graph partition calculation for pair profiles

Under the pair-membership hypothesis, the sum in (1) factors over connected components. On one component graph \(H\), with private-class activities \(a_v=g_{\{v\}}\) and overlap activities \(b_{uv}=g_{\{u,v\}}\), the factor is
\[
 Z(H)=\sum_{T\subseteq V(H)}
         \prod_{i\in T}(-a_i)
         \prod_{\{i,j\}\in E(H):\,\{i,j\}\cap T\ne\varnothing} b_{ij}.         \tag{4}
\]
An empty private class has \(a_i=1\); every edge has a nonempty overlap class. All numerical activities in this proof are real.

Here are two elementary bounds used with (4). If \(|b_{ij}|\le1/4\), \(|a_i|\le1\), then \(Z>0\) provided no isolated vertex has \(a_i=1\). For the moment assume \(|a_i|<1\). The ratio \(R_i\) of the terms with \(i\) selected to those with \(i\) unselected satisfies
\[
 |R_i|\le |a_i|(2/3)^{\deg(i)}.
\]
Also, if each \(a_i\ge-1/2\), \(R_i\le1/2\) and for nonisolated \(i\), \(|R_i|\le|a_i|(3/7)^{\deg(i)}\). To prove the bounds by induction, delete \(i\). Its unselected contribution is \(Z(H-i,\widehat a)\), where neighboring activities are clipped to \(\widehat a_j=a_j b_{ij}\); its selected contribution is \(-a_i(\prod_{j}b_{ij}) Z(H-i,a)\). In the ratio of the two induced partition functions, restore one neighboring activity at a time. The factor, including its \(b=b_{ij}\), is
\[
 b\,\frac{1+R_j}{1+bR_j},
\]
where \(R_j\) is the induction ratio at the restored activity with the other current clips. With \(-1<R_j<1\) its absolute value is at most \(2/3\). For the second bound, clips preserve \(a_j\ge-1/2\); if \(-1<R_j\le1/2\) the factor is at most \(3/7\). An isolated vertex starts the induction with \(R_i=-a_i\), so the second upper bound holds there too. In either induction, \(1+R_i>0\), proving positivity. To include \(a_i=\pm1\) take a limit through \((1-\epsilon)a_i\). For a nonisolated \(i\), the unselected factor remains strictly positive by induction: any newly isolated neighbor in \(H-i\) has clipped magnitude at most \(1/4\), while isolated vertices already present satisfy the premise. The strict ratio bound for a nonisolated \(i\) then gives positivity at the limit.

For a component with no label \(2\) or \(3\), (2) puts the edge magnitudes at most \(1/4\), and any isolated vertex has a nonempty private class. Thus the factor is positive. For a component containing \(3\) but not \(2\), use \(i=3\) as the initial deletion (the isolated case is immediate). Its incident edges have \(|b|<1/2\) by (2). On deletion all edges have magnitudes at most \(1/4\), and every original or clipped activity is at least \(-1/2\). The second ratio bound gives
\[
 |b|\frac{1+R_j}{1+bR_j}\le\frac{(3/2)|b|}{1-|b|/2}<1
\]
at each restoring step, using a limit if needed. Its unselected factor is positive because newly isolated vertices have clipped activities of magnitude \(<1/2\). Hence the 3-component is positive.

## 5. The 2-component and its equality case

Assume the component containing \(2\) does not contain \(3\), and remove the vertex \(2\). All edges of the remaining graph are ordinary, so the first bound of §4 applies. For a neighboring vertex \(j\), let \(b=b_{2j}\). If \(|b|\le1/4\), its restoring factor has magnitude at most \(2/3\). If \(B=|b|>1/4\), not every singleton arrow from the overlap class can remain in it: a cycle would have \(A-(-1)^L\) divisible by \(j\ge5\), giving \(A\ge4\). And an exit cannot lose \(j\), which would force \(a_i\ge5\) and \(1/r_i>4\). Thus some index \(i\) in the overlap exits to an index \(k\) in the private class of \(j\), losing \(2\). For its exponent \(a\ge2\),
\[
 B|a_j|\le r_i r_k=\frac{1-(a-1)r_i}{a}
                  \le\frac{1-(a-1)B}{a}\le\frac{1-B}{2}.
\]
Consequently \(B|R_j|\le(1-B)/2\) by §4, and the restoring factor has magnitude at most
\[
 \frac{B+B|R_j|}{1-B|R_j|}\le 1.
\]
For equality the ordinary degree of \(j\) after deleting 2 must be zero; the overlap and private class must be singletons, \(a=2\), and \(t_i=2t_k\) because this arrow loses \(2\). Conversely such a leaf has \(b=-r_i,a_j=-r_k\), \(R_j=r_k\) and its restoring factor is \(-1\) exactly. The unselected partition function is positive as before (clipped degrees newly isolated have \(|b|<1\)). Thus its factor can vanish only if the center has \(a_2=1\), each restoring factor is \(-1\), and there are an even number. These are precisely the asserted stars. A one-vertex component cannot vanish as its private class is nonempty.

When this star occurs, remove the high-\(2\) indices \(S_2\) and write \(D_J\) for the product of the remaining factors. For each leaf \(j\), its original set becomes the singleton \(k_j\), and \(v_2(t_{k_j})=v_2(d)-1\). Every original odd-prime set contains a surviving minimal set. If it contains one other than \(S_2\), the corresponding residual subset after removal is either such a singleton or a minimal set of a disjoint component. If it contains \(S_2\), then it contains every \(k_j\) as well: replacing \(t_i\) by \(t_i/2\) retains all its odd-prime levels. Therefore all the original odd maximal levels, and the lower \(2\) level if positive, remain available. The minimal constraints for order \(d/2\) in \(D_J\) are exactly the leaf singletons and the other components' original minimal sets. Its coefficient there is positive by (1), the singleton factors \(1+r_{k_j}>0\), and §4.

Finally split the cyclic group of order \(d\) into its \(2\)-primary and odd parts, and write \(E\) for the uniform idempotent of its \(2\)-primary factor. The product of all factors indexed by \(S_2\) is the sum of an expression divisible by \(E\) and \((-1)^{|S_2|}(1-E)\). After multiplication by \(D_J\), every \(E\)-multiple has identical coefficients at two root elements with the same odd component and respective \(2\) orders \(2^{v_2(d)}\), \(2^{v_2(d)-1}\). The remaining signed \(D_J\) vanishes at the former and has the positive coefficient just computed at the latter, and \(|S_2|\) is even. Since \(\nu(d)=0\), this proves \(\nu(d/2)>0\).
