# Positive spurious parameter degrees for irreducible reflection groups

**Theorem.** In the standard irreducible representation of \(S_n\) for every \(n\ge12\), and in the reflection representation of \(B_n\) for every \(n\ge6\), there is a positive degree multiset \(D\) of size equal to the rank such that
\[
H_{\mathbb C[V]^G}(t)\prod_{d\in D}(1-t^d)
\]
is a polynomial with coefficients in \(\{0,1\}\) and constant term \(1\), but \(\mathbb C[V]^G\) has no homogeneous system of parameters of degrees \(D\). The same construction applies to the irreducible natural representation of \(G(p,1,n)\) for \(p\ge2,\ n\ge6\).

This strengthens the irreducible \(E_6\) example from the same package: the invariant rings here are themselves polynomial. It addresses the arbitrary-refactorization condition in [Mallows–Sloane 1973, §2, printed p.436 and their discussion on p.437](https://doi.org/10.1017/S0305004100077161) ([full paper](https://www.academia.edu/51797183/On_the_invariants_of_a_linear_group_of_order_336)). Their formulation allows repeated degrees: it is a list \(d_1,\ldots,d_n\) of degrees of algebraically independent homogeneous invariants, not a set of distinct numbers. The canonical Chevalley presentation, with numerator one and actual generator degrees, still works, as does the exact-universal-denominator statement for reflection groups in [Zhang–Nan–Ma (2024), §1](https://doi.org/10.1515/math-2024-0001). In our examples only an alternative, strictly larger denominator is spurious.

The earlier unrestricted counterexample is [Stanley 1978, Example 3.8](https://math.mit.edu/~rstan/pubs/pubfiles/30.pdf#page=9), a reducible diagonal group whose invariant ring is not polynomial. [Thiéry, §4](https://arxiv.org/pdf/0812.3082#page=6) explicitly singles out irreducibility and cites [Dixmier 1991, p.5](https://doi.org/10.1007/BFb0083500); our \(S_n\) examples are inside the symmetric-group setting. There are antecedents to the necessary coordinate-support test: the general codimension criterion discussed in [Brouwer–Draisma–Popoviciu, p.958](https://pure.tue.nl/ws/portalfiles/portal/17749340/Degrees2015.pdf#page=7), and regular-sequence semigroup criteria as cited in [Yang–Zhong, §2](https://arxiv.org/pdf/2611.38489#page=3). For instance [Faugère–Safey El Din–Verron, p.14](https://thibautverron.github.io/doc/2015-JSC.pdf#page=14) give a weighted-polynomial nonrealizability example for weights \((3,5,11)\) and degrees \((165,19,19)\); they state polynomiality, and their displayed quotient in fact has no negative coefficients (expanding the three geometric factors through its degree 184 confirms this). Thus positivity can already fail as a realization test for arbitrary weighted polynomial rings, and our extra scope is the specific invariant rings of irreducible reflection groups, with a uniform two-generator mechanism and \(0\)–\(1\) numerators. 

There is an exact small positivity antecedent: [Galetto–Geramita–Wehlau, “Degrees of regular sequences with a symmetric group action,” 2016 preprint, Remark 7 p.5](https://arxiv.org/pdf/1610.06610#page=5) give weights \((1,2,3,4)\) and nonregular degrees \((2,2,5,12)\), with a nonnegative formal numerator (two coefficients are \(2\)). Killing the generators of degrees \(1,2\) leaves the same coordinate obstruction: only degree \(12\) lies in \(\langle3,4\rangle\) among the four proposed degrees. Regrading by \(p\) gives an immediate irreducible \(G(p,1,4)\) example, including \(B_4\); retaining the extra generator degree \(5p\) gives the same for rank five. Similarly, scaling their example by \(2\) and retaining all the other generator degrees of the standard \(S_n\) ring gives examples for \(8\le n\le11\): the first other weight in \(\langle6,8\rangle\) is \(12\). Those are consequences of their example, not new closures. Our added result is the uniform high-rank mechanism and stronger \(0\)–\(1\) numerators, not the first reflection-group counterexample. Focused searches did not locate an earlier equivalent of these uniform high-rank statements.

## 1. A two-generator mechanism

Let \(A\) be a positively weighted polynomial ring. Assume that three of its generator weights are \(s,a,c\), where \(a=g u,\ c=g v\), \(u,v\ge2\) are coprime and \(g\) is a proper multiple of \(s\). Suppose no **unreplaced** generator weight belongs to the additive semigroup \(\Gamma=\langle a,c\rangle\). Replace \(s,a,c\) in the weight multiset by
\[
g,\quad \delta,\quad \ell=g u v,
\]
where \(\delta\) is a sufficiently large multiple of \(s\) not divisible by \(g\). Dividing the product of the proposed parameter factors by that for the true generator weights gives
\[
\frac{(1-t^g)(1-t^\delta)(1-t^\ell)}
     {(1-t^s)(1-t^a)(1-t^c)}
=(1-t^\delta)\left(\sum_{j=0}^{g/s-1}t^{s j}\right)
                \left(\sum_{b\in\Gamma}t^b\right).
\tag{1}
\]
The semigroup series identity follows by choosing the coefficient of \(c\) in \(\{0,\ldots,u-1\}\): subtracting \(u\) copies of \(c\) adds \(v\) copies of \(a\), and the resulting representation is unique by coprimality. The product after \(1-t^\delta\) in (1) has \(0\)–\(1\) coefficients because the first factor separates the multiples of \(s\) modulo \(g\). It is supported on multiples of \(s\) and equals \(1\) at every sufficiently large such exponent, since \(\langle u,v\rangle\) is cofinite. Choose \(\delta\) at least that threshold. Subtracting its \(\delta\)-translate then leaves a finite polynomial with \(0\)–\(1\) coefficients and constant term one.

But on the coordinate quotient retaining only the two variables of weights \(a,c\), neither \(g\) (too small), \(\delta\) (wrong residue), nor any unreplaced degree can have nonzero image. Only the slot of degree \(\ell\) can survive. If \(A\) were finite over the proposed parameter algebra, this quotient polynomial ring in two variables would be finite over the algebra generated by those images, of dimension at most one. This is impossible by dimension preservation under integral extensions.

## 2. The reflection-group examples

**Type \(A\).** On the sum-zero subspace of \(\mathbb C^n\) the standard representation of \(S_n\) is irreducible, and its invariant ring is a polynomial ring on the elementary symmetric polynomials of degrees \(2,\ldots,n\). Indeed the ambient symmetric polynomial ring is free polynomial on degrees \(1,\ldots,n\), and restriction modulo the invariant linear sum commutes with taking invariants by averaging over \(S_n\). For \(m=\lfloor n/4\rfloor\ge3\), take \(s=2,\ g=4,\ u=m-1,\ v=m\). Both \(a=4(m-1)\) and \(c=4m\) lie above \(n/2\), so the only positive semigroup elements at most \(n\) are \(a,c\), both replaced. We can choose 
\[
\delta=4(m-1)(m-2)+2,\qquad \ell=4m(m-1).
\]
Every integer \(j\ge(m-1)(m-2)\) belongs to \(\langle m-1,m\rangle\), since \(j=q(m-1)+r=(q-r)(m-1)+rm\) with \(0\le r\le m-2\) and \(q\ge m-2\). The unshifted product in (1) thus contains every even exponent from \(\delta\) onward, as needed. This proves the assertion for every \(n\ge12\).

**Type \(B\) and \(G(p,1,n)\).** The independent coordinate \(p\)-th root scalars force exponents divisible by \(p\), and then coordinate permutations give the polynomial ring on elementary symmetric functions of the \(p\)-th powers. Its degrees are \(p,2p,\ldots,np\), and the representation is irreducible since the diagonal subgroup has distinct coordinate characters and permutations act transitively on those coordinates. For \(B_n\) take \(p=2\). Divide all degrees by \(p\); this regrading is harmless. Set \(k=\lfloor n/2\rfloor\ge3\), and use \(s=1,\ g=2,\ u=k-1,\ v=k\). Again \(a=2(k-1)\) and \(c=2k\) are both above \(n/2\). A valid shift is \(\delta=2(k-1)(k-2)+1\) by the same division argument, and \(\ell=2k(k-1)\). Multiply the proposed degrees back by \(p\).

In particular for \(B_6\) the proposed degree multiset is \((4,4,6,10,10,24)\), instead of the actual generator degrees \((2,4,6,8,10,12)\). With \(z=t^2\), the formal numerator is
\[
\frac{(1-z^2)(1-z^5)(1-z^{12})}{(1-z)(1-z^4)(1-z^6)}
  =1+z+z^4+z^7+z^8 .
\]
On the quotient in which only weights \(8\) and \(12\) remain, every proposed degree except \(24\) has zero homogeneous component. This small example exhibits the entire obstruction.
