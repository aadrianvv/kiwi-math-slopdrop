# A context-free additive 2-basis with no substantial automatic subset in any base

**Scoped result.** For every integer base k≥2 the explicit context-free digit set below is an asymptotic basis of order two. Every automatic subset, in any integer base, has polylogarithmic counting and hence is not an asymptotic basis of any fixed finite order.

The general context-free representation-spike theorem is not claimed new: Cinna Davis's Solved Conjectures release of 15 December 2026 already proves the stronger multiple-context-free theorem (https://itsdavis.com/solved-conjectures/history/ and https://itsdavis.com/solved-conjectures/results/erdos-turan-additive-basis/). The contribution here is only the explicit witness separating automatic and context-free bases.

## 1. A context-free 2-basis with no substantial regular subset in its given base

For \(m\ge1\) define
\[
 H_m=\{ak^m:k^{m-1}\le a<k^{m+2}\},\qquad
 L_m=\{k^{2m-1}+b:0\le b<k^m\},\qquad
 A_*=\bigcup_{m\ge1}(H_m\cup L_m).
\]
For \(k^{2m}\le n<k^{2m+2}\) write \(n=qk^m+b\), \(0\le b<k^m\). Then \(n=(q-k^{m-1})k^m+(k^{2m-1}+b)\). Since \(q\ge k^m\) and \(k\ge2\), the first term is in \(H_m\), the second in \(L_m\). This gives every \(n\ge k^2\).

The \(H\) words have a nonzero-leading block of length \(m+j\), \(j\in\{0,1,2\}\), followed by \(m\) zeros. Use \(B\to\epsilon\mid aB0\) for arbitrary digit \(a\), and \(S_H\to c v B0\) with \(c\ne0\) and \(v\) any digit word of one of the three lengths \(j\). The \(L\) words are \(10^{m-1}w\), \(|w|=m\); use \(S_L\to1C,\ C\to a\mid0Ca\). The union is context-free.

An \(H\) word of length \(l\) has a trailing zero run of at least \(l/2-1\), and an \(L\) word has a zero run of at least \(l/2-1\) immediately after its leading 1. No DFA for a canonical regular sublanguage can have a productive loop with a nonzero digit: repeat it to obtain arbitrarily long accepted words \(\alpha u^j\beta\) with both zero runs bounded (the loop has a nonzero digit each time). Thus every accepting path has a bounded number of nonzero digits: repeated states after two distinct nonzero steps would exhibit such a loop. Each regular sublanguage therefore has polynomial word growth, so no \(k\)-automatic subset of \(A_*\) is a finite-order asymptotic basis. This is not just an automatic basis with additional context-free elements.

## 2. Optional strengthening: no automatic asymptotic subbasis in any base

If \(\ell\) and \(k\) are multiplicatively dependent, ordinary block grouping carries \(\ell\)-automatic sets to \(k\)-automatic sets: pass through the common power \(\ell^s=k^t\), padding once at the beginning when grouping, and remove leading padding after expanding. These are finite-state operations. Thus §1 suffices.

For independent bases, suppose \(R\subseteq A_*\) is \(\ell\)-automatic but not of polylogarithmic counting. Its regular, canonical word language is unbounded. Apply the Ginsburg–Spanier commutative-side criterion (1964, Theorem 5.1) to a trimmed right-linear grammar from its DFA (so the right sides of returns are empty), and compose the noncommuting returns in opposite orders. This gives distinct nonempty equal-length loops \(u,v\) at one state with \(\alpha u^n\beta,\alpha v^n\beta\) all accepted. Set \(\lambda=\ell^{|u|}=\ell^{|v|}\). For a loop \(w\in\{u,v\}\) the values have the form \(x_n=C\lambda^n+D_0\), where \(C>0\) and
\[
 D_0=[\beta]_\ell-\ell^{|\beta|}[w]_\ell/(\lambda-1).
\]
The two possible \(D_0\)'s differ, so choose \(D_0\ne0\). Fix a prime \(p\mid k\). If \(p\mid\lambda\), the finite \(p\)-adic valuation of \(D_0\) is eventually the valuation of \(x_n\). If \(p\nmid\lambda\), write \(x_n=(a\lambda^n+b)/(\lambda-1)\) with integers \(a,b\). Choose \(n_0\) with \(x_{n_0}>0\), set \(s_0=v_p(a\lambda^{n_0}+b)\), and take a positive multiplicative period of \(\lambda\) modulo \(p^{s_0+1}\). This keeps \(v_p(x_n)\) fixed on the infinite arithmetic progression \(n=n_0+jT\). In the first case take \(T=1\) and start sufficiently late.

On this progression all sufficiently large \(x_n\) lie outside \(\bigcup H_m\): membership in \(H_m\) forces \(v_p(x_n)\ge m v_p(k)\) and \(x_n<k^{2m+2}\). Hence they are in \(\bigcup L_m\). But \(x\in L_m\) means \(x=k^{2m-1}+O(k^m)\), so \(\log_k x\) is within \(o(1)\) of an odd integer as \(x\to\infty\). The differences of \(\log_k x_n\) between successive members of the progression therefore approach the even integers. They converge to \(T\log_k\lambda\), which must be an even integer since \(2\mathbb Z\) is closed. This contradicts multiplicative independence. Thus every automatic subset of \(A_*\), in every base, is of polylogarithmic counting. In particular no automatic subclass result already settles this witness.


## References

Ginsburg and Spanier, *Bounded ALGOL-like languages*, Trans. AMS 113 (1964), 333–368, https://doi.org/10.1090/S0002-9947-1964-0181500-1, Theorem 5.1. Bell–Hare–Shallit, *When is an automatic set an additive basis?*, https://arxiv.org/abs/1710.08353. No claim is made here concerning the full Erdős–Turán conjecture.

## Related reviewed companions

[erdos-turan-digit-hereditary-all-orders](supporting/erdos-turan-digit-hereditary-all-orders.md), [erdos-turan-digit-hereditary](supporting/erdos-turan-digit-hereditary.md), [erdos-turan-synchronized-views](supporting/erdos-turan-synchronized-views.md). The broader MCFG result is prior; the narrowed no-context-free-subbasis witness is distinct.
