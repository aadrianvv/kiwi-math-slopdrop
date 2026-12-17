# A bilateral growth theorem for Ruzsa's congruence-preserving sequences

Research candidate, 17 December 2026. The proof and its scope have passed an independent adversarial check. Priority remains provisional. This statement concerns sequences already defined on all of \(\mathbb Z\); it does not resolve Ruzsa's one-sided conjecture.

Write \(a=(a_j)_{j\in\mathbb Z}\) for an integer-valued **primary** congruence-preserving sequence, meaning
\[
 a_{j+p}\equiv a_j\pmod p\qquad (j\in\mathbb Z,\ p\text{ prime}).
\]
Call the sequence fully congruence preserving if the same holds with each positive integer in place of \(p\).

**Theorem.** Suppose \(|a_j|\le C\alpha^j\) for \(j\ge0\), and \(|a_{-j}|\le C\beta^j\) for \(j\ge0\), where \(\alpha,\beta\ge1\). If there is a real \(0<\lambda<1\) such that
\[
       (1+\alpha)\alpha^{-\lambda}<e,\qquad
       (1+\beta^{-1})\beta^\lambda<e,                              \tag{1}
\]
then \(a_j=P(j)\) on all of \(\mathbb Z\) for a polynomial \(P\in\mathbb Q[X]\). In particular it is sufficient that
\[
 \limsup_{|j|\to\infty}|a_j|^{1/|j|}
       <\left(\frac{e+\sqrt{e^2-4}}2\right)^2
       = 5.19662345\ldots .                                        \tag{2}
\]
There are nonpolynomial **fully** congruence-preserving bilateral sequences with \(\limsup_{|j|\to\infty}|a_j|^{1/|j|}\le e^2\); thus (2) is not asserted to be the sharp bilateral threshold.

## 1. Centered differences prove polynomiality

Let \(\mathcal S\) be the forward shift, and \(\Delta=\mathcal S-1\). Modulo any prime \(p\), \(\Delta^p=\mathcal S^p-1\) and hence \(\Delta^p a=0\). Therefore for every \(n\ge1\), every \(\Delta^n a_j\) is divisible by
\[
                P_n=\prod_{p\le n}p=\exp\bigl(n+o(n)\bigr),
\]
using the prime number theorem in its Chebyshev theta-function form. This argument uses primes only, at all integer starting locations. Let \(r_n=\lfloor\lambda n\rfloor\). For any integer \(m\), \(|a_m|\le C(\alpha^m+\beta^{-m})\) by the two separate bounds. The binomial sum gives
\[
 |\Delta^n a_{-r_n}|
   \le C\bigl(\alpha^{-r_n}(1+\alpha)^n+\beta^{r_n}(1+\beta^{-1})^n\bigr)
   \le C'\gamma^n,\qquad \gamma<e
\]
by (1), with the floor rounding absorbed in \(C'\). For all sufficiently large \(n\) this is strictly less than \(P_n\), so the centered top difference vanishes.

Let \(Q_n\) interpolate the values on the \(n+1\) consecutive integers \(I_n=[-r_n,n-r_n]\cap\mathbb Z\). Its \(X^n\) coefficient is \(\Delta^n a_{-r_n}/n!\); for all large \(n\), \(\deg Q_n\le n-1\). Because \(r_{n+1}-r_n\) is \(0\) or \(1\), the sets \(I_n\) are nested, adding one endpoint at each step. For large \(n\) the polynomials \(Q_{n+1}\) and \(Q_n\) both have degree at most \(n\) and agree on the \(n+1\) points of \(I_n\), so they coincide. Since both endpoints go to their respective infinities, this polynomial gives all the values. Its coefficients are rational by rational interpolation, and integer-valued on \(\mathbb Z\) (not necessarily in \(\mathbb Z[X]\)).

For (2), take \(\lambda=1/2\) and \(\alpha=\beta=\theta\ge1\) slightly larger than the limsup. Then both bases in (1) are \(\sqrt\theta+1/\sqrt\theta\). The function \(u+1/u\) increases for \(u\ge1\), and the root exceeding \(1\) of \(u+1/u=e\) is precisely \((e+\sqrt{e^2-4})/2\).

## 2. A bilateral upper obstruction at \(e^2\)

Enumerate \(0,1,-1,2,-2,\ldots\), so at the step of index \(n\ge1\) the new point \(m\) lies at one end of the prior consecutive interval, and its distances to the \(n\) old points run over \(1,\ldots,n\). Require \(a_m\equiv a_j\bmod |m-j|\) for all assigned \(j\). The system is compatible: the gcd of any two moduli divides the difference of the corresponding assigned indices, so the imposed residues agree modulo that gcd. It is consequently one residue class modulo \(L_n=\operatorname{lcm}(1,\ldots,n)\). Choose one of its two distinct representatives in \([-L_n,L_n]\) that differs from the value at \(m\) of the old interpolation polynomial. This is possible even if that polynomial's value is an integer. The newly enlarged interpolation polynomial has degree exactly \(n\), so no fixed polynomial gives the full sequence. All congruences hold by construction, while \(\log L_n=n+o(n)\) by the prime number theorem (including prime powers) and \(|m|=n/2+O(1)\).

This is the centered analogue of Hall's classical one-sided CRT construction, not a new one-sided counterexample.

## 3. Exact relation to the one-sided question and priority

Ruzsa's 1971 conjecture assumes values only for \(j\ge0\) and positive-side exponential rate \(<e\). Hall's 1971 paper explicitly defines his sequences on the nonnegative integers. The modern paper [Delaygue, arXiv:2502.13068v2, Introduction](https://arxiv.org/abs/2502.13068) locates the conjecture and prior positive-side bounds, and attributes to Perelli–Zannier the theorem that a primary one-sided sequence of rate \(<e\) is P-recursive. Delaygue's theorem about at most two singular directions is a different one-sided hypothesis. [Delaygue–Rivoal, arXiv:2102.01534](https://arxiv.org/abs/2102.01534) discusses the primorial/LCM divisors of Newton coefficients and the one-sided Hall construction. The elementary shift proof here does not require the full Newton characterization. [Kowalski's 2023 lecture notes, §§1–2](https://people.math.ethz.ch/~kowalski/lectures/new-york-december-2023.pdf) use bilateral language for the definition, but do not give the centered two-sided growth threshold. The cited works and exact targeted searches did not locate the bilateral threshold (2); priority remains provisional.

Given a one-sided sequence satisfying full congruence preservation, its residues at a negative argument are compatible in the profinite integers, but need not be the residues of any ordinary integer. For example, at the one-sided induction \(n=0,1,\ldots\), impose the usual CRT conditions from prior indices; at \(n=p-1\) for each prime \(p\), impose in addition one residue mod \(p\) inconsistent with a distinct integer candidate for \(a_{-1}\), enumerating all integer candidates across the primes. The extra modulus is coprime to \(L_n\). Taking a minimal-magnitude representative at every stage produces a fully congruence-preserving one-sided sequence of rate at most \(e\) with no integer-valued bilateral congruence-preserving extension. This example does not have a proved strict sub-\(e\) rate.

One exact conditional bridge illustrates the separate difficulty. Suppose a **fully** congruence-preserving one-sided sequence obeys a nontrivial recurrence \(\sum_{i=0}^d P_i(n)a_{n+i}=0\) with \(P_i\in\mathbb Z[X]\), for all sufficiently large \(n\), with \(P_0(-r)\ne0\) for every \(r\ge1\). Its rational backward recurrence then automatically yields an integer-valued, fully congruence-preserving extension. To see the induction, at the step \(-r\) substitute \(n=p^k-r\) with \(k\) large in the original recurrence. By the induction hypothesis of full congruence preservation on the entire current tail, including its nonnegative part, the future terms equal the extended values at \(-r+i\) modulo \(p^k\). Thus \(P_0(-r)a_{p^k-r}\) approaches the integer \(-\sum_{i\ge1}P_i(-r)a_{-r+i}\) in \(\mathbb Z_p\). Its divisibility by \(P_0(-r)\) holds \(p\)-adically for every \(p\), so the rational backward value is an integer; and the residues of \(a_{p^k-r}\) stabilize to this integer modulo every fixed \(p^s\). This proves all congruences between the new point and old points, since the nonnegative approximants \(p^k-r\) are congruent to \(-r\) modulo \(p^s\) and the old values already agree with their nonnegative residue representatives. It gives no general method of removing negative-integer recurrence zeros, and no backward growth bound to invoke (1). In particular neither this bridge nor the bilateral theorem is a one-sided resolution.
