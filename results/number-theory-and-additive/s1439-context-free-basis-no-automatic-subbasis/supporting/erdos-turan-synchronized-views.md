# A synchronized two-view binary 2-basis with no context-free binary subbasis

**Scoped result.** The explicit set below is an asymptotic additive basis of order two, produced by finitely many concatenations of homomorphic or reversed homomorphic views of a common regular word. Every context-free canonical binary subset has polylogarithmic counting and cannot be an asymptotic additive basis of any fixed finite order.

No novel general theorem about multiple-context-free languages or synchronized-view representation spikes is claimed. Cinna Davis's 15 December 2026 release already gives the stronger multiple-context-free representation theorem (https://itsdavis.com/solved-conjectures/results/erdos-turan-additive-basis/; release date https://itsdavis.com/solved-conjectures/history/). The distinct contribution here is only the explicit separating witness.

## 1. A two-view binary 2-basis with no context-free digit subbasis in binary

For \(m\ge1,\ K=2^m\), define
\[
 X_m=\{(K+1)a:K\le a<12K\},\qquad
 Y_m=\{(K-1)(b+1):K\le b\le2K\},\qquad
 A=\bigcup_m(X_m\cup Y_m).
\]
For \(3K^2\le n<12K^2\), choose the unique \(b\in[K,2K]\) for which \((K-1)(b+1)\equiv n\bmod (K+1)\), possible since \(K\) is even. Its value is at most \(2K^2-K-1\), so \(a=(n-(K-1)(b+1))/(K+1)\) is at least \(K\) and less than \(12K\). Thus \(A+A\) contains all \(n\ge12\).

**Fixed-view realization.** For \(X_m\), let \(a=cK+r\), \(1\le c\le11\), \(0\le r<K\), and write \(r+c=eK+t\) with \(0\le t<K\). Then \(x=(K+1)a\) is the binary word consisting of the fixed leading integer \(c+e\), the padded \(m\)-bit block \(t\), and the padded \(m\)-bit block \(r\). The parameter \(e\) is bounded by 6. Use a regular source of paired bits \((t_j,r_j)\), read least significant first, which verifies \(r+c=eK+t\) by starting a carry at \(c\), replacing carry \(u\) by \(\lfloor(r_j+u)/2\rfloor\) and requiring \(t_j\equiv r_j+u\bmod2\); final carry \(e\). The two coordinate projections reversed give the specified views. Take the finite union over \(c,e\).

For \(Y_m\) with \(b=K+r\), \(1\le r<K\), the word for \(y\) is \(1\) followed by the \(m\)-bit block for \(r-1\), then the bitwise complement of the \(m\)-bit block for \(r\). Indeed \(y=(K+r-1)K+(K-1-r)\). Again matching \(r-1,r\) is a bounded-carry regular source and complementation is a letter map. At \(b=K\), the all-ones word of length \(2m\) is regular. At \(b=2K\), the word \(1^m01^m\) is a two-view image of a unary regular language. This gives the exact \(A\) using a finite union.

**Subbasis obstruction.** In fact any \(C\subseteq A\) with context-free canonical binary digit language has polylogarithmic counts. Suppose not. The classical Ginsburg–Spanier bounded-language criterion supplies two noncommuting terminal return contexts in a useful variable; write the two returns as B⇒*u_i B v_i, define U_0=u_0u_1, U_1=u_1u_0 and V_0=v_1v_0, V_1=v_0v_1; fix a terminal embedding S⇒*αBβ and completion B⇒*γ. The words α U_{ε_1}⋯U_{ε_n} γ V_{ε_n}⋯V_{ε_1} β have independent binary choices and common lengths. At least one of the block pairs differs. Thus this construction yields at each \(n\) an independent-bit family, all length \(N=l_0+n(a+b)\), with base value \(x_{\mathbf0}\) and single flips \(x_j=x_{\mathbf0}+\Delta_j\) for \(1\le j\le n\). If \(a,b\) are its block lengths, its exact difference is
\[
 \Delta_j=A_0\,2^{\,a(n-j)+bn+|\gamma|+|\beta|}
       +B_0\,2^{\,b(j-1)+|\beta|},
 \quad A_0=[U_1]-[U_0],\quad B_0=[V_1]-[V_0].
\]
At least one coefficient is nonzero, and each present term has exponent strictly monotone in \(j\), decreasing on the left, increasing on the right. All exponents are between 0 and \(N\). For any member \(x\) of \(X_m\cup Y_m\) one has \(K^2/2\le x<18K^2\), so only \(O(1)\) integers \(m\) can apply to words of length \(N\) (indeed \(N-6<2m<N+1\)).

For each candidate \(m\) fold both exponents mod \(m\); modulo \(2^m-e\), \(e=\pm1\), a term \(D 2^E\) becomes \(D e^{\lfloor E/m\rfloor}2^{E\bmod m}\). For each candidate \(m\), the quotients have \(O(1)\) runs because exponents lie in \([0,N]\) and \(m\sim N/2\). Choose a fixed integer \(C_0\) with \((|A_0|+|B_0|)2^{-C_0}<1/4\), and remove every \(j\) where a present folded exponent exceeds \(m-C_0\) for any candidate. For every \(m\) and each quotient run, each present exponent is strictly monotone with nonzero integer slope, so this removes only \(O(1)\) indices overall. Split the remaining indices further at quotient changes and at any crossing or equality of the two adjusted exponents \(E\bmod m+v_2(D)\), where \(D\) is the nonzero coefficient of that term. The latter quantities for present terms are affine of opposite strict slopes on each run, so only \(O(1)\) extra cuts/deletions arise. Thus an interval of \(\gg n\) indices remains on which for every candidate \(m\), all quotients and the choice of strictly smaller adjusted exponent are fixed. If only one coefficient is nonzero, no crossing condition is required.

The folded signed integer representing \(\Delta_j\bmod(2^m-e)\) has absolute value \(<2^m/4\) there. Its \(2\)-adic valuation is exactly the smaller adjusted exponent, since the other present term has strictly higher valuation. This valuation is strictly monotone in \(j\). Hence for each \((m,e)\) the folded integers are distinct, and because their absolute values are \(<2^m/4\), they are distinct modulo \(2^m-e\). Accordingly at most one \(x_j\) in the interval is divisible by \(2^m-e\) for each candidate \((m,e)\). Every \(x_j\in A\) must meet one of these \(O(1)\) divisibility tests. This contradicts the growing interval. By the bounded-language criterion (a bounded language has only polynomially many words of each bounded length), every \(C\) as stated is polylogarithmic and cannot be a finite-order asymptotic basis.

The witness is separated from the **binary context-free** case; unlike the context-free basis with no substantial automatic subset, no claim is made here about context-free subbases in other numeration bases. Targeted exact literature search for synchronized views/pushdown additive bases has not found an overlap; the source controls are the same Ginsburg–Spanier criterion and Albayrak's regular-case theorem cited in the main note.

## References

Ginsburg and Spanier, *Bounded ALGOL-like languages*, Trans. AMS 113 (1964), 333–368, https://doi.org/10.1090/S0002-9947-1964-0181500-1, Theorem 5.1. Albayrak, *Sparse Automatic Sets* (2020), https://uwspace.uwaterloo.ca/items/11948f69-5970-4551-b092-0a52928d3c84.
