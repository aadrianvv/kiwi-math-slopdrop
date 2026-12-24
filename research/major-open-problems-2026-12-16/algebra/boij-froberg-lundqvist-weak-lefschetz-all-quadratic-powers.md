# Complete weak Lefschetz classification of quadratic monomial powers

Research proof, 19 December 2026.

Over every field \(K\) of characteristic zero, \(T_{n,2,k}=K[x_1,\ldots,x_n]/(x_1^2,\ldots,x_n^2)^k\) has the weak Lefschetz property exactly as follows:
\[
\begin{array}{c|c}
 n& k\text{ with WLP}\\\hline
 n\le3&\text{all}\\
 4&k\le3\\
 5&k\le7\\
 \text{even }n\ge6&k\le2\\
 7&k\le4\\
 \text{odd }n\ge9&k\le3 .
\end{array}
\]
This completes the \(d=2\) slice of [2018 Problem H](https://amj.math.stonybrook.edu/pdf-Springer-final/018-0088.pdf#page=12). The \(n\le2\) and \(k=1\) cases are classical; \(3\le n\le5\) is [Boij–Fröberg–Lundqvist, Theorems 17 and 21](https://arxiv.org/pdf/1612.00411#page=8); \(k=2\) was addressed in [the complete square classification](boij-froberg-lundqvist-weak-lefschetz-all-monomial-ci-squares.md). All other rows except \(n=7,k\ge4\) are the [Boolean-layer theorem and obstruction](boij-froberg-lundqvist-weak-lefschetz-quadratic-powers.md), §§2–3. The one remaining row needed for full classification is proved here. In particular \(T_{7,2,4}\) is an additional positive case not reported in [arXiv v1 Table 1](https://arxiv.org/pdf/1612.00411v1#page=10). This is one Problem H package with the same-family square and strong-property results, not a classification of WLP at general \(n,d,k\).

## The seven-variable cases

**\(k=4\).** At \(i=8\), the actual monomial matrix of \(L=\sum_i x_i:A_i\to A_{i+1}\) has \(3{,}535\) rows and \(2{,}793\) columns and rank \(2{,}793\) modulo \(101\) (and independently modulo \(1009\)), verified by the [standalone exact replay](weak-lefschetz-seven-quadratic-variables-replay.js). The replay uses the ordinary integer matrix (surviving \(x^a\) to \(x^{a+e_j}\) with coefficient one) and therefore certifies full column rank in characteristic zero. All earlier maps are injective: the only socle degree is \(n+2(k-1)=13\). In fact a surviving monomial below that degree can be multiplied by some variable: first choose a coordinate with even exponent if one exists, so the floor sum does not rise; else every exponent is odd but the original floor sum is at most \(k-2\). For any nonzero homogeneous vector below the socle, extend any one of its nonzero monomials by such a variable, and no cancellation can occur under that same variable multiplication. Consequently a nonzero vector in an earlier kernel could be prolonged to a nonzero vector in the degree-eight kernel, a contradiction. All later maps are surjective: in the Boolean-layer notation the last-layer \(B\)-source weight is \(2i-7-12\ge-1\) for \(i\ge9\), so every diagonal block is surjective. Thus \(L\) is weak Lefschetz.

**\(k=5\).** \(S_7\) permutes each monomial basis, and multiplication by \(L\) commutes with it. At degrees \(10,11\) its invariant dimensions are \(31,30\), so there is a nonzero kernel in degree \(10\). For a direct orbit census, put \(q=\sum_j\lfloor a_j/2\rfloor\le4\) for the exponent vector \(a\), and \(s=i-2q\), the number of odd exponents. The orbit uniquely specifies the two multisets of quotients on the odd and even sites. Hence the number at that \(q\) is \(\sum_{u=0}^q p_{\le s}(u)p_{\le 7-s}(q-u)\), where \(p_{\le t}\) counts integer partitions into at most \(t\) positive parts, padded with zeroes. The only possible \(q\)'s are \(2,3,4\); their contributions are \((4,10,17)\) at \(i=10\) and \((2,9,19)\) at \(i=11\).

**All \(k\ge5\).** Multiplication by \(x_1^{2(k-5)}\) defines an injective degree-shifted linear map \(T_{7,2,5}\to T_{7,2,k}\) commuting with \(L\); it raises the floor sum of every monomial by exactly \(k-5\). So it propagates the kernel to the last mixed map \(i=2k\) for every \(k\ge5\). This map also has a cokernel: use the general evaluation argument of [the Boolean-layer obstruction](boij-froberg-lundqvist-weak-lefschetz-quadratic-powers.md), §2, at \(w=4(k-1)-3\), evaluating the auxiliary variables at \(y_1=0,\ y_2=\cdots=y_7=1\). The final forcing lowers only in the six rest factors and cannot hit their invariant spin-zero summand tensored with the first site. Thus this same degree map has both a kernel and a cokernel and fails maximal rank; diagonal scaling and openness rule out every other linear form as in the companion. This completes the list.
