# Fixed integral inverse system and Hilbert function, but characteristic-dependent symmetric rows

**Theorem.** For any nonzero integer \(n\), the single integral divided-power form
\[
                        F_n=X^{[3]}Y+nY^{[4]}+ZY^{[2]}
\]
defines a ternary local Artinian Gorenstein algebra with maximal-ideal Hilbert function \(H=(1,3,3,2,1)\) over **every** field. Its complete symmetric decomposition is
\[
\begin{array}{c|ccc}
 &H(0)&H(1)&H(2)\\ \hline
 n\ne0\text{ in }k &(1,2,3,2,1)&0&(0,1,0)\\
 n=0\text{ in }k &(1,2,2,2,1)&(0,1,1,0)&0 .
\end{array}
\]
Thus any prescribed finite set of exceptional characteristics can switch the rows without changing the integral generator or the Hilbert function. Disjoint sums allow independently prescribed integral drop sizes at every prime in that set, with the same Hilbert function in every characteristic. Embedding dimension three, socle degree four, and length ten are all minimal for a characteristic-dependent decomposition at fixed Hilbert function.

This answers the explicitly stated fixed-\(F\), fixed-\(H\) question in [Iarrobino–Macias Marques, 2018 preprint §2.3, paragraph before Example 2.10](https://arxiv.org/pdf/1812.03586#page=44), published in [J. Pure Appl. Algebra 225 (2021), 106496](https://doi.org/10.1016/j.jpaa.2020.106496). Their Example 2.10 changes the Hilbert function in the exceptional characteristic. The \(n=0\) algebra here is the divided-power version of the algebra studied in [Altafi–Iarrobino–Macias Marques, Example 1.9](https://arxiv.org/html/2307.00957v1#Thmexample1.9); their §3.1 also discusses both decompositions of this Hilbert function using different generators. [Jelisiejew–Masuti–Rossi, 2022 preprint, Example 5.2](https://arxiv.org/pdf/2202.04021#page=17) give both decompositions as well, including the complete-intersection contrast. The distinction here is arithmetic specialization of one integral generator with a characteristic-uniform filtered basis and programmable prime profile. This does **not** solve the broader Question 2.22 asking whether the *sets* of attainable numerical profiles depend on characteristic. Both rows above are individually attainable in any characteristic by choosing the parameter to be zero or nonzero in that field.

## 1. Constant Hilbert function with an exact row switch

Let \(x,y,z\) act by divided-power contraction. The only necessary derivatives of each order are as follows; a displayed set spans modulo the span of higher-order derivatives:
\[
\begin{array}{c|l}
 \text{order} &\text{derivatives}\\ \hline
 0&F_n\\
 1& X^{[2]}Y,\quad X^{[3]}+nY^{[3]}+ZY,\quad Y^{[2]}\\
 2& XY,\quad X^{[2]},\quad nY^{[2]}+Z\\
 3& Y,\quad X\\
 4&1.
\end{array}
\]
For order two, the additional derivative \(yz\circ F_n=Y\) is already present in order three; the others not displayed vanish. At order three the possible additional contractions are \(nY\) and \(1\), already in the indicated span. Order four contributes only constants, and \(x^3y\circ F_n=1\). These lists form a basis, with the stated order filtration: the two order-one cubics are independent, and the sole collision in quadratic degree between the order-one and order-two lists is resolved by the coefficient one of \(Z\) in \(nY^{[2]}+Z\). This verifies \(H=(1,3,3,2,1)\) over each field, even when \(n\) vanishes in it. The same minor pivots are units if the parameter is an indeterminate over \(\mathbb Z\).

The top piece is \(g=X^{[3]}Y+nY^{[4]}\). Its two linear derivatives are independent, and its middle catalecticant on the ordered monomials \(x^2,xy,y^2\) is
\[
           \begin{pmatrix}0&1&0\\1&0&0\\0&0&n\end{pmatrix}.
\]
This gives \(H(0)\) by the usual top-piece apolar quotient. In socle degree four the only non-top rows have shapes \(H(1)=(0,a,a,0)\), \(H(2)=(0,b,0)\), so the total already forces exactly the claimed switch.

For an arbitrary list of nonzero integers \(n_1,\ldots,n_s\), use the sum of these generators in disjoint triples of variables. Every positive-order nonzero derivative comes from one triple, and the only shared basis vector is the constant \(1\); the whole sum is the single order-zero generator. Thus \(H=(1,3s,3s,2s,1)\) over every field. If \(k_p=\#\{i:p\mid n_i\}\), its top row is \((1,2s,3s-k_p,2s,1)\), and \(H(1)=(0,k_p,k_p,0)\), \(H(2)=(0,s-k_p,0)\); take \(k_p=0\) in characteristic zero. Given any function on primes with finite support taking values in \(\{0,\ldots,s\}\), set \(n_i\) to the product of those primes \(p\) for which \(k_p\ge i\), with empty product one. This produces the exact prescribed drop function.

## 2. Minimality

In embedding dimension at most two the symmetric decomposition is uniquely determined by the Hilbert function, by [Iarrobino, 1994, Theorem 2.2](https://doi.org/10.1090/memo/0514) as explicitly restated over an arbitrary field in [Iarrobino–Macias Marques, p. 4 and §2.5](https://arxiv.org/pdf/1812.03586#page=4). Socle degree at most two has only the graded row, while in degree three the top row \((1,H_2,H_2,1)\) and residual degree-one contribution are forced. So neither a smaller embedding dimension nor a smaller socle degree can work.

For length below ten, it remains to consider embedding dimension \(r\ge3\) and socle degree at least four. In degree four \(H(0)_1=H_3\) is fixed; if it is one, \(H(0)_2=1\) is fixed. Otherwise \(H(0)_2\ge2\) by Macaulay (a binary or larger Hilbert function cannot rise from \(1\) at degree two to at least \(2\) at degree three). A switch must change \(H(0)_2\), forcing \(H_2\ge3\) and \(H_3\ge2\), hence length at least \(1+3+3+2+1=10\).

For socle degree at least five and length at most nine, the only non-stretched possibility is \((1,3,2,1,1,1)\): the lower length bound is \(r+j\), and a rise from \(1\) after degree two is impossible. A stretched sequence has the pure-power top row, with all remaining mass in degree one of row \(j-2\). For \((1,3,2,1,1,1)\), the top row is likewise pure-power since \(H_4=1\); choose dual top \(X^{[5]}\). Since \(H_3=1\), row one has \(H(1)_1=H(1)_3=0\). Vanishing of \(H(1)_1\) says that the derivatives of the quartic piece in either of the transverse variables lie in the span of \(X^{[3]}\): a tangent annihilator of the top can be corrected to lower by one further degree exactly by a quadratic contraction on the top. Therefore the quartic piece is in the span of \(X^{[4]},YX^{[3]},ZX^{[3]}\). Every quadratic annihilator of the top contains a transverse variable, so its derivative on this piece belongs to \(kX^{[2]}\) and is corrected by a cubic contraction on the top. This gives \(H(1)_2=0\) by the same definition of the first symmetric subquotient. The remaining rows are now forced: row two has one at degrees one and two, and row three has one at degree one. Consequently no shorter length admits a switch.