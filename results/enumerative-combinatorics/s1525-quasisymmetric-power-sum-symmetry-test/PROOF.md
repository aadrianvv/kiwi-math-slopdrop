# Equal quasisymmetric power-sum coordinates do not characterize symmetry

**Theorem.** The converse in [Aval–Djenabou–McNamara 2023, §5.2, p. 611](https://www.numdam.org/item/10.5802/alco.273.pdf#page=18) is false: a nonsymmetric quasisymmetric function can have exactly the same indexed coefficients in the unnormalized type-I and type-II power-sum bases. The first degree is five, and counterexamples exist in every higher degree. There is a corrected criterion: equality of coordinates in all quasisymmetric power-sum bases does characterize symmetry. In fact, the type-I basis together with a specific family with one additional basis per pair \(1\le a<b\) suffices. No finite collection of such bases suffices in all degrees.

Here all functions are over \(\mathbb Q\). Write \(M_\alpha\) for the monomial basis, and \(\psi_\alpha=\Psi_\alpha/z_\alpha\) and \(\phi_\alpha=\Phi_\alpha/z_\alpha\) for the unnormalized type-I and type-II bases, in the question's convention. A composition's weight is its total degree, and its length is its number of parts.

## 1. Exact counterexamples and the first degree

[Ballantine–Daugherty–Hicks–Mason–Niese](https://arxiv.org/abs/1710.11613), equations (12) and the formula preceding Theorem 3.16, give the two monomial expansions over coarsenings of \(\alpha\). In the denominator, a consecutive block \((c_1,\ldots,c_k)\) contributes \(\prod_{j=1}^k(c_1+\cdots+c_j)\) for \(\psi\), versus \(k!\prod_{j=1}^k c_j\) for \(\phi\). In particular
\[
 \psi_{(a,b)}=\frac{M_{(a,b)}}{ab}+\frac{M_{(a+b)}}{a(a+b)},\qquad
 \phi_{(a,b)}=\frac{M_{(a,b)}}{ab}+\frac{M_{(a+b)}}{2ab}.
\tag{1}
\]
Consequently a common coordinate vector with entries \(ab,-ab\) on \((a,b),(b,a)\) gives the same antisymmetric monomial part in either basis, and type I has an additional \(\frac{b-a}{a+b}M_{(a+b)}\). For \(n\ge5\),
\[
 f_n=(n-4)\bigl(M_{(1,n-1)}-M_{(n-1,1)}\bigr)
    -(n-2)\bigl(M_{(2,n-2)}-M_{(n-2,2)}\bigr)
\]
cancels that additional part exactly. Its coordinates on the two distinct rearrangement types are nonconstant, so it is not symmetric. For example \(f_5=M_{(1,4)}-M_{(4,1)}-3M_{(2,3)}+3M_{(3,2)}\); its common coefficient vector has entries \(4,-4,-18,18\) in that order and zeros elsewhere.

For degree at most two there are no distinct rearrangements of a composition. In degree three, the only possible nonsymmetric coordinates are on \((1,2),(2,1)\), and (1) forces their equality. In degree four, the only length-three rearrangements are \(112,121,211\), with differences
\[
 \begin{array}{c|ccc}
 \alpha & M_{(1,3)}&M_{(3,1)}&M_{(4)}\\\hline
112 &1/12&0&1/24\\
121 &-1/12&1/12&0\\
211 &0&-1/12&-1/24
 \end{array}
 \qquad(\text{coefficients of }\psi_\alpha-\phi_\alpha).
\]
The first two columns force the three common coordinates to agree; the sum of the three rows vanishes. Equation (1) then forces agreement of the two coordinates on \(13,31\). All other compositions in this degree are alone in their rearrangement class, so the common coefficient vector is constant on each class. This is precisely symmetry by the familiar power-sum refinement formula, also recalled in ADM Eq. (11).

## 2. An explicit basis family that does characterize symmetry

Use the graded-dual Hopf pairing of \(\mathrm{QSym}\) and \(\mathrm{NSym}\). Write \(p_i^*\) for the noncommutative type-I power sum of weight \(i\), and \(p_\alpha^*=p_{\alpha_1}^*\cdots p_{\alpha_\ell}^*\). These are free primitive generators (indexed products dual to the \(\psi_\alpha\)); the abelianization sends \(p_i^*\) to the usual symmetric \(p_i\). See Ballantine et al. §§3.1, 5 and [Liu–Tang, Definitions 4.1 and 5.1](https://arxiv.org/abs/2310.09371) for the shuffle basis and QPS conventions.

For \(a<b\), set \(m=a+b\) and apply the graded algebra automorphism
\[
 T_{a,b}(p_m^*)=p_m^*+[p_a^*,p_b^*],\qquad
 T_{a,b}(p_i^*)=p_i^* \ (i\ne m).
\]
Its inverse subtracts the bracket, because \(a,b<m\); since the bracket of primitives is primitive, this is a Hopf automorphism. Denote the unnormalized graded-dual basis of the words \(T_{a,b}(p_\alpha^*)\) by \(d^{a,b}_\alpha\). Then \(z_\alpha d^{a,b}_\alpha\) is a QPS basis in Liu–Tang's sense: primitive letters give shuffle multiplication on the dual words, concatenation gives deconcatenation, and abelianization is unchanged, giving the symmetric power-sum refinement with the indicated scaling. Equivalently, the unnormalized bases are shuffle/deconcatenation bases, with single-part element \(M_{(n)}/n\).

If \(F\) is symmetric, its coefficient at every rearrangement of \(\lambda\) in every unnormalized QPS basis is the same (the coefficient of \(p_\lambda\), multiplied by \(z_\lambda\)). Conversely, suppose \(F\) has the same coefficients in type I and in every \(d^{a,b}\). This says \(\langle F,T_{a,b}w\rangle=\langle F,w\rangle\) on all words \(w\), hence on all of \(\mathrm{NSym}\) and for all nonnegative integer powers of \(T_{a,b}\). Those powers send \(p_m^*\) to \(p_m^*+t[p_a^*,p_b^*]\) at every nonnegative integer \(t\). In a fixed word the resulting pairing is polynomial in \(t\), so its first derivative vanishes. In particular \(\langle F,D_{a,b}w\rangle=0\), where \(D_{a,b}\) is the derivation replacing \(p_m^*\) by \([p_a^*,p_b^*]\) and annihilating all other generators.

Fix a weight \(n\). Prove equality of pairings of two words differing by an adjacent swap \(p_a^*p_b^*\leftrightarrow p_b^*p_a^*\) by downward induction on \(b=\max(a,b)\), with equal sizes trivial. Suppose there are \(s\) parts of size \(m=a+b>b\) outside the marked pair. By the induction hypothesis these letters may be moved next to the pair without changing either pairing; leave the order of all other parts unchanged. Write \(u,v\) for the contexts after removing all \(m\)'s. Apply \(D_{a,b}\) to \(u(p_m^*)^{s+1}v\). This gives
\[
 \sum_{j=0}^s u(p_m^*)^j[p_a^*,p_b^*] (p_m^*)^{s-j}v.
\]
After sliding the surviving \(m\)'s to one fixed side of the bracket in each term, all the pairings agree by the higher-weight swaps. Their sum is zero, so each is zero in characteristic zero. This proves the desired adjacent swap. Since adjacent swaps generate arbitrary rearrangements, the coordinates of \(F\) in the type-I basis are constant on rearrangement classes. By the symmetric power-sum refinement, \(F\) is symmetric. The argument is degreewise; for weight \(n\) only the pairs \(a+b\le n\) are needed.

## 3. No finite test family works in unbounded degree

Take any reference QPS basis in the collection and let \(q_i^*\) be its unnormalized dual letters. For any other QPS basis in the collection its corresponding dual letters have the form \(r_i^*=q_i^*+\) terms of word length at least two in the \(q^*\)'s: the letters are free primitives, and both bases have the same abelianization \(r_i^*,q_i^*\mapsto p_i\) from the power-sum refinement. Thus \(r_\alpha^*-q_\alpha^*\) has word length at least \(\ell(\alpha)+1\).

Consider weight-\(n\) elements supported on length-two coordinates of the reference basis, antisymmetric in the two parts. Their dimension is \(\lfloor(n-1)/2\rfloor\), and a nonzero one cannot be symmetric. On this subspace, comparing the reference with a second basis gives at most **one** linear equation, the pairing with \(r_n^*-q_n^*\): every \(\alpha\) of length at least two automatically has equal coefficients. Therefore a collection of \(k\) bases fails to distinguish symmetry whenever \(\lfloor(n-1)/2\rfloor>k-1\). This also proves a linear necessary number of test bases as the degree increases.

**Scope and priority.** ADM asks about a general \(f\in\mathrm{QSym}\), although the question is motivated by \(P\)-partition series. No claim is made here about the extra restriction \(f=K_{(P,\omega)}\). Liu–Tang's general parametrization and the original change-of-basis formulas are used as inputs; targeted searches through 18 December 2026 did not locate this explicit answer or the corrected test-family statement. Direct default-branch code searches of Kiwi and the solved-conjectures comparison repository returned no relevant proof.
