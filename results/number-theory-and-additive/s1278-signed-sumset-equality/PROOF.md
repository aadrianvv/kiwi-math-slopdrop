# Exactly when signed and ordinary sumset minima agree

Research draft, 18 December 2026. Proof checked independently internally; not externally refereed.

Let \(G\) be a finite abelian group of order \(n\) and exponent \(M\). For \(1\le m\le n\) and \(h\ge 2\), write
\[
 \rho(G,m,h)=\min_{|A|=m}|hA|,\qquad
 \rho_\pm(G,m,h)=\min_{|A|=m}|h_\pm A|,\qquad
 h_\pm A=\Big\{\sum_{a\in A}\lambda_a a:\lambda_a\in\mathbb Z,\ \sum_a|\lambda_a|=h\Big\}.
\]
Set \(f_d=(h(\lceil m/d\rceil-1)+1)d\) for \(d\mid n\) and \(u=\min_{d\mid n}f_d=\rho(G,m,h)\).

**Theorem.** The following are equivalent:
1. \(\rho_\pm(G,m,h)=\rho(G,m,h)\).
2. Some divisor \(d\mid n\) with \(f_d=u\) satisfies \(\lceil m/d\rceil\le \gcd(M,n/d)\).
3. \(u_\pm(G,m,h)=u\), where \(u_\pm\) is the upper bound of Bajnok and Matzke.

This gives an exact finite arithmetic classification, including all ranks and all \(h\ge 2\). It does not give the value of \(\rho_\pm\) when it is strictly larger than \(\rho\), and does not assert the more general conjecture that \(\rho_\pm=u_\pm\) for \(h\ge 3\). The \(h=2\) argument is included for completeness; the new higher-fold step is §2. For \(h=1\), ordinary and signed minima are simply \(m\) (select a symmetric set of cardinality \(m\) from the involutions and negation pairs).

**Sources and exact scope.** For the ordinary minimum use [Plagne (2006), Theorem 3 and its common-size construction](https://pcwww.liv.ac.uk/~karpenk/JournalUDT/vol01/no1/Plagne06.pdf#page=3), or the explicit diagonal formulation in [Bajnok–Matzke, Theorem 2](https://arxiv.org/pdf/1412.1608#page=3). The two-summand precursor is [Eliahou–Kervaire–Plagne (2003)](https://doi.org/10.1016/S0022-314X(03)00060-X). Bajnok–Matzke, [arXiv:1412.1608, Theorem 5, PDF p. 8](https://arxiv.org/pdf/1412.1608#page=8), give \(u_\pm\) as an upper bound. In elementary abelian groups, their [arXiv:1412.1609, Conjecture 9, PDF p. 5](https://arxiv.org/pdf/1412.1609#page=5) (JNT 159, 2016, 384–401) asks for the missing necessity in an explicit sufficient condition, restated as [2017 Conjecture 12](https://arxiv.org/pdf/1512.03038v2#page=8) and [2022 Conjecture 17](https://arxiv.org/pdf/2211.01893#page=7). The original authors prove the necessity for rank two and \(h=2\), and provide the optimization arithmetic in their Propositions 11–13. The printed numerical conjecture needs a small-size correction when its \(\delta=1\); §4 gives both a counterexample and the exact corrected statement. The subgroup decomposition used here is Lev's **dual** form of Kemperman's theorem, [arXiv:math/0508179v2, Theorem 2, PDF p. 8](https://arxiv.org/pdf/math/0508179v2#page=8).

## 1. Admissibility and reduction to a critical quotient

For invariant factors \(n_1\mid\cdots\mid n_r=M\), Bajnok–Matzke's admissible divisors are \(d=\prod_i d_i\), \(d_i\mid n_i\), satisfying \(m\le dM/d_r\) for some such factorization. For fixed \(d\), minimize the final factor prime by prime: put as much of the prime power in \(d\) as possible in the first \(r-1\) factors. This gives
\[
 \max_{(d_i)} M/d_r=\gcd(M,n/d).
\]
Equivalently this is the maximum possible exponent of \(G/H\) for \(|H|=d\). Indeed the exponent of any quotient divides both \(M\) and \(n/d\), and the coordinate subgroup of orders \(d_i\) just constructed leaves a last coordinate of the displayed order. The trivial group is immediate. Thus 2 and 3 coincide and imply 1 by the Bajnok–Matzke upper bound and \(hA\subseteq h_\pm A\).

Suppose next that \(|h_\pm A|=u\) for an \(m\)-set \(A\). Since \(|hA|\ge u\), necessarily \(hA=h_\pm A\). Let \(H=\operatorname{Stab}(hA)\), \(d=|H|\), \(Q=G/H\), and \(B\) be the image of \(A\) in \(Q\). The set \(S=hB\) is aperiodic and \(S=h_\pm B=-S\): signed expressions in \(B\) can be lifted by fixing one representative in \(A\) for each member of \(B\). Every \(jB\) for \(1\le j\le h\) is aperiodic, since any of its periods would persist in \(hB\). Write \(b=|B|\ge\lceil m/d\rceil\). Repeated Kneser gives \(|S|\ge h(b-1)+1\); the inequalities
\[
 u=d|S|\ge d(h(b-1)+1)\ge f_d\ge u
\]
are therefore equalities. In particular \(b=\lceil m/d\rceil\), \(f_d=u\), and \(|2B|=2b-1\) since otherwise the later Kneser increments could not give equality. It suffices to show \(b\le\exp(Q)\).

## 2. The higher-fold rigidity argument

Assume \(h\ge 3\). Apply Lev's Theorem 2 to \((B,B)\). To use the theorem in its generated setting, first subtract a point of \(B\) and work in \(\langle B-B\rangle\); translate back afterward. The subgroup obtained is still a subgroup of \(Q\), and the elementary-pair types are translation invariant. The condition for that theorem holds since \(2B\) is aperiodic and \(|2B|=2b-1\).

If \((B,B)\) is elementary, type I gives \(b=1\), and type II is a progression whose step has order at least \(b\). Type III makes \(2B\) periodic. In type IV, \(B\) lies in a coset of a subgroup of order \(2b\) and \(2B\) occupies all but one point of its sum coset. As \(b\ge 2\) in this type, the pigeonhole inequality \((2b-1)+b>2b\) makes \(3B\) the entire corresponding coset, hence periodic, impossible. This deals with the elementary case.

Otherwise there is a nonzero proper subgroup \(K\) of the difference span such that \(B\) consists of a single nonempty proper part \(B_0\) of a coset \(c_0\) of \(K\) and full \(K\)-cosets elsewhere. Indeed Lev supplies a single exceptional coset in each copy of \(B\); aperiodicity prevents all cosets being full, so the two exceptional parts are the same \(B_0\). Denote by \(C\) the image of \(B\) in \(Q/K\). Its size is at least two since \(K\) is proper in the difference span. The pair \((C,C)\) is elementary, and \(2c_0\) has the unique representation \(c_0+c_0\). In fact \(hc_0\) has the unique \(h\)-term representation with all terms \(c_0\). If some representation used a different coset, that coset is full in \(B\), so varying just that summand fills the entire fiber over \(hc_0\) in \(S\). All other occupied fibers of \(S\) are already full for the same reason, contradicting its aperiodicity. In particular the unique partial fiber is \(hB_0\) over \(hc_0\).

On the coarse quotient, type I is impossible by \(|C|\ge2\), and type IV contradicts the unique representation of \(2c_0\). Type III would give \(C\subset c_0+J\), \(2C=2c_0+J\) for a nonzero subgroup \(J\). For any \(c\in C\setminus\{c_0\}\), use \(3c_0-c\in 2C\) and \(h-3\) copies of \(c_0\) to contradict uniqueness of the \(h\)-fold representation. Consequently \(C\) is a type II progression \(c_0+[0,a]g\), where \(a=|C|-1\ge1\). Here \(c_0\) is an endpoint (an interior point would have a second two-term representation using its neighbors), and we reverse the step if needed. Put \(L=\operatorname{ord}(g)\). Uniqueness at \(hc_0\) implies \(L\ge ha+1\), since every integer in \([0,ha]\) is the sum of \(h\) integers in \([0,a]\).

**Coarse signed lifting.** One has \(h(C\cup(-C))=hC\), though this equality need not hold before taking the coarse quotient. Given \(h\) summands in \(C\cup(-C)\), associate to each an underlying \(c\in C\) and a sign, making either choice if both work. For a coset with at least two elements in \(B\), any multiplicities of both signs can be realized using two distinct chosen elements of that coset, one per sign; repeated occurrences of one sign use the same chosen element. The only possible obstruction is a singleton \(B_0\) with both signs used. Replace every such opposite pair of coarse terms \(+c_0,-c_0\) by \(+c_1,-c_1\) for one of the full cosets \(c_1\ne c_0\). This preserves both length and coarse value. Now all terms can be lifted as a signed sum of \(B\), allowing no opposite signs for a single element, because distinct underlying cosets use disjoint elements. The sum belongs to \(h_\pm B=S\), whose coarse image is \(hC\). This proves the inclusion, and the reverse inclusion is immediate.

For \(x\in C\cup(-C)\), the lifting equality gives \((h-1)C+x\subset hC\). In particular \(x-c_0\in\langle g\rangle\).
- If \(L\ge ha+2\), write \(x=c_0+jg\) with \(0\le j<L\). The cyclic interval \(j+[0,(h-1)a]\) lies in \([0,ha]\), so \(0\le j\le a\). Indeed it starts in \([0,ha]\) and cannot wrap without passing through the excluded position \(ha+1\). Hence \(C=-C\). In this case \(-c_0\ne c_0\): otherwise \(c_0+g\in C\) would have its negative at \(c_0+(L-1)g\notin C\). Therefore \(-B\) has a full fiber over \(c_0\), and \(h(-B)=S\) fills the partial fiber, a contradiction.
- If \(L=ha+1\), symmetry of \(S\) fixes its unique partial coset \(hc_0\), so \(2hc_0=0\) in \(Q/K\). The choice \(x=-c_0\) above gives \(2c_0\in\langle g\rangle\), and \(\gcd(h,L)=1\) gives \(2c_0=0\). Fix a full \(K\)-coset of \(B\). Subtracting two distinct elements of this coset yields every element of \(K\setminus\{0\}\). Appending \(h-2\) positive summands from \(B_0\) thus gives
\[
   (h-2)B_0+(K\setminus\{0\})\subset h_\pm B=S
\]
 in the partial fiber over \(hc_0\). If \(|B_0|\ge2\), then \(|(h-2)B_0|\ge2\), and two different translates of \(K\setminus\{0\}\) fill the fiber, impossible. If \(B_0\) is a singleton, then \(hB_0\) is one point; the inclusion gives \(|K|-1\le1\). Thus \(|K|=2\), and \(b=2a+1\le ha+1=L\le\exp(Q)\). No exclusion of this last configuration is required. The same calculation works at \(h=3\), where \((h-2)B_0=B_0\).

This proves the required bound on \(b\) and completes necessity for \(h\ge3\).

## 3. The two-fold case

For clarity, the shorter argument here is independent of the higher-fold rigidity step. Let \(U=A\cup(-A)\). The only possible missing value when replacing \(2U\) by \(2_\pm A\) is \(0\), missing exactly when \(A\cap(-A)=\varnothing\). Indeed a sum of two choices is valid unless opposite signs were taken on the same input; \(0\) is valid if some input is its own negative (use its coefficient \(2\)), or if two different inputs are negatives. The general identity \(h_\pm A=h(A\cup(-A))\) for a non-asymmetric \(A\) also appears in Mistri–Prajapati, [arXiv:2605.03483, Lemma 2.8](https://arxiv.org/pdf/2605.03483#page=6).

The case \(m=1\) is immediate. If \(A\) is asymmetric and \(|2_\pm A|=u\), put \(e=|\operatorname{Stab}(2U)|\). Kneser and \(|U|=2m\) give
\[
 e(2\lceil2m/e\rceil-1)\le |2U|=u+1\le e(2\lceil m/e\rceil-1)+1.
\]
The two ceilings must coincide (a difference costs at least \(2e>1\)), so \(e\ge2m\). Since \(e\mid |2U|\) and \(e\le |2U|\le e+1\), one has \(u+1=e\). The divisor \(1\) gives \(u\le2m-1\), so \(e=2m\mid n\). But then the divisor \(m\) gives \(u\le m<2m-1\), a contradiction.

In the non-asymmetric case take \(H=\operatorname{Stab}(2U)\) and \(B\) the image of \(U\) in \(Q=G/H\). The same Kneser chain from §1, using \(|U|\ge m\), yields \(b=\lceil m/|H|\rceil\), \(f_{|H|}=u\), and \(|2B|=2b-1\), now with \(B=-B\). A non-elementary decomposition from Lev has a unique partial \(K\)-fiber of \(B\), so its coarse index \(c_0\) is fixed by negation. But every other occupied \(c\) then gives a second representation \(c+(-c)=2c_0=0\), contrary to Lev's uniqueness. In the elementary cases, type I or II gives the exponent bound and type III contradicts aperiodicity. Type IV supplies a subgroup of order \(2b\) in \(G/H\), so \(b|H|\mid n\) and \(m\le b|H|\). This divisor gives \(u\le b|H|<(2b-1)|H|=u\). Thus the theorem holds for \(h=2\) as well.

## 4. Correcting the exact elementary-abelian numerical conjecture

For \(G=\mathbb F_p^r\), admissibility is simply \(m\le p^{i+1}\) for \(d=p^i\) (also true for the terminal divisor \(d=n\), whose quotient is trivial). Thus the theorem makes the authors' existing digit criterion for \(u_\pm=u\), [2014 Propositions 11–13, PDF pp. 7–8](https://arxiv.org/pdf/1412.1609#page=7), the exact classification of equality of the two minima. In particular their previously known \(h\ge p\) equality remains unchanged.

For \(2\le h\le p-1\), \(p\) odd, use their definitions \(F=hm-h+1\), \(\delta=\mathbf1_{h\nmid(p-1)}\), \(k=\max\{j:p^j+\delta\le F\}\), and \(q=\max\{j:(hj+1)p^k+\delta\le F\}\), when \(m\ge2\). The exact condition is
\[
 \rho_\pm(\mathbb F_p^r,m,h)=\rho(\mathbb F_p^r,m,h)
 \quad\Longleftrightarrow\quad m\le p\ \text{ or }\ m\le(q+1)p^k.
\]
For \(m\le p\), place a symmetric cyclic minimizer for \(\mathbb Z_p\) on a line, using Bajnok–Matzke's [cyclic theorem](https://arxiv.org/pdf/1412.1608#page=6); the ordinary minimum for these sizes is \(\min(F,p)\) by the divisor formula. The second sufficient clause is their Theorem 8. For necessity with \(m>p\), let \(i\ge1\) be the top digit index of \(N=m-1\) in base \(p\), and write \(N=A p^i+B\) with \(0\le B<p^i\). One has \(k\ge i\). If \(m>(q+1)p^k\), then \(k=i\), because \(q\ge0\) and \(m\le p^{i+1}\). This inequality also forces \(q<A\), equivalently \(hB+1-\delta<p^i\). Write \(F_j=f_{p^j}=h(N-(N\bmod p^j))+p^j\). The smallest admissible index is \(i\), and for \(j>i\) the values are \(F_j=p^j\). The preceding inequalities give \(F=F_0\le F_i,F_{i+1}\), strictly for \(\delta=0\). For \(\delta=1\), if \(F=F_j\) at either index \(j=i\) or \(i+1\), then \(h(N\bmod p^j)=p^j-1\). Since no base-\(p\) digit multiplied by \(h\) equals \(p-1\), some digit \(a_l\) with \(0\le l<j\) must satisfy \(h a_l\ge p\): otherwise the sum is at most \((p-2)\sum_{l<j}p^l<p^j-1\). But then \(F_{l+1}-F_0=p^{l+1}-1-h(N\bmod p^{l+1})\le-1\). In either case no admissible divisor minimizes. In the case \(\delta=0\), the same strict argument works for \(i=0\), so the additional \(m\le p\) clause is redundant there.

For example, with \(p=5,h=3,m=2\), the printed condition has \(\delta=1,F=4,k=q=0\), so it incorrectly predicts strict inequality. The symmetric pair \(\{-v,v\}\) for any nonzero \(v\) has signed and ordinary triple sumset \(\{-3v,-v,v,3v\}\) of size \(4=\min_{d\mid5^r}f_d\). This works for every \(r\ge2\), within the original 2014 scope. Thus the conjecture as printed is false, and the theorem resolves the underlying equality-classification problem rather than proving the false numerical converse.

A targeted priority search around the original conjecture, later survey and recent signed/restricted-signed work did not locate the all-fold classification. This is not an exhaustive priority claim. The argument does not evaluate the minimum in the strict regime.
