# A sharp bottom ideal for the five-column Peeva–Stillman counterexample

Companion to [the negative answer to Peeva–Stillman Problem 6.4](peeva-stillman-toric-minimal-betti-counterexample.md). Let \(S=k[a,b,c,d,e]\) over any field, with multidegrees \((1,0),(1,1),(1,2),(1,6),(1,8)\), and let \(P\) be the toric prime. Among **all** multigraded ideals \(I\) with the Hilbert function of \(P\), the componentwise minima of the total Betti numbers are attained simultaneously, by
\[
  J_*=(ac,\ ae-cd,\ a^2d-c^3,\ ad^2,\ d^3).
\]
In fact,
\[
  \boldsymbol\beta(S/J_*)=(1,5,7,4,1),\qquad
  \boldsymbol\beta(S/P)=(1,5,8,5,1).
\]
Thus a single competing quotient strictly improves both middle Betti numbers while increasing none. This answers the bottom-existence question of [Peeva–Stillman 2002, §8](https://www.academia.edu/95953527/Toric_Hilbert_schemes) for this particular configuration; it does not assert existence for all configurations.

## 1. Hilbert function of the competitor

For lex order \(e>d>c>a>b\), a Gröbner basis is obtained by adding \(c^2d,c^4,c^3e\). To see this, the overlaps of \(q=ae-cd\) with \(ac\), and of \(g=a^2d-c^3\) with \(ac\), give \(c^2d,c^4\); the overlap of \(q,g\) gives \(c^3e\) modulo \(ac\). The other non-coprime cross overlaps of \(q\) are with \(ad^2,c^3e\) and leave respectively \(cd^3,c^4d\); those of \(g\) are with \(ad^2,d^3,c^2d\) and leave respectively \(c^3d,c^3d^2,c^5\), all zero by the monomial rules. All other pairs are monomial pairs or have coprime leading monomials.

Consequently the standard monomials are powers of \(b\) times
\[
a^u\ (u\ge1),\quad ad,\quad d^i e^j,\quad c d^i e^j
 \ (0\le i\le2,\ j\ge0),\quad c^2 e^j\ (j\ge0),\quad c^3.
\]
Use the residual weight \(w=S'-N\) for bidegree \((N,S')\) as in the main manuscript. There is one non-\(b\) anchor for every integer \(w\). For \(w\le0\) it is \(a^{-w}\). For \(w=7q+r>0\), \(r=0,1,2,3,4,5,6\), the anchors respectively are
\[
e^q,\ ce^q,\ c^2 e^q,\ 
\begin{cases}c^3&q=0\\d^2 e^{q-1}&q\ge1,\end{cases}
\quad
\begin{cases}ad&q=0\\ cd^2e^{q-1}&q\ge1,\end{cases}
\quad de^q,\ cde^q .
\]
Their lengths coincide with the shortest lengths established in §1 of the main manuscript: \(q,q+1,q+2\), then \(3\) or \(q+1\), and \(q+2,q+1,q+2\). Thus every represented bidegree has exactly one standard monomial after filling with \(b\), and no unrepresented one does. This proves equality of the entire multigraded Hilbert functions.

## 2. Symbolic Betti calculation

Let \(R=k[a,c,d,e]/J_*\), so adjoining free \(b\) does not change its Betti numbers. Its irrelevant torsion is exactly the line \(k s\) for \(s=c^3=a^2d\) in degree 3: all variables annihilate \(s\), all the \(a\)-powers have infinite \(a\)-tails, and every other anchor survives multiplying by arbitrarily high powers of \(e\) (for \(ad\), its first rewrite is \(ade=cd^2\)). Distinct anchor bidegrees cannot cancel in these tests. Put \(B=R/(s)\), with the regular parameter \(\ell=a+e\); it is regular by the absence of torsion and the finiteness of the quotient
\[
 B/\ell B=k[c,d,e]/(ce,\,cd+e^2,\,e^2d,\,ed^2,\,d^3,\,c^3).
\]
Its socle consists exactly of \(c^2,d^2,de,e^2\) in degree 2. Indeed the displayed quadrics give these four as a degree-two basis, all cubics vanish (including \(e^3=-cde=0\)), and multiplying a linear combination of \(c,d,e\) first by \(c\), then by \(e\), rules out a nonzero degree-one socle. Thus \(\operatorname{Tor}_3(B,k)\) has these four basis elements times the last three-variable exterior generator, and \(\operatorname{Tor}_4(B,k)=0\), by the Koszul projection removing the regular parameter.

In the Koszul complex for \(\ell,c,d,e\), use exterior variables \(L,C,D,E\); the following lifts compute the boundary into the Koszul complex of \(k s\):
\[
\begin{array}{c|l|l}
z&\text{lift}&\text{differential}\\\hline
c^2&c^2CDE-c^2LCD&s(DE+LD)\\
d^2&d^2CDE-ad\,LDE-d^2LCD&-s\,DE\\
de&de\,CDE-ae\,LDE+d^2LCE-(de-ad)LCD&s\,CD\\
e^2&e^2CDE-ce\,LDE+(de-ad)LCE-(e^2-ae)LCD&-s\,CE .
\end{array}
\]
For example, \(\ell ad=s+cd^2\), \(\ell(de-ad)=de^2-s\), \(\ell d^2=d^2e\), and \(\ell(e^2-ae)=e^3\). The images are independent over any field. The long exact Tor sequence of \(0\to k s\to R\to B\to0\) gives \(\beta_3(R)=\binom43=4\) and \(\beta_4(R)=1\). There are two minimal quadrics and three independent minimal cubics; the alternating rank sum therefore gives \(\beta_2(R)=7\). This verifies the asserted table without modular calculation.

## 3. No competitor can improve any of these five entries

The ordinary Hilbert series has numerator \(1+3z+4z^2+z^3-z^4\) over \((1-z)^2\); with denominator \((1-z)^5\) its numerator is
\[
 1-2z^2-3z^3+5z^4+2z^5-4z^6+z^7.
\]
Thus there are two minimal quadratic generators and at least three cubic ones, giving \(\beta_1\ge5\). The two-generator ideal \(Q=(I_2)\) has module projective dimension at most one (its syzygy is the elementary one after dividing by the gcd). Since \(I/Q\) starts in degree at least 3, \(\operatorname{Tor}_3(I/Q,k)_5=0\) by the Koszul complex. The exact sequence with \(Q\) gives \(\beta_{4,5}(S/I)=\dim\operatorname{Tor}_3(I,k)_5=0\). There is also no \(\beta_{i,j}\) for \(i\ge1,j<i+1\) because \(I\) has no linear forms. Comparing coefficients at degrees 4 and 5 gives \(\beta_{2,4}\ge5,\ \beta_{2,5}\ge2\), hence \(\beta_2\ge7\). The ring has dimension 2 and cannot be Cohen–Macaulay, since its \(h\)-numerator has a negative coefficient (over a finite field one may extend scalars before choosing a linear system of parameters). Thus projective dimension is at least 4 and \(\beta_4\ge1\).

For \(\beta_3\) use the four bidegrees \(\alpha=(6,v)\) for \(v=14,16,20,22\). The multigraded Hilbert numerator has coefficient \(-1\) at each. Explicitly, letting \(F\) vary over subsets of the five columns, the counts of \(F\) of each size 0 through 5 for which \(\alpha-\sum_{i\in F} A_i\) belongs to the semigroup are respectively
\[
\begin{array}{c|rrrrrr}
v&0&1&2&3&4&5\\\hline
14&1&5&10&8&1&0\\
16&1&5&10&10&3&0\\
20&1&5&10&10&3&0\\
22&1&5&10&9&2&0 .
\end{array}
\]
These can be read from the anchor lengths in §1 by subtracting each subset degree; their alternating sums are all \(-1\). The last Koszul chain group vanishes at these bidegrees since the leftover degree \((1,v-17)\) is never a column.

We claim that \(\beta_{1,\alpha}=0\) at all four bidegrees for any such \(I\). Choose a monomial \(N\) surviving in the one-dimensional quotient fiber. For any other monomial \(M\), the common-factor case or a decomposition into matching proper multidegrees gives \(M=M_1M_2\), \(N=N_1N_2\), with \(\deg_A M_i=\deg_A N_i\). Both divisors \(N_i\) survive, since \(N\) survives. At each proper degree \(M_i-\lambda_i N_i\) lies in \(I\), allowing \(\lambda_i=0\). Multiplying these two lower-degree relations and telescoping gives \(M-\lambda_1\lambda_2N\) in the ideal generated below \(\alpha\). Those relations span the ideal's fiber. The complete disjoint-support pair census at degree 6 is below; it is obtained by solving \(u_a+u_b+u_c+u_d+u_e=6\) and \(u_b+2u_c+6u_d+8u_e=v\) in nonnegative integers (the four fibers have 8, 9, 9, 8 monomials respectively).
\[
\begin{array}{c|l|l}
v&(m,m')\text{ with disjoint supports, up to order}&\text{proper same-degree divisors}\\\hline
14&\text{none}&\\
16&(c^5d,a^4e^2)&(cd,ae)\\
16&(b^4d^2,ac^4e)&(b^2,ac)\\
16&(b^4d^2,a^4e^2)&(b^2d,a^2e)\\
20&(c^4d^2,b^4e^2)&(c^2d,b^2e)\\
20&(b^4e^2,a^2cd^3)&(b^2,ac)\\
22&\text{none}&
\end{array}
\]
Thus every such pair decomposes and \(\beta_{1,\alpha}=0\). Hence in each indicated bidegree the numerator equality reads \(-1=\beta_{2,\alpha}-\beta_{3,\alpha}+\beta_{4,\alpha}\), yielding at least one third syzygy. Summing gives \(\beta_3\ge4\), exactly as attained by \(J_*\). Together with the automatic \(\beta_0=1\), this proves the sharp componentwise minimum. An immediate general mechanism used here is that non-Graver multidegrees of signed Hilbert numerator \(-1\) force a third syzygy whenever the top Koszul group is absent; the concrete fiber test is what makes that mechanism sharp in the example.

**Independent exact replay.** [The accompanying script](peeva-stillman-toric-betti-sharp-bottom-ideal-replay.js) checks the critical pairs, exact Hilbert numerator, and the two Betti arrays in 66 bidegrees. All 1601 integer elimination pivots are ±1.
