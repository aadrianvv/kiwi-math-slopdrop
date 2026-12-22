# An Artinian almost complete intersection need not be unimodal

Over any field \(k\), the standard graded four-variable algebra
\[
 R=k[x,y,z,w]/(x^{13},y^6,z^{10},w^6,xy+zw)
\]
is an Artinian almost complete intersection. Its Hilbert function has consecutive entries \(H_{10}=70,\ H_{11}=68,\ H_{12}=69\). More generally, there are examples over every field and in every fixed codimension at least four, with an unbounded strict dip already between three consecutive ranks in codimension four. This gives a negative answer to [Migliore–Miró-Roig–Nagel, *Monomial ideals, almost complete intersections and the weak Lefschetz property*, Question 8.2(3)](https://arxiv.org/pdf/0811.1023#page=26) (2008 preprint, 2011 journal version). The question explicitly distinguishes the unrestricted clause (3) from the three-variable scope of clause (2).

The extra generator here is a binomial, not a monomial: [the separate monomial theorem](migliore-miro-roig-nagel-monomial-almost-complete-intersection-unimodality.md) shows that in the monomial subclass unimodality always holds. The original paper's differently shaped binomial deformation \(x_1\cdots x_{r-1}(x_1+x_r)\) has the *same* Hilbert function as its corresponding monomial example by Lemma 5.1, so it is not such a counterexample. Likewise the prior results on failures of Lefschetz properties are not failures of unimodality. [Ragusa–Zappalà, Theorem 2.8](https://arxiv.org/abs/1003.4106) establish unimodality for the Hilbert functions of codimension-three Artinian almost complete intersections in their setting. This is a result about Hilbert sequences, not a claim that the algebras themselves have the weak Lefschetz property. No new ternary or minimality conclusion is claimed.

## 1. A four-cap Hilbert count

For \(a\ge b\ge1,\ c\ge d\ge1\), put \(P_i(z)=1+z+\cdots+z^i\) for \(i\ge0\). The Hilbert series of the quotient by \(x^{a+1},y^{b+1},z^{c+1},w^{d+1},xy+zw\) (using a separate formal series indeterminate \(t\)) is
\[
 H(t)=\sum_{u=0}^{\min(b,d)}
 t^{2u}(P_{a-u}(t)+P_{b-u}(t)-1)(P_{c-u}(t)+P_{d-u}(t)-1). \tag{1}
\]
Indeed, in \(k[x,y]/(x^{a+1},y^{b+1})\), multiplication by \(X=xy\) partitions the monomial basis into disjoint strings. The first monomial of a string is either \(x^i\), \(0\le i\le a\), or \(y^j\), \(1\le j\le b\). Starts from which at least \(u\) further multiplications survive are exactly \(0\le i\le a-u\) or \(1\le j\le b-u\), so their start-degree polynomial is \(P_{a-u}+P_{b-u}-1\). Similarly the second pair is a direct sum of strings for \(Y=zw\). The tensor product of lengths \(\ell,m\) is a shifted copy of \(k[X,Y]/(X^\ell,Y^m)\) as a graded \(k[X,Y]\)-module with \(\deg X=\deg Y=2\). Quotienting by multiplication by \(X+Y\) on this summand is \(k[X]/(X^{\min(\ell,m)})\) with the same shift. Thus each matched pair of starts contributes \(t^{2u}\) exactly for the surviving common indices \(u\), proving (1) in every characteristic.

The pure powers are each indispensable among these five generators: set all but the variable in question to zero, so \(xy+zw\) and every other pure power vanish. The binomial is not in the pure-power ideal, as each of its terms survives there. Thus they form a minimal set of five generators; the pure powers make the quotient finite, and it has four degree-one generators. For \((a,b,c,d)=(12,5,9,5)\) the six \(u\)-summands of (1) give the following three coefficients, obtained by multiplying the two explicit interval polynomials:
\[
\begin{array}{c|rrrrrr|r}
j\backslash u&0&1&2&3&4&5& H_j\\\hline
10&21&18&14&10&6&1&70\\
11&19&17&14&10&6&2&68\\
12&18&16&14&11&7&3&69 .
\end{array}
\]

## 2. Arbitrarily deep dips, and arbitrary fixed higher codimension

Set \(a=c=A=2B-k,\ b=d=B\), where \(B\ge6\) and \(0\le k<B-1\). Since \((1-t)(P_{A-u}+P_{B-u}-1)=1+t-t^{A-u+1}-t^{B-u+1}\), (1) gives
\[
 (1-t)^2H(t)=(1+t)^2P_B(t^2)
 -2(1+t)P_B(t)(t^{A+1}+t^{B+1})
 +(B+1)(t^{2A+2}+2t^{A+B+2}+t^{2B+2}). \tag{2}
\]
Write \(\Delta H_j=H_j-H_{j-1}\), which sums the coefficients of (2) through rank \(j\). For \(A+1\le j\le2B+1\), the prefix of \((1+t)^2P_B(t^2)\) is \(2j+1\); the \((1+t)P_B(t)\) prefixes after subtracting their respective shifts \(A+1,B+1\) are \(2(j-A-1)+1\) and \(2(j-B-1)+1\). No last-term spike has yet appeared. Thus \(\Delta H_j=4(A+B)+5-6j\) in this interval. For \(2B+2\le j\le A+B+1\), the first prefix is \(4(B+1)\), exactly canceled by the full shifted \(B+1\) term; the \(2B+2\) spike is present, and no other spike has yet occurred. Consequently \(\Delta H_j=B+3+4A-4j\) in this interval. In particular
\[
 \Delta H_{2B+1}=-4k-1,\qquad \Delta H_{2B+2}=B-4k-5.
\]
Choosing \(k=\lfloor B/8\rfloor\) and \(B\to\infty\) makes both strict changes in opposite directions of size \(B/2+O(1)\).

In codimension \(4+m\), add \(m\) variables and their squares to the ideal. Minimality holds by the same restriction-to-an-axis argument, so the resulting ideal has \(5+m\) minimal generators, one more than the codimension. The Hilbert polynomial is multiplied by \((1+t)^m\). Choose \(k=2m,\ B=12m+6\). The displayed formulas then give \(\Delta H_j<0\) for \(2B+1-m\le j\le2B+1\), and \(\Delta H_j>0\) for \(2B+2\le j\le2B+2+m\), since the least positive value is \(1\). These ranges lie in the two formula intervals because \(m\le k\) and \(B\ge k+m+1\). Convolution of the differences with the positive binomial coefficients of \((1+t)^m\) leaves a negative difference at \(2B+1\) and a later positive difference at \(2B+2+m\). This proves the claimed nonunimodality in every such codimension.
