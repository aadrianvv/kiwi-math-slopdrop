# A projective toric ideal need not have the smallest total Betti numbers

Research proof, 19 December 2026. We answer [Peeva–Stillman 2009, Problem 6.4, printed p. 169](https://projecteuclid.org/journals/journal-of-commutative-algebra/volume-1/issue-1/Open-Problems-on-Syzygies-and-Hilbert-Functions/10.1216/JCA-2009-1-1-159.pdf#page=11) negatively, already for a projective monomial curve of codimension three and over every field. The order is on **total** Betti numbers, not on multigraded ones; the authors explicitly distinguish them in [their 2002 paper, §8](https://www.academia.edu/95953527/Toric_Hilbert_schemes) ([published reference](https://doi.org/10.1215/S0012-7094-02-11132-6)). Its Proposition 8.3 proves the positive codimension-two case. The example below answers the 2009 question about the toric ideal itself, not the separate general question whether a different bottom ideal exists.

Let \(S=k[a,b,c,d,e]\) with multidegrees \((1,0),(1,1),(1,2),(1,6),(1,8)\), and let \(P\) be the toric ideal of these five columns. In particular \(P\) is the homogeneous prime of the projective curve parametrized by \([u^8:u^7v:u^6v^2:u^2v^6:v^8]\). The multigraded ideal
\[
  J=(ac,\ cd,\ a^2d-c^3,\ a^2e,\ c^2e-ad^2,\ d^3)
\]
has the same multigraded Hilbert function as \(P\), but
\[
  \boldsymbol\beta^{S}(S/P)=(1,5,8,5,1),\qquad
  \boldsymbol\beta^{S}(S/J)=(1,6,8,4,1). \tag{1}
\]
Thus the third total Betti number strictly decreases. All the calculations below are over the ground field itself; none depend on characteristic. Tensor products additionally give arbitrarily large additive deficits and ratios tending to zero.

## 1. Exact multigraded Hilbert equality

Write \(g=a^2d-c^3\), \(h=c^2e-ad^2\). Adjoin the redundant \(c^4\), obtained from the overlap of \(g\) and \(ac\). In lex order \(e>d>c>a>b\) the seven polynomials have leading monomials
\[
  ac,\ cd,\ a^2d,\ a^2e,\ c^2e,\ d^3,\ c^4.
\]
They form a Gröbner basis. Two monomials need no check and relatively prime leading pairs satisfy the product criterion. The only other cross-pairs, with remainders **before** the indicated further reductions and ignoring overall signs, are:
\[
\begin{array}{c|c|c}
\text{binomial}&\text{monomial partner}&\text{remainder and reduction}\\ \hline
g&ac,\ cd&c^4\to0\\
g&a^2e&c^3e\to acd^2\to0\\
g&d^3&c^3 d^2\to0\\
h&ac&a^2d^2\to c^3d\to0\\
h&cd&ad^3\to0\\
h&a^2e&a^3d^2\to ac^3d\to0\\
h&c^4&ac^2d^2\to0 .
\end{array}
\]
The two binomial leading monomials are relatively prime.

Thus the standard monomials are arbitrary powers of \(b\) times exactly
\[
 a^u\ (u\ge0),\qquad
 a^\epsilon d^i e^j\ (\epsilon=0,1,\ 0\le i\le2,\ j\ge0,\ i+j>0),\qquad
 ce^j\ (j\ge0),\ c^2,\ c^3.
\]
For a bidegree \((N,S')\) write \(w=S'-N\). The letters \(a,b,c,d,e\) then contribute \(-1,0,1,5,7\) to \(w\). The displayed non-\(b\) monomials give one anchor for every integer \(w\). For \(w\le0\) the anchor is \(a^{-w}\), of shortest possible length. For \(w=7q+r>0\), \(0\le r\le6\), those anchors and lengths are
\[
\begin{array}{c|c|c}
 r&\text{anchor}&\text{length}\\ \hline
0&e^q&q\\
1&ce^q&q+1\\
2&c^2\ (q=0),\ ad^2e^{q-1}\ (q\ge1)&q+2\\
3&c^3\ (q=0),\ d^2e^{q-1}\ (q\ge1)&3\ (q=0),\ q+1\ (q\ge1)\\
4&ade^q&q+2\\
5&de^q&q+1\\
6&ae^{q+1}&q+2 .
\end{array}
\]
Every such length is minimum among *all* monomials, not just standard ones: the lower bound is \(\lceil w/7\rceil\), and for residues \(2,4,6\) attaining that bound would require a total deficit \(5,3,1\), respectively, below the maximum \(7(q+1)\), impossible using individual deficits \(8,7,6,2,0\). For the lone remaining exception \(w=3\), no one or two of the allowable letters sum to 3. Therefore a bidegree occurs in the semigroup exactly when its length \(N\) is at least the anchor length. In that case the anchor times the unique filling power of \(b\) is its unique standard monomial. This is precisely the multigraded Hilbert function of \(S/P\).

## 2. Toric Betti numbers

Let \(S_0=k[a,c,d,e]\), and set \(T_0=k[x^4,x^3y,xy^3,y^4]\) as a standard graded quotient of \(S_0\) in that order. The full fourth Veronese \(U\) of \(k[x,y]\) differs from \(T_0\) only in degree one, by the class of \(x^2y^2\). Indeed degree two already contains every exponent \(0,\ldots,8\) of \(y\), and shifting by 0 or 4 proves the same completeness in every higher degree. Consequently
\[
 0\longrightarrow T_0\longrightarrow U\longrightarrow k(-1)\longrightarrow0
\]
is an exact sequence of graded \(S_0\)-modules. The ring \(U\) is free over \(k[a,e]\) with basis \(1,x^3y,x^2y^2,xy^3\) (reduce exponents modulo 4). Its Koszul homology over \(S_0\) is therefore the two-variable Koszul homology of \(U/(a,e)\) with respect to \(c,d\); in particular \(\operatorname{Tor}_i^{S_0}(U,k)=0\) for \(i\ge3\), and its internal degrees are at most \(i+1\). The long exact Tor sequence gives \(\beta_3(T_0)=1\) and \(\beta_i(T_0)=0\) for \(i\ge4\), and all ideal generators of \(T_0\) have degree at most three. There is one quadratic generator (\(10-9\)), and three new cubics (\(20-13-4\), since the multiples by degree-one forms of the single nonzero quadric are independent). Thus \(\beta_1(T_0)=4\) and the alternating sum of ranks gives \(\beta_2(T_0)=4\).

The even-\(v\)-exponent subalgebra generated by \(a,c,d,e\) in \(S/P\) is \(T_0\), with \(x=u^2,y=v^2\). Reducing powers of \(b\) by \(b^2=ac\) is valid, and the two resulting summands have distinct \(v\)-exponent parity, giving \(S/P=T_0[b]/(b^2-ac)\). This monic equation is a nonzerodivisor on \(T_0[b]\). The mapping cone of its multiplication on a minimal resolution is again minimal because its additional matrix entries have positive degree. The Betti polynomial is therefore \((1+t)(1+4t+4t^2+t^3)\), as in (1).

## 3. The competing Betti numbers, by a small symbolic Koszul computation

Put \(R=S_0/J\), interpreting \(J\) in \(S_0\); adjoining the free variable \(b\) preserves the total Betti numbers. Let \(s=c^3=a^2d\) in \(R\). This is nonzero by the Gröbner basis, and all four variables annihilate it. It is the entire irrelevant torsion: in the standard monomial basis of §1 with \(b\) absent, each pure power of \(a\) remains nonzero under arbitrarily long multiplication by \(a\); every other basis element except \(c^3\) does so under multiplication by \(e\). The only case needing a rewrite is \(c^2e^j=ad^2e^{j-1}\) for \(j\ge1\). Distinct standard monomials have distinct bidegrees, so no combination can cancel these tests. Let \(B=R/(s)\), and write \(\ell=a+e\). Its quotient by \(\ell\) is
\[
 \bar B=k[c,d,e]/(ce,cd,e^2d,e^3,ed^2,d^3,c^3).
\]
In particular \(\ell\) is a parameter and is regular on \(B\), which has no irrelevant torsion. The degree-two socle of \(\bar B\) has basis \(c^2,d^2,de,e^2\), and there is no other socle. The Koszul projection removing the regular parameter identifies this basis, times the three-variable exterior generator, with a basis of \(\operatorname{Tor}_3^{S_0}(B,k)\); also \(\operatorname{Tor}_4^{S_0}(B,k)=0\).

It remains to compute the connecting map of \(0\to k s\to R\to B\to0\). Write \(L,C,D,E\) for the four exterior generators corresponding to \(\ell,c,d,e\), respectively, and omit wedge signs. The following chains in the Koszul complex over \(R\) lift the four basis cycles over \(B\). Their differentials, displayed after factoring out \(s\), use only the six defining relations:
\[
\begin{array}{c|l|l}
 z&\text{lift}&s^{-1}\text{ times differential}\\ \hline
c^2&c^2 CDE-c^2 LCD &DE+LD\\
d^2&d^2 CDE-(d^2-c^2)LCD &-LD\\
de &de\, CDE+(d^2-c^2)LCE-(de-ad)LCD & CD+LE\\
e^2&e^2 CDE-ce\,LDE+(de-ad)LCE-(e^2-ae)LCD &-CE .
\end{array}
\]
The last column means those exterior expressions *multiplied* by \(s\), not division in \(R\). For example \(\ell(d^2-c^2)=d^2e\), whereas \(\ell(de-ad)=de^2-s\). The four displayed images are linearly independent over every field in \(\operatorname{Tor}_2^{S_0}(k s,k)\) (its differential is zero). The long exact sequence now gives
\[
 \operatorname{Tor}_3(R,k)\cong\operatorname{Tor}_3(k s,k),
 \qquad
 \operatorname{Tor}_4(R,k)\cong\operatorname{Tor}_4(k s,k).
\]
These have dimensions \(4,1\). The two quadrics and four listed cubics are minimal: the cubics are independent modulo the degree-three monomial multiples of \(ac,cd\). Thus \(\beta_1=6\), and the alternating rank sum (the quotient has rank zero over \(S_0\)) gives \(\beta_2=8\). This completes (1).

## 4. Unbounded deficits in the same class

Take \(r\) disjoint copies of the example and the block-diagonal configuration of their degree columns. The sum of the individual first-coordinate functionals is 1 on every column, so the resulting toric ideal is still projective. Tensor products multiply the multigraded Hilbert functions and multiply the total Betti polynomials. Since (1) has final coefficient 1 in degree four, in homological degree \(4r-1\) the toric and competitor coefficients are \(5r\) and \(4r\). More generally, for fixed \(k\ge1\), the two coefficients in degree \(4r-k\) are
\[
  5^k\binom rk+O_k(r^{k-1})
  \quad\text{and}\quad
  4^k\binom rk+O_k(r^{k-1}).
\]
The leading contributions come from exactly \(k\) factors one degree below the top; all other choices touch at most \(k-1\) factors. The ratio tends to \((4/5)^k\); allowing \(k\) to increase proves that no uniform positive multiplicative lower factor, valid across all homological degrees and all projective configurations, can hold.

Priority scope: the codimension-two theorem of Peeva–Stillman and the coherent-component minimality (by ordinary Gröbner semicontinuity) are prior. For nearby monomial-curve configurations and the general novel components of the toric Hilbert scheme, see [Stillman–Sturmfels–Thomas, *Algorithms for the Toric Hilbert Scheme*, §§1–3](https://arxiv.org/abs/math/0010130); their main five-column example uses \((0,1,2,7,8)\). Noncoherence alone supplies no decrease of the total Betti numbers. A targeted search did not locate the above counterexample or an earlier direct answer to Problem 6.4.

**Independent exact replay.** The accompanying [pure JavaScript certificate](peeva-stillman-toric-minimal-betti-counterexample-replay.js) checks Gröbner critical pairs and the rational Hilbert numerators independently, then computes the Koszul ranks across all 64 possible bidegrees from the two initial ideals. All 1542 integral elimination pivots are ±1, so that replay is independent of the characteristic.
