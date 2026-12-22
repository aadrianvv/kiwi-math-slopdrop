# A polylogarithmic lower bound for sums of two palindromes in every base

**Theorem.** Fix an integer base \(g\ge 2\). Let \(A_g(X)\) count positive integers at most \(X\) that are sums of two positive base-\(g\) palindromes. Then
\[
 A_g(X)\gg_g \frac{X}{\log X}
\]
for all sufficiently large real \(X\). More precisely, at each sufficiently large scale, two prescribed digit lengths whose difference is \(O_g(\log\log X)\) suffice.

**Scope and antecedents.** Cilleruelo–Luca–Baxter [*Every positive integer is a sum of three palindromes*, Theorem 1.3 and §5.1](https://arxiv.org/pdf/1602.06208#page=39) prove \(A_g(X)\gg_g X\exp(-C_g\sqrt{\log X})\) by bounding the worst fiber through a block-carry enumeration. [Zakharov, *Most integers are not a sum of two palindromes*, Theorem 1 and the sentence immediately following](https://doi.org/10.1017/S0305004124000276), with [author PDF](https://arxiv.org/pdf/2402.10808#page=2), proves \(A_g(X)\ll_g X/(\log X)^c\) and explicitly asks to close this gap. This settled the density question [Green Problem 95](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=44). The new lower bound puts both estimates on the polylogarithmic scale, not at matching logarithmic exponents; in particular it does not claim the asymptotic order is exactly \(X/\log X\). Search for a sharper prior lower bound in the original problem, including the exact logarithmic scale, digit reversal and fixed-length sumsets, found no match. Zero is not used as a summand.

## 1. A simultaneous near-injectivity lemma for digit trees

Write \(G=g^R\) and \(D=g^d\), where \(R,d\) are positive integers. Order the \(R\)-digit words, allowing leading zeros, as the integers in \(I=[0,G)\cap\mathbb Z\). Their prefix intervals at depth \(j\) have length \(\ell_j=G/g^j\). Let \(F:I\to I\) be any permutation preserving prefix equivalence at every depth, i.e. any automorphism of the rooted \(g\)-ary tree on the words.

There is a set \(U\subset I\) with
\[
 |I\setminus U|\le \frac{2gR}{D}G
 \tag{1}
\]
such that each \(u\in U\) has a singleton fiber for \(x\mapsto Dx+F(x)\). The same \(U\) works for *every* such \(F\).

Indeed, if distinct \(u,v\) have equal image and their first different digit is at depth \(j\), then \(F(u),F(v)\) lie in the same parent interval of length \(g\ell_j\). Consequently
\[
 |u-v|=\frac{|F(u)-F(v)|}{D}< w_j:=\frac{g\ell_j}{D}.
\]
The two original integers straddle an integer boundary between consecutive depth-\(j\) intervals. For a boundary \(b\), the lower integer must satisfy \(b-u<w_j\) if it is \(u\), and the upper integer must satisfy \(u-b+1<w_j\) if it is \(u\). If \(w_j\le1\) no pair occurs; otherwise there are at most \(w_j\) integer possibilities on each side in these inequalities. Remove these possibilities at all depth-\(j\) boundaries and all \(j\). There are fewer than \(g^j\) boundaries at depth \(j\), so this removes at most \(\sum_{j=1}^R 2w_j g^j=2gRG/D\) integers. No carry assumptions on \(F\) are required.

Let \(r_b(x)\) denote reversal of the length-\(b\) base-\(g\) word for \(0\le x<g^b\). For every integer \(S\), the map
\[
 F_S(u)= r_R\!\left((S-r_R(u))\bmod G\right)
 \tag{2}
\]
is such an automorphism: reversal interchanges equal prefixes of length \(j\) and congruence modulo \(g^j\), and \(x\mapsto S-x\) modulo \(G\) preserves those congruences in both directions. The representative after taking “mod” in (2) belongs to \([0,G)\).

## 2. Two lengths and bounded ambiguity

Take \(D/g\le C<D\), \(0\le A<G\), and \(G/g\le B<G\), all integers. Use the two palindromes
\[
 \begin{aligned}
 P(C,A)&=g^{2R+d}C+g^{R+d}A + D r_R(A)+r_d(C),\\
 Q(B)&=g^{R+d}B+r_R(B).
 \end{aligned}
\]
The words are \(C\,A\,r_R(A)\,r_d(C)\) and \(B\,0^d\,r_R(B)\), of lengths \(2R+2d\) and \(2R+d\), respectively. Here the shorter internal zero string really has length \(d\), \(A\) is padded to length \(R\), and the leading digits of \(C\) and \(B\) are nonzero. Thus these are genuine positive palindromes, with no reliance on leading-zero conventions for the full numbers. Every sum is less than \(2G^2D^2\).

Write \(S=A+B\) and \(H=GC+S\). The sum has the form
\[
 N=DG H + L,\qquad L=D r_R(A)+r_R(B)+r_d(C).
\]
We have \(0\le L\le DG+G-2<2DG\). Hence given \(N\) there are at most two possible \(H\). For each \(H\) there are at most two possible \(C\) since \(0\le S\le 2G-2\). At fixed \(H,C\), the data \(N\) fix \(S\) and \(L-r_d(C)\). Put \(u=r_R(A)\). A valid \(B\) equals \(S-A\in[0,G)\), so \(r_R(B)=F_S(u)\); the observation is exactly \(Du+F_S(u)\).

Restrict \(A\) to the set with \(r_R(A)\in U\), with \(U\) from (1). For each \(H,C\), if a representation from this restricted family exists, it is unique by the singleton-fiber property, regardless of how many representations in other families the same integer may have. Thus each output has at most four restricted representations. Provided \(D\ge 8gR\), the restricted family contains at least \(\tfrac34 G\) choices of \(A\), along with \((1-1/g)D\) choices of \(C\) and \((1-1/g)G\) choices of \(B\). We obtain at least
\[
 \frac{3}{16}(1-1/g)^2 G^2D
 \tag{3}
\]
distinct sums below \(2G^2D^2\).

## 3. All scales

For each \(R\ge1\), take \(d_R=\lceil\log_g(8gR)\rceil\), \(D_R=g^{d_R}\), and \(X_R=2g^{2R}D_R^2\). Then \(8gR\le D_R<8g^2R\) (a nonstrict upper bound would also suffice), and the ratio \(X_{R+1}/X_R\) is at most \(g^4\) since \(d_{R+1}-d_R\le1\). For any sufficiently large \(X\) choose the largest \(R\) with \(X_R\le X\). It satisfies \(X_R>X/g^4\) and \(R\le (\log X)/(2\log g)\). Therefore (3) gives
\[
 A_g(X)\ \ge\ \frac{3}{32}(1-1/g)^2\frac{X_R}{D_R}
 \ \gg_g\ \frac{X}{\log X}.
\]
The digit-length difference at this scale is \(d_R=O_g(\log\log X)\). The uniformly shared good set in (1), rather than a worst-case enumeration of all carry vectors, is what allows such a short difference of lengths.
