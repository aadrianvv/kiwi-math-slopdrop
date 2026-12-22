# Sharp counts of fully unlabelled self-transpose incidence matrices

Let \(S_{01}(n)\) denote the number of classes of zero–one incidence matrices with \(n\) ones, no zero rows or columns, up to independent row and column permutations, whose class is invariant under transpose. Let \(S_{00}(n)\) impose additionally that no rows or columns are repeated. These are the definitions in [Cameron–Prellberg–Stark, *Asymptotics for Incidence Matrix Classes* (2006), §4, published p. 13](https://webspace.maths.qmul.ac.uk/t.prellberg/papers/pub051.pdf#page=13). The authors give a sharp equivalent for their fully labelled \(S_{11}\) in Proposition 4.2, but leave the fully unlabelled \(S_{01}\) and \(S_{00}\) without equivalents.

**Theorem.** Write \(B_n\) for the \(n\)-th Bell number, \(I_n\) for the number of involutions in \(S_n\) (including the identity), and \(w_n=W(n)\) for the positive root of \(w_ne^{w_n}=n\). Then
\[
 \boxed{\displaystyle S_{00}(n)\sim S_{01}(n)
    \sim \frac{B_n I_n}{n!}
           \exp\!\left(-w_n-\frac14 w_n^2\right).}
\tag{1}
\]
This sharpens the \(S_{00},S_{01}=o(F_{0101})\) statement in our [line-graph and incidence-matrix companion](cameron-line-graph-enumeration-unlabelled-and-bipartite.md). “Self-transpose” throughout means a transpose-fixed class, not necessarily a class known in advance to have a symmetric representative. A focused search under both formulations found the source’s labelled result and its open remark, but not (1).

## 1. Coset Burnside and padding

A transpose-fixed class is square, so fix its number of rows and columns \(k\). For \(H=S_k\times S_k\), acting by independent row and column permutations, the number of \(H\)-orbits fixed by transpose \(\tau\) equals
\[
 \frac1{(k!)^2}\sum_{a,b\in S_k}|\operatorname{Fix}((a,b)\tau)|.
\tag{2}
\]
Indeed a fixed orbit contributes, for each matrix in it, a coset of its stabilizer, giving \(|H|\) fixing pairs in total; other orbits contribute none. These counts act on matrices with exactly \(n\) ones and no zero rows or columns. Conjugating \((a,b)\tau\) by \((1,b^{-1})\) gives \((ab,1)\tau\); in cell coordinates the latter acts as
\[
 g_c(i,j)=(c(j),i),\qquad c=ab .
\]
Each \(c\) comes from \(k!\) pairs, so (2) reduces to \(k!^{-1}\sum_c|\operatorname{Fix}(g_c)|\).

When a matrix is fixed by \(g_c\), its occupied rows and occupied columns have the same index set (row \(i\) is carried to column \(i\)); this set is \(c\)-invariant, since \(g_c^2(i,j)=(c(i),c(j))\). In the sum over \(k\), permit zero rows and columns only at indices fixed by \(c\). Removing all of them then gives exactly the no-zero-row, no-zero-column object. Conversely adding \(j\) simultaneous zero rows and columns at fixed indices in a larger label set contributes \(1/j!\) after choosing the original index set and dividing by \(k!\). Thus the padded sum is exactly \(eS_{01}(n)\). This also applies if we restrict to matrices with specified occurrences of repeated *nonzero* rows or columns.

## 2. The identity in the reduced sum

For \(c=1\), fixed matrices are symmetric. On the fixed indices a diagonal one has weight one and an off-diagonal symmetric pair weight two. The identity contribution \(Y_n\) to the padded sum is therefore
\[
 Y_n=\sum_{f\ge0}\frac1{f!}\sum_{t+2j=n}
                    \binom ft\binom{\binom f2}j.
\tag{3}
\]
For positive \(f\) and an admissible choice of cells, the summand before \(1/f!\) equals \(f^n/(t!2^j j!)\) times
\[
 D(f,t,j)=\frac{(f)_{\underline t}}{f^t}
  (1-1/f)^j
  \frac{(\binom f2)_{\underline j}}{(\binom f2)^j} .
\tag{4}
\]
Always set the factor to zero when the relevant binomial coefficient vanishes. When \(n=0\) the universal empty choice has factor one. Write \(J_n=B_n I_n/n!\). Dobiński’s identity and the elementary involution formula show that
\[
 Y_n=eJ_n\,\mathbb E D(F_n,T_n,(n-T_n)/2),
\]
where \(F_n\) has the Stam distribution \(e^{-1}f^n/(B_n f!)\) and \(T_n\) is, independently, the number of fixed points in a uniform involution on \(n\) points. Indeed the mass of \(T_n=t\) is proportional to \(1/(t!2^{(n-t)/2}((n-t)/2)!)\), for \(t\equiv n\bmod2\).

The companion’s saddle bound gives \(F_n=(n/w_n)(1+O(n^{-1/4}))\) off an event of probability \(O(e^{-c\sqrt n})\). Also \(T_n=\sqrt n+O(n^{3/8})\) off an event of probability \(O(e^{-c n^{1/4}})\). For the latter bound, the ratio of successive parity weights (at \(t+2\) and \(t\)) is \((n-t)/((t+1)(t+2))\). Put \(u=\sqrt n\), \(h=n^{3/8}\). Starting at \(t\ge u+h/2\), all ratios are at most \(\exp(-c h/u)\); at \(t\le u-h/2\) all ratios are at least \(\exp(c h/u)\), for large \(n\). Comparing each tail weight to the largest weight, the interval of at least \(h/5\) such parity steps gives a factor \(e^{-c h^2/u}\); summing at most \(n+1\) terms proves the bound after reducing \(c\). The estimates on the ratios follow directly by substituting the displayed endpoints, since \(h/u\to0\) and \(h\to\infty\).

On the product of these two high-probability sets, the logarithms of the three factors in (4) are, respectively,
\[
 -t(t-1)/(2f)+o(1)=-w_n/2+o(1),\quad
 -j/f+o(1)=-w_n/2+o(1),\quad
 -j(j-1)/(f(f-1))+o(1)=-w_n^2/4+o(1).
\]
All errors are uniform, since \(t\asymp\sqrt n\), \(j=(n-t)/2\) and \(f\asymp n/w_n\); the logarithmic remainders are bounded by constants times \(t^3/f^2+j/f^2+j^3/f^4=o(1)\). With
\[
 q_n=\exp(-w_n-w_n^2/4),
\]
the complementary tails are \(o(q_n)\) and \(0\le D\le1\). Hence
\[
 Y_n\sim eJ_n q_n .
\tag{5}
\]

## 3. The nonidentity reduced terms are negligible

Fix the cycle type of \(c\), with \(f\) fixed indices and \(a>0\) moved indices. For a \(g_c\)-invariant cell set let \(s\) count occupied cells touching a moved index. There are no inactive moved indices in the padded sum, so \(a\le s\) (each moved row has an occupied cell). **Every cell touching a moved index has \(g_c\)-orbit length at least three:** \(g_c^2(i,j)=(c(i),c(j))\ne(i,j)\). This includes the case where one or both indices are in 2-cycles of \(c\); such a cell still cannot have orbit length one or two. Accordingly \(s\ge3\).

The available moved-touching cell orbits number at most \(2af+a^2\le C s(f+s+1)\). At most \(\lfloor s/3\rfloor\) of them can be occupied. The number of ways to choose them is at most \((C(f+s+1))^{s/3}\): if there are \(M\ge\lfloor s/3\rfloor\) orbits, sum \(\binom M i\le(eM/i)^i\) up to \(\lfloor s/3\rfloor\), absorbing the number of choices of \(i\) into \(C^{s/3}\); otherwise use \(2^M\). This overcounts configurations when necessary. The remaining \(m=n-s\) occupied cells have both indices fixed and form a symmetric matrix exactly of the kind counted by (3).

After dividing by the ground-index factorial, the weight of cycle types with specified \(f\) and specified moved count \(a\), summed over the nontrivial cycles, is at most \(1/f!\): the remaining factor is the fraction of permutations of \(a\) points having no fixed point. Summing over \(a\le s\), as in the ordinary Burnside estimate of the companion, bounds the nonidentity term for a given \(s\) by
\[
 C(s+1)J_m\,
      \mathbb E\!\left[(C(F_m+s+1))^{s/3}D(F_m,T_m,(m-T_m)/2)\right].
\tag{6}
\]
All expectations use the product law in §2. The expectation without \(D\) is at most \((C'n)^{s/3}\), by the bound \(\|F_m\|_p\le m+\lceil p\rceil\) from the Bell moments; the same argument works for the doubled moment in Cauchy–Schwarz.

For consecutive \(J\)'s,
\[
 \frac{J_{j-1}}{J_j}
 =\frac{B_{j-1}}{B_j}\frac{j I_{j-1}}{I_j}
 \le\frac{C\log(j+1)}{\sqrt j}\qquad(j\ge1).
\]
The second factor is \(\mathbb E T_j=O(\sqrt j)\), by marking one fixed point and by the concentration in §2; the first is at most \(C\log(j+1)/j\) by the Stam saddle, with all bounded indices absorbed in \(C\). Consequently \(J_{n-s}/J_n\le(C\log n/\sqrt n)^s\) by \((n)_{\underline s}\ge(n/e)^s\). For \(s\ge12\log n\), the total of (6) divided by \(J_n\) is at most
\[
 \sum_{s\ge12\log n} C(s+1)\left(C\log n/n^{1/6}\right)^s
 =o(q_n),
\]
since the sum is \(\exp(-(2-o(1))\log^2 n)\). For \(3\le s<12\log n\), the product saddle at \(m=n-s\) has \(D\le(1+o(1))q_n\) uniformly by §2 (and \(w_m-w_n=O(\log n/n)\)). The complement costs at most \((C'n)^{s/3}e^{-c n^{1/4}/2}\) by Cauchy–Schwarz, which is \(o((C'n)^{s/3}q_n)\) uniformly. Summing (6) in this range gives
\[
 O(J_n q_n)\sum_{s\ge3} C(s+1)(C\log n/n^{1/6})^s=o(J_n q_n).
\]
Together with (5) and the exact factor \(e\) from padding this proves the equivalent for \(S_{01}\).

## 4. Forbidding repeated rows or columns

In a fixed transpose class with a repeated row, take any labelled realization and a row-only transposition \(h=(\gamma,1)\) of two equal nonzero rows. It fixes the matrix. Left multiplication by \(h\) injects fixing side-swaps \(g=(a,b)\tau\) with \(g^2=1\) (i.e. \(ab=1\)) into fixing side-swaps \(hg\) whose square is not the identity (the row product is \(\gamma ab=\gamma\)). Thus at least half of that class’s contribution to (2) occurs in the nonidentity reduced sum. The same holds with a column-only interchange if a column is repeated. This applies before padding and is consistent with padding at fixed empty indices, which simply multiplies the corresponding total by \(e\). Since the nonidentity reduced sum is negligible, all classes with repetitions together are negligible, proving the equivalent for \(S_{00}\).