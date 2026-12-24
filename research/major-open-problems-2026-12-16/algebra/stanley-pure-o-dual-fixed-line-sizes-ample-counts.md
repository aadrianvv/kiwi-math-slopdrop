# Stanley's pure-O conjecture for arbitrary fixed line sizes with ample pairwise counts

Let \(p_1,\ldots,p_k\) be distinct fixed positive integers, \(k\ge2\). For a simple rank-three matroid on \(n\) points whose line sizes are exactly \(p_i+1\), let \(B_i\) be their respective numbers and \(\mu_i=(p_i+1)B_i/n\) the mean number of lines of weight \(p_i\) through a point.

**Theorem.** There is a constant \(C\) depending only on the list such that the independence \(h\)-vector of the dual is a pure O-sequence whenever
\[
                            \mu_i\mu_j\ge C n \quad(i\ne j).             \tag{1}
\]
In particular it suffices to have \(B_i\ge C' n^{3/2}\) for every size on the fixed list. There are no parity, coprimality, consecutiveness or representability hypotheses. The construction is combinatorial and works over every field. It does not settle arbitrary rare mixtures or all rank-three duals.

This is a scoped positive case of [Stanley, *Cohen–Macaulay complexes*, 1977, §7, p. 59](https://math.mit.edu/~rstan/pubs/pubfiles/34.pdf#page=9). It uses the stripe and half-slit of the [consecutive-size proof](stanley-pure-o-dual-consecutive-line-sizes.md). The [two coprime odd weights proof](stanley-pure-o-dual-two-coprime-odd-line-weights.md) has stronger sparse-count coverage for that restricted list, and is not superseded. The new ingredient is simultaneous realizability of all weighted stripe totals by independent pair-specific inversion adjustments. Targeted searches did not locate this arbitrary-size ample-count criterion. The usual [rank/corank bounds](https://arxiv.org/abs/1106.2576) do not cover the scope, and [Davis's distinct half-weight and dense-flat results](https://itsdavis.com/solved-conjectures/results/stanley-pure-o-sequence/half/) are not being reproved.

## 1. Target and stripe construction

Put \(s=n-1\), \(r=n-3\), \(C_d(j)=\binom{d-j}{2}_+\), and \(L_d(j)=(d-1-j)_+\); upper arguments below two give zero binomials. The dual independence count in degree \(r-j\) in its \(h\)-vector is the full ternary count less \(\sum_i B_i C_{p_i}(j)\). Indeed, in the face-polynomial sum remove the complements lying on a line and having at least three points. Each of these counts once. The removed polynomial for a line of size \(d+1\) is
\(\sum_{u=3}^{d+1}\binom{d+1}{u}t^{n-u}(1-t)^{u-3}
=t^{n-d-1}\sum_{a=0}^{d-2}\binom{a+2}{2}t^a\);
factor \(t^{n-d-1}\) and multiply by \((1-t)^3\) to check this by the binomial theorem modulo \(t^{d-1}\). The uniform case similarly gives the full ternary count.

Choose a word of stripe periods, with \(a_i\) copies of period \(p_i\), satisfying \(\sum_i p_i a_i=s\). Work on the degree-\(r\) ternary triangle of sites \((x,y)\), \(x,y\ge0,\ x+y\le r\). In a stripe of period \(d\), let \(D\) be the total of later periods. Retain the guard row \(d-1\) and delete on the preceding \(d-1\) rows: \(u\) successive squares of side \(d-1\) starting at horizontal coordinates \(0,d,\ldots,(u-1)d\), and the diagonal tail from \(x=du\), where \(0\le u\le\lfloor D/d\rfloor\). The guard rows and columns preclude crossing components by a full extension triangle. The erosion counts—bases whose entire degree-\(r\) extension triangle is deleted—are
\[
                     (2u+1)C_d(j)+[D-(d+1)u]L_d(j).                     \tag{2}
\]
Indeed the squares contribute \(uL_d(j)^2\); the tail sums \(D-du+L_d(j)-y'\) over \(0\le y'<L_d(j)\). A stripe of period one is just a guard row and contributes zero.

For a fixed odd period \(d\ge3\), a half-integral formal total of the \(u\)'s no greater than the integer total capacity is attained using the half-slit. Allocate its floor and find a stripe with \(D-du\ge d\). In its tail restore the vertical slit \(x=D+d-2-\gamma,\ 0\le y'\le\gamma=(d-3)/2\). Previously eroded bases that hit the slit can hit it by a pure horizontal increment. In coordinates \(v=x-(D+d-2-\gamma-j)\) they are exactly \(0\le v\le j,\ 0\le y'<L_d(j),\ v+y'\le\gamma\). The spare horizontal length makes the left boundary immaterial. Reflection interchanges the two halves of this rectangle since \(j+L_d(j)-1=d-2=2\gamma+1\). Restoring the slit therefore changes (2) by \(-L_d(j)(j+1)/2=C_d(j)-(d+1)L_d(j)/2\), as desired. For \(j\ge d-1\) everything is zero. Even periods will use integral totals.

Let \(D_i\) denote the sum of later-period totals \(D\) over all stripes of type \(i\). We will realize
\[
          D_i^*=\frac{(p_i+1)(B_i-a_i)}2,\qquad
          U_i=\frac{B_i-a_i}{2}.                                        \tag{3}
\]
Taking \(U_i\) as the total of the square counts then zeroes the linear coefficient in (2) and gives coefficient \(B_i\) on \(C_{p_i}\). The deleted set made this way yields the wanted pure order ideal of divisors of the remaining top sites. The extension triangle includes all choices of the third exponent; the guard rows ensure the top complement is nonempty.

## 2. Bounded rounding with every necessary congruence

Write \(g=\gcd_i p_i\). Pair incidence gives
\[
      \sum_i p_i\mu_i=s,\qquad
      \sum_i p_i(p_i+1)B_i=s(s+1).
\]
Thus \(E=s-\sum_i p_i B_i=\sum_i p_i^2 B_i-s^2\) is a multiple of \(g^2\). If \(g\) is even then it is a multiple of \(2g^2\): the quotient on the right modulo two is
\(\sum_i(p_i/g) B_i-s/g=-E/g\equiv0\pmod2\).
Set \(m_i=g\) for odd \(p_i\) and \(m_i=2g\) for even \(p_i\). The gcd of the adjustment coefficients \(p_i m_i\) is \(g^2\) when \(g\) is odd and \(2g^2\) when \(g\) is even. In the first case no odd prime divides all \((p_i m_i)/g^2\), and some \(p_i/g\) is odd, with \(m_i=g\) there. In the second case the normalized coefficients after division by \(2g^2\) are the coprime-as-a-list \(p_i/g\).

First round each \(\mu_i\) to a nearest integer congruent to \(B_i\) modulo \(m_i\). The resulting weighted-sum error is bounded in terms of the list and is divisible by this adjustment gcd, by the calculation of \(E\). Correct it using one fixed Bézout vector for the list of adjustment coefficients. This gives
\[
             \sum_i p_i a_i=s,\qquad |a_i-\mu_i|\le K_0,\qquad
                         a_i\equiv B_i\pmod{m_i},                         \tag{4}
\]
with \(K_0\) depending only on the list. The totals \(D_i^*\) of (3) are now multiples of \(g\); for even \(p_i\), \(U_i\) is integral. Under (1) with large \(C\), every \(\mu_i\ge C\) because \(\mu_j\le n\), so all \(a_i\) are positive and \(a_i\ge\mu_i/2\).

## 3. Simultaneous integer inversion adjustment

For a stripe word define \(I_{ij}\) as the number of ordered pairs with type \(i\) before type \(j\); \(I_{ij}+I_{ji}=a_i a_j\). Then
\[
 D_i=p_i\binom{a_i}{2}+\sum_{j\ne i}p_j I_{ij},\qquad
  \sum_i p_iD_i=\frac{s^2-\sum_i p_i^2 a_i}{2}=\sum_i p_i D_i^*.           \tag{5}
\]
The last equality follows from pair incidence and (4).

Take \(r_i=\lfloor a_i/[4(k-1)]\rfloor\). For every unordered pair \(i,j\), reserve a block of \(r_i\) letters \(i\) and \(r_j\) letters \(j\), with internal inversion count \(\lfloor r_i r_j/2\rfloor\). Write these distinct blocks in any order at the start of the word and their full reverse sequence at its end. There are enough copies because type \(i\) spends \(2(k-1)r_i\le a_i/2\) letters. Use the remaining letters palindromically except for a middle list with at most one copy of each type (the odd leftover). For each \(i,j\), every pair of occurrences not both in that middle list is paired by reflection with one of opposite order. Thus the baseline \(I_{ij}\) differs from \(a_i a_j/2\) by at most \(1/2\).

Write \(D_i^0\) for baseline totals and \(x_i=(D_i^*-D_i^0)/g\). These are integers by (3)–(4) and (5), and
\[
       D_i^0=\tfrac12 a_i(s-p_i)+O(1),\qquad
       D_i^*-D_i^0=\tfrac n2(\mu_i-a_i)+O(1)=O(n)
\]
uniformly with constants depending on the list. Write \(v_i=p_i/g\) and choose fixed integers \(w_i\) with \(\sum v_i w_i=1\). By (5), \(\sum_i v_i x_i=0\). The antisymmetric integer array
\[
            \eta_{ij}=x_iw_j-w_i x_j,\qquad
                       \sum_j v_j\eta_{ij}=x_i                            \tag{6}
\]
expresses the exact changes needed as pair transfers, each of size \(O(n)\).

In the start block for \(i<j\), increase \(I_{ij}\) by \(\eta_{ij}\), leaving the mirrored end block unchanged. Every integer between zero and \(r_i r_j\) is available for that block's inversion count: prescribe a nonincreasing list of the numbers of \(j\)'s after the successive \(i\)'s. These changes do not affect inversions against external letters, hence are independent for distinct pairs. For large \(C\) in (1), \(r_i\ge a_i/[8(k-1)]\) and the capacity \(r_i r_j\ge \mu_i\mu_j/[256(k-1)^2]\) is enough to move either way from the baseline by each \(O(n)\) amount in (6). The new \(D_i\)'s are exactly \(D_i^*\).

## 4. Square-count capacity and examples

The sum of stripe capacities \(\lfloor D/p_i\rfloor\) of type \(i\) is at least \(D_i^*/p_i-a_i\). By (4), for large enough \(C\) one has \(\mu_i\ge a_i/2\) and \(n\ge 2(p_i+1)(2p_i+1)\), since (1) also implies \(n\ge C\). Hence
\[
       D_i^*=\frac{n\mu_i-(p_i+1)a_i}{2}
                    \ge a_i p_i(p_i+1).
\]
In particular the capacity is at least \(D_i^*/(p_i+1)=U_i\ge0\). For each type with period at least two allocate the integer square counts up to their capacities, and use the half-slit where needed. Period one needs no allocation because both its terms in (2) are zero. By (3) the summed erosion count is exactly \(\sum_i B_i C_{p_i}(j)\) at every \(j\). This proves the theorem.

For unbounded examples with arbitrarily many distinct nonconsecutive sizes, fix different positive exponents \(b_1,\ldots,b_k\) and a prime \(\ell\). Start with an affine geometry over \(\mathbb F_{\ell^b}\), where \(b\) is a common multiple of the \(b_i\)'s. Partition the ambient lines into \(k\) classes of asymptotically positive fractions. On each line in class \(i\), replace that line by the lines of \(\operatorname{AG}(b/b_i,\ell^{b_i})\) on its point set (any bijection is valid). Every pair still lies on exactly one line. The induced pairwise balanced design has line sizes \(\ell^{b_i}\), and each size has \(\Theta(n^2)\) lines as the ambient dimension grows. This only illustrates nonvacuity; the theorem uses no geometric realization.
