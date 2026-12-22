# Finite prefix multiplicity versus algebraic approximation for additive sets

Fix positive integers \(h\ge2,\ m\ge1\). For \(A\subseteq\mathbb N_0\) write
\[
 F(x)=\sum_{a\in A} x^a,\qquad A(X)=|A\cap[0,X)|,\qquad
 K_N=\max_{0\le n<N}[x^n]F(x)^h.
\]
Thus \(K_N\) uses ordinary ordered representations allowing repetition. It is measured over the integers, even when approximations below are taken modulo a prime. Put
\[
 C=\binom h{\lfloor h/2\rfloor},\qquad \alpha=\log_C2.
\]
Over a field \(k\) let \(E_N(H)\) be the least total degree of a nonzero polynomial \(P\in k[x,Y]\) with \(P(x,H(x))=0\bmod x^N\). We allow a different polynomial at every precision, with arbitrary coefficients in the field. This is expansion complexity, with indexing from zero. Write \(p=\operatorname{char} k\) in positive characteristic and set \(p=2\) in characteristic zero.

**Theorem.** Suppose \(A(X)\ge c X^\beta\) for all sufficiently large \(X\), with \(c,\beta>0\). As \(N\to\infty\),
\[
 \begin{split}
 K_N^\alpha \log\big(2p(1+E_N(F^m))\big)&\gg_{c,h,m}\log N
             &&(\beta=1/h),\\
 K_N^{2\alpha}\log\big(2p(1+E_N(F^m))\big)&\gg_{c,\beta,h,m}\log N
             &&(\text{any fixed }\beta>0).
 \end{split}                                                     \tag{1}
\]
The starting threshold may also depend on when the growth hypothesis starts. The hypotheses on \(A\) may instead be imposed just for \(N^{1/2}\le X\le N\) for that \(N\), with the same constants. No condition is imposed on the origin or nature of an approximation.

In particular, for an additive basis of order two, the maximum ordered count in the first \(N\) terms times the logarithm of two plus the expansion complexity of those same counts is \(\gg\log N\) over any fixed field. Indeed eventual coverage implies \(A(X)^h\ge \lfloor X\rfloor-O(1)\). A bounded count and any positive power lower growth, including much sparser non-bases, force a power lower bound for expansion complexity of both the support and all convolution powers. Equivalently, under bounded counts, the order of vanishing of every nonzero \(P(x,F^m)\) is bounded by a fixed power of \(1+\deg P\), up to a constant. This is a quantitative obstruction, **not** a proof of the unrestricted Erdős–Turán conjecture: arbitrary high-complexity prefixes remain.

## 1. Width and boxes

For \(M=p^t\) the following finite arguments work in any radix \(p\ge2\) and over any field. For \(S\subset [0,M)\cap\mathbb Z\), write \(r\ge1\) for an upper bound on the ranks of all matrices
\[
         (1_S(u+p^j v))_{0\le u<p^j,\ 0\le v<p^{t-j}},
                   \qquad 0\le j\le t.                         \tag{2}
\]
Deleting an initial or final block of digits by fixing it to a prescribed word does not increase this width: every remaining cut gives a submatrix of an old cut. An intersection of \(b\) sets of width at most \(r\) on the same strings has width at most \(r^b\): at each cut expand the entrywise product of matrices into products of rank-one summands.

Suppose every \(h\)-sum from \(S\) has at most \(K\ge1\) ordered representations. This passes to any single digit block after fixing the other digits; sums are merely dilated and translated. For a varying block of radix length \(L\) (i.e. \(L\) possible words), any such fiber has size at most \(U L^{1/h}\), where \(U=(hK)^{1/h}\), since there are at most \(hL\) possible sums. Also \(S\) cannot contain all corners of a box consisting of two distinct words in each of \(d=1+\lfloor\log_C K\rfloor\) disjoint digit blocks, with all remaining digits fixed. To see this, assign the second word to exactly \(\lfloor h/2\rfloor\) out of \(h\) ordered positions independently in each block. This gives \(C^d>K\) distinct ordered tuples with the same integer sum, regardless of carries.

## 2. Adaptive box extraction at critical size

Assume \(|S|\ge c M^{1/h}\), \(0<c\le1\). Then
\[
                     \log M\ll_{h,c} K^\alpha\log(2pr).          \tag{3}
\]
Define \(c_0=c\), \(R_i=r^{2^i}\), \(c_{i+1}=c_i/(2UrR_i)\), and let \(L_i\) be the least power of \(p\) with \(L_i^{1/h}\ge 2UR_i/c_i\) for \(0\le i<d\). If \(M\ge\prod_{i<d}L_i\), take successive blocks of these sizes starting at the low end.

After \(i\) blocks we maintain two distinct words in each previous block, with a common tail set \(T\) consisting of **all** compatible tails for all \(2^i\) choices. Its size is at least \(c_i M_i^{1/h}\) where \(M_i=M/\prod_{j<i}L_j\). Initially \(T=S\). Split \(T\) as a matrix with rows the next block and columns the remaining tails. Its rank is at most \(R_i\) by the intersection observation. Remove a row basis. At most \(R_i U(M_i/L_i)^{1/h}\le |T|/2\) entries equal to one have been removed, by the fiber bound. The number of occupied rows before removal is at most \(rU L_i^{1/h}\): keep just **one** of the old prefixes instead of requiring all of them, and choose a column basis of the resulting width-\(r\) matrix. Its columns collectively cover every nonempty row, with at most \(U L_i^{1/h}\) ones per column.

It follows that a nonbasis row contains at least \(c_i(M_i/L_i)^{1/h}/(2Ur)\) ones. All these coordinates are covered by the removed basis rows of the **intersection** matrix, so one such row shares at least the fraction \(1/R_i\) of them. These two distinct rows give the next pair of words, and their shared support is exactly the new common tail set. The invariant follows. At stage \(d\) at least one tail remains, contradicting the box prohibition.

Thus \(M<\prod L_i\). Since \(c_i=c(2Ur)^{-i}r^{-(2^i-1)}\), we obtain
\[
 \log M < d\log p+h\left[d\log(1/c)
 +\tfrac{d(d+1)}2\log(2U)
 +\left(2^{d+1}-2+\tfrac{d^2-3d}{2}\right)\log r\right].
\]
This implies (3) since \(2^d\le 2K^\alpha\), \(\log(2U)=O_h(d)\), and \(d^3=O(2^d)\).

## 3. Sparse occupancies

Let \(f_K(t,r)\) be the maximum possible size of \(S\) at width at most \(r\) and cap at most \(K\), for the same \(h,p\) and field. Take it to be zero for \(K<1\). Appending fixed zero digits shows monotonicity in \(t\). If \(t\ge2\) and \(u=\lceil t/2\rceil\), then
\[
 f_K(t,r)\le 2r f_K(u,r)+r^3 f_{K/C}(u,r^2)^2.                 \tag{4}
\]
Indeed split in half and choose a row and a column basis in the original matrix. Delete all basis rows and columns; the deleted entries equal to one cost at most the first term. Any remaining row before the column deletions is supported in the union of the basis rows. The intersection of its support with a basis row has width at most \(r^2\) and cap at most \(K/C\): every ordered \(h\)-sum on the common coordinates lifts in \(C\) ways to a fixed sum by choosing which positions take which of the two row labels. Hence every surviving row has at most \(r f_{K/C}(u,r^2)\) ones. The same holds for columns. A row basis of the surviving matrix covers all nonempty columns, so its number of ones is at most \(r\) times the product of those two bounds.

For any fixed \(\varepsilon>0\), (4) gives
\[
        f_K(t,r)\le p^{\varepsilon t}(2pr)^{O_\varepsilon(K^{2\alpha})}.
                                                                    \tag{5}
\]
For explicit induction, take \(L\ge1\) with \(2^{-L}\le\varepsilon\) and \(0<\varepsilon\le1\). With \(d\) as above set \(D_0=0\) and \(D_d=4D_{d-1}+2^L+2L+6\). Claim the exponent \(D_d\) works. If \(t\le2^L\), use \(p^t\). Otherwise unroll only the first term \(L\) times with \(t_j=\lceil t/2^j\rceil\). The terminal contribution is at most \((2r)^L p^{t_L}\le (2pr)^{L+1}p^{\varepsilon t}\). Each other term, for \(0\le j<L\), is bounded by
\[
  (2r)^j r^3\, p^{2\varepsilon t_{j+1}} (2pr^2)^{2D_{d-1}}
   \le (2pr)^{L+5+4D_{d-1}}p^{\varepsilon t},
\]
using \(2t_{j+1}\le t+1\). The sum of \(L+1\) terms fits in the claimed bound, including the zero lower-cap terms when \(d=1\). Finally \(D_d\ll_\varepsilon 4^d\ll_\varepsilon K^{2\alpha}\).

## 4. Finite-order approximation and section rank

In characteristic zero the homogeneous system for coefficients of a polynomial relation to order \(N\) has integer entries. A nonzero solution gives a rational one of no larger degree, hence a primitive integer one; reducing modulo 2 keeps it nonzero. Likewise, over any field of positive characteristic the system descends to its prime field by linear algebra. Thus work over \(\mathbb F_p\) with a polynomial \(P\) of degree at most \(E=E_N(F^m)\). When \(N\ge1\), \(E\ge1\). Set \(D=mE\). If \(D>N^{1/4}\) both claims (1) are immediate for large \(N\).

Suppose \(D\le N^{1/4}\). Factor \(P(x,Y^m)\), nonzero of total degree at most \(D\). With \(v\) the order at zero, some irreducible factor \(Q\) of degree \(a\ge1\) satisfies \(v(Q(x,F))\ge Na/D\), by the degree-weighted average, counting multiplicities. This includes the case of infinite order. It cannot depend on \(x\) alone. For any nonzero partial derivative \(Q_z\) the resultant \(\operatorname{Res}_Y(Q,Q_z)\) is nonzero of \(x\)-degree at most \(2a^2\) and belongs to the ideal generated by \(Q,Q_z\) in \(\mathbb F_p[x,Y]\), by the Sylvester determinant. Indeed \(Q\) is primitive with positive \(Y\)-degree, and cannot divide its smaller-total-degree partial derivative. As \(Na/D>4a^2+1\) for all large \(N\), we obtain \(v(Q_z(x,F))\le2a^2\). If \(Q_Y=0\), then \(Q_x\ne0\) since the field is perfect and \(Q\) irreducible. But differentiating \(Q(x,F)\) then gives \(v(Q_x(x,F))\ge Na/D-1\), a contradiction.

Consequently \(s=v(Q_Y(x,F))\le2a^2\). By Hensel lifting there exists \(G\in\mathbb F_p[[x]]\) with \(Q(x,G)=0\) and \(v(G-F)\ge Na/D-s\ge N/(2D)\). For clarity, if the residual is nonzero of order \(w>2s\), the Newton correction has order \(w-s>s\); the derivative order stays \(s\) and the residual order goes to at least \(2(w-s)>w\). The corrections converge in the power series ring.

Apply [Adamczewski–Bostan–Caruso, Theorem 2.3](https://arxiv.org/pdf/2601.14920#page=7) in one variable to \(G\) and \(Q\). A space containing \(G\) and invariant under all \(p\)-section operators has dimension at most \((a+1)^2\): the stated Newton region has its nonnegative lattice points in \([0,a]^2\). In the prime field these operators simply take coefficients in one residue class modulo \(p\). Hence for every \(M=p^t\le N/(2D)\), every row in (2) for \(S=A\cap[0,M)\) is the corresponding coefficient prefix of an iterated section of \(G\). Its width is at most \((D+1)^2\). This is a conclusion about a finite approximation, not an assumption that the infinite series is algebraic.

## 5. Finish

If \(p>N^{1/8}\), (1) is immediate. Otherwise take \(M\) the greatest power of \(p\) not exceeding \(N/(2hD)\). For all sufficiently large \(N\),
\[
           N^{1/2}\le N/(2hpD)\le M\le N/(2hD).
\]
Thus \(S\) has size at least \(c M^\beta\) and all its \(h\)-sums are less than \(N\), so use \(K=K_N\). When \(\beta=1/h\), (3) with \(r=(D+1)^2\) gives the first line of (1). In general, (5) with \(\varepsilon=\min(1,\beta/2)\) gives the second line, after taking logs. This proves both inequalities.

## 6. Scope and prior tools

Expansion complexity is the notion of [Diem, §6](https://doi.org/10.1112/S146115701200109X). The quantitative algebraic-series input is specifically Theorem 2.3 of Adamczewski, Bostan and Caruso above; no novelty is attributed here to algebraic series having finite section span. The new argument uses a cap-sensitive finite rank bound and an approximation-to-rank step. There is no hereditary digit closure, bounded automaton, fixed denominator, or rational-coefficient restriction on the approximating polynomials. For example, even a sequence of unrelated approximate relations of degrees \(N^{o(1)}\) at an unbounded sequence of precisions is excluded under polynomial lower growth and bounded multiplicity. A targeted search for the intersection of expansion complexity, Sidon sets, and additive bases did not locate this quantitative statement; priority remains provisional.

Cinna Davis's [multiscale box argument for Erdős problem 158](https://itsdavis.com/solved-conjectures/results/erdos-158-two-representations/boxes/) is related: it also uses product boxes to obstruct bounded representations and obtains a mutual-information lower bound across allowed cuts at most scales for the small caps treated there. The results here concern algebraic approximation and linear ranks, at finite prefixes with general $h$ and caps, and do not imply her every-cut information statement. Davis's [positive-power construction](https://itsdavis.com/solved-conjectures/results/erdos-158-two-representations/power/) also provides examples to which the sparse-growth theorem applies without assuming an additive basis.
