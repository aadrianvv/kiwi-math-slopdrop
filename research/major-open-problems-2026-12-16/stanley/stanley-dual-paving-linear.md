# Stanley’s conjecture for duals of paving matroids at linear circuit shortfall

Research note, 16 December 2026. This strengthens the [quadratic marker packing](stanley-dual-paving-marker.md) to a linear bound in the maximum circuit shortfall. No claim to the general conjecture or to priority clearance.

## 1. Statement

Let \(M=N^*\) be a rank-\(r\) matroid on \(n=r+m\) elements whose dual \(N\) is paving of rank \(m\ge2\), meaning that all its \((m-1)\)-subsets are independent. Assume \(r\ge1\), and let
\[
 W=\max\bigl(\{0\}\cup\{|H|-m:\ H\text{ a hyperplane of }N\}\bigr).
\]
Equivalently \(M\) has girth at least \(r-W\) and \(W\) is the smallest nonnegative such integer. Write \(h_i=[z^i]\sum_{j=0}^r f_j z^j(1-z)^{r-j}\), where \(f_j\) counts independent \(j\)-sets of \(M\), and \(g_i=h_i-h_{i-1}\) with \(h_{-1}=0\).

**Theorem.** The independence \(h\)-vector of \(M\) is a pure O-sequence if either
1. \(g_r\ge0\) (in particular if \(r\le m-2\)), or
2. \(m\ge8(W+1)\), with *no* restriction on \(r\).

The second case allows linear-width \(W\), arbitrarily large \(r/m\), and decreasing \(h\)-vectors at the top, as §5 shows. The usual theorem for [paving matroids](https://arxiv.org/abs/1008.2031) concerns \(M\) paving, not \(N\) paving, and includes the \(W=0\) case here. See [Oh’s relaxed coparking method](https://arxiv.org/abs/2609.17446) and [Davis’s dense conditions](https://itsdavis.com/solved-conjectures/results/stanley-pure-o-sequence/) for other sufficient conditions. The proof below uses no choice of a basis, no compatible coparking fibres and no representability assumption.

## 2. Deficits and a Macaulay calculation

Write \(B_j(d)=\binom{d+j-1}{j}\) for \(j\ge0,\ d\ge1\), and \(B_j(d)=0\) for \(j<0\). We call \(H\) large if \(|H|\ge m\), put \(w_H=|H|-m\), and sum only over large hyperplanes. Two distinct hyperplanes meet in at most \(m-2\) elements, since an \((m-1)\)-subset spans a unique hyperplane. Thus
\[
 \sum_H\binom{m+w_H}{m-1}\le\binom n{m-1}.
 \tag{1}
\]
An \(i\)-set in \(M\) is dependent iff its complement fails to span \(N\). For \(i\le r\) that complement has at least \(m\) elements, so is then contained in a unique large hyperplane. The missing \(i\)-sets are therefore precisely the disjoint contributions of supersets of \(E\setminus H\). Passing from the complete binomial counts to \(h\) gives
\[
 h_i=B_i(m)-\sum_H B_{i-r+w_H}(m),\qquad
 g_i=B_i(m-1)-\sum_H B_{i-r+w_H}(m-1).
 \tag{2}
\]
Indeed with \(t=z/(1-z)\), the corresponding subtraction before multiplying by \((1-z)^r\) is \(t^{n-|H|}(1+t)^{|H|}\), valid through degree \(r\). The complete expression is \((1+t)^n\).

**Macaulay lemma.** Given \(d\ge1\), nonnegative shifts \(u_\nu\), and \(L\ge0\), suppose
\[
 \sum_\nu B_{L-u_\nu}(d)\le B_L(d).
\]
Then up to degree \(L\) there is a family of forbidden monomials in \(d\) variables, closed upward within the truncation, with exactly \(\sum_\nu B_{b-u_\nu}(d)\) in every degree \(0\le b\le L\).

Indeed every individual fraction \(B_{b-u}(d)/B_b(d)\) is nondecreasing in \(b\) by the product formula, so all counts fit. A zero shift forces all other contributions to vanish and the full ideal suffices. Otherwise start with zero forbidden monomials in degree zero. For \(b\ge1\), the minimum upper shadow of \(a\) forbidden degree-\(b\) monomials is
\[
 L_b(a)=B_{b+1}(d)-(B_b(d)-a)^{\langle b\rangle}
\]
by Macaulay’s theorem, with lex prefixes attaining the minimum. The function is subadditive on \(a+a'\le B_b(d)\): apply [Omar León Sánchez, Lemma 2.5(2)](https://arxiv.org/pdf/1703.00509#page=7) to \(B_b(d)-a,\ B_b(d)-a'\) with remaining term \(B_b(d)-a-a'\), using \(B_b(d)^{\langle b\rangle}=B_{b+1}(d)\). A principal ideal generated in degree \(u\) shows \(L_b(B_{b-u}(d))\le B_{b+1-u}(d)\). Summing by subadditivity proves the needed shadow inequalities. The lex prefixes of the specified sizes now give the ideal: the upper shadow of a lex prefix is a lex prefix, as is seen by deleting the last letter from a sorted word.

For the first part of the theorem apply this lemma with \(d=m-1,\ L=r,\ u_H=r-w_H\) to the second formula of (2); the hypothesis is exactly \(g_r\ge0\). If \(U\) is the complementary order ideal and \(x\) a new variable, all \(v x^a\) with \(v\in U,\ \deg v+a\le r\) form a pure order ideal with counts \(h_i\). To see \(g_r\ge0\) when \(r\le m-2\), the ratio
\[
 B_w(m-1)/\binom{m+w}{m-1}=
 \frac{(m-1)(w+1)}{(m+w)(m+w-1)}
 \tag{3}
\]
is nondecreasing for integer \(0\le w\le m-2\) by consecutive comparison. Apply (1) with (3) bounded at \(w=r\).

## 3. Greedy overflow for suffix holes

Use \(d=m-1\) suffix variables, and abbreviate \(P_a=B_a(d)\), with \(P_a=0\) for \(a<0\). In this section \(d\ge2\). For a nonnegative integer \(b\), the minimum upper shadow \(L(b)\) of \(b\) monomials in any degree \(a\) with \(P_a\ge b\) is independent of the ambient degree. Indeed the first \(P_a\) words in lex order in degree \(a+1\) are the lex list from degree \(a\) prefixed by the first variable. For \(b\le P_a\), multiplication by that variable therefore transports the lex prefix and its upper shadow to the corresponding prefix and shadow one degree higher. This includes \(a=0\), and \(L(P_a)=P_{a+1}\).

For \(0\le u,v\le P_a\), the two parts of [León Sánchez, Lemma 2.5](https://arxiv.org/pdf/1703.00509#page=7) give
\[
 L(u)+L(v)\ \ge\
 \begin{cases}
 L(u+v),&u+v\le P_a,\\
 L(P_a)+L(u+v-P_a),&u+v\ge P_a .
 \end{cases}
 \tag{4}
\]
The first line is §2. For the second, apply part (1) to \(P_a-u,\ P_a-v\). The case \(a=0\) is immediate as well.

Here is the resulting allocation rule. Suppose finitely many nonnegative integers \(b_j\) are at most a capacity \(P_{a_1}\). Redistribute their sum into capacities \(P_{a_1}\le P_{a_2}\le\cdots\), filling each in turn until all mass is assigned. If the resulting entries are \(u_i\), then
\[
 \sum_i L(u_i)\le \sum_j L(b_j).
 \tag{5}
\]
Indeed accumulate the first bin one entry at a time using (4). When a bin fills, the remainder from the last entry, as well as every unused original entry, is at most the next capacity. Continue until the total is exhausted. This argument does not require actual disjoint placement of the shadows giving the initial counts.

Define, for depth \(0\le s\le W\),
\[
 D_s=\sum_H B_{w_H-s}(m),\qquad
 E_s=\sum_H P_{w_H-s}=D_s-D_{s+1},
\]
putting \(D_s=E_s=0\) for \(s>W\). The number of monomials we must forbid in degree \(r-s\) is precisely \(D_s\). We describe how to do this if the following integer intervals fit. This is a sufficient criterion on its own, with no width hypothesis.

Choose \(Q\ge W+1\). Starting with \(i=1\), let
\[
 w_i=\max\{s:0\le s\le W,\ E_s>\sum_{h<i}P_{t_h-s}\},
 \qquad
 t_1=Q+w_1,\quad t_i=t_{i-1}+2+w_i\quad(i>1).
 \tag{6}
\]
Stop when the defining set is empty. The widths are nonincreasing. The process terminates since each new row has capacity at least one in every depth \(s\le W\). These are at first formal indices; we will show the last \(t_J\) is at most \(r\) under the theorem’s second hypothesis and \(g_r<0\). If the process is empty there are no deficits to address.

For each depth \(s\), fill the nondecreasing capacities \(P_{t_i-s}\) greedily with total \(E_s\), giving entries \(u_i(s)\). Each original term \(P_{w_H-s}\) fits the first capacity. Thus, for \(1\le s\le W\), (5) gives
\[
 \sum_i L(u_i(s))\le E_{s-1},
\]
since individual positive terms \(P_{w_H-s}\) have shadow \(P_{w_H-s+1}\). In fact
\[
 u_i(s-1)\ge L(u_i(s))\qquad\text{for every }i.
 \tag{7}
\]
The shadow counts of the full bins at depth \(s\) occupy exactly the corresponding full capacities at depth \(s-1\); the at most one partially filled bin has shadow no larger than its next capacity. The total inequality therefore implies (7) by the greedy filling rule. Also \(u_i(s)=0\) for \(s>w_i\) by (6). Thus in suffix degrees \(t_i-s\), \(0\le s\le t_i\), the lex prefixes of sizes \(u_i(s)\) form an upward-closed family \(J_i\) through degree \(t_i\), extending the counts by zero for \(s>W\).

Suppose \(t_J\le r\). Add one marker variable \(x\), put \(A_i=r-t_i\), and forbid every monomial \(x^b v\) of degree at most \(r\) with \(b\ge A_i\) and \(v\in J_i\) for some \(i\). This is upward closed in the truncation. The affected marker rows from \(J_i\) lie in \([A_i,A_i+w_i]\). These intervals are disjoint with at least one blank row between them, since \(A_i+w_i=A_{i-1}-2\) for \(i>1\). The total forbidden count in degree \(r-s\) is
\[
 \sum_i\sum_{h\ge s}u_i(h)=\sum_{h\ge s}E_h=D_s;
\]
each suffix word of degree \(t_i-h\) contributes once, in marker row \(A_i+h-s\). Thus the allowed monomials have counts (2).

Every allowed word of degree below \(r\) extends. Multiplication by \(x\) cannot activate a prohibition from any \(J_i\) whose starting row has already been reached; the suffix does not change. If multiplication by \(x\) is blocked, the next row is the start of a new interval. The current row is then completely blank of prohibitions through degree \(r\), so multiplication by any suffix variable works. This gives purity without any monotonicity assumption on \(h\).

## 4. The intervals fit at linear width

Assume \(m\ge8(W+1)\) and \(g_r<0\). Then \(r\ge5m\). To see this, denote the right side of (3) by \(f(w)\); it is increasing up to \(W\). By (1)–(2), \(f(r)<f(W)\), which for \(r>W\) is equivalent after cross multiplication to
\[
 (r+1)(W+1)>(m-1)(m-2).
\]
Here \(r>W\) follows from every hyperplane being proper. Thus \(r+1>8(m-1)(m-2)/m\ge5m\). Write \(T=B_r(m)\), and choose \(Q=\lfloor r/2\rfloor\ge W+1\). By (1), (3) and \(\binom n{m-1}/T=n/(r+1)\),
\[
 E_0\le D_0\le \frac{W+1}m\binom n{m-1}\le\frac3{20}T .
 \tag{8}
\]
For \(b\ge Q\), \(P_{b+1}/P_b\le\rho:=3/2\). Also \(E_s\le\tau^s E_0\) with \(\tau=W/(m-2+W)\le1/8\), by comparing consecutive terms, including terms that become zero. Put \(\lambda=\rho^2\tau\le9/32\), taking \(\lambda^0=1\).

We bound the total space used, counted by the suffix layer sizes \(P_b\), not by raw row lengths. At any depth \(s\), the capacities \(P_{t_i-s}\) of intervals with \(s\le w_i\) are full except possibly the last such interval. Indeed the defining residual for \(w_i\) in (6) is positive at every \(0\le s\le w_i\): stepping from \(s\) down to \(s-1\), earlier capacities grow by at most \(\rho\), whereas the required mass grows by at least \(1/\tau\) when positive (if \(W=0\) there is nothing to check). Thus the sum of unused capacities at depth \(s\) is bounded by that one final capacity.

For a final partially used interval \(i\ge2\), by its starting rule,
\[
 P_{t_{i-1}-w_i}<E_{w_i},\qquad
 P_{t_i-s}\le \rho^{2w_i-s+2}P_{t_{i-1}-w_i}
 \le \rho^2\lambda^{w_i} E_0\le \rho^2\lambda^s E_0
 \quad(s\le w_i).
 \tag{9}
\]
All indices in this comparison are at least \(Q\), since \(w_{i-1}\ge w_i\). This geometric estimate prevents an extra factor of \(W\) from the last partial bins. The initial interval’s possible unused capacities, together with the initial unassigned suffix rows \(0,\ldots,Q-1\), total at most \(B_{Q+W}(m)\). Each gap after an interval \(i<J\) costs \(P_{t_i+1}\le \rho P_{t_i}\), with these \(P_{t_i}\) full at depth zero by the preceding positivity argument. Therefore
\[
 \begin{aligned}
 B_{t_J}(m)
 &=\sum_{b=0}^{Q-1}P_b+\sum_i\sum_{s=0}^{w_i}P_{t_i-s}
      +\sum_{i<J}P_{t_i+1}\\
 &\le B_{Q+W}(m)+D_0+
       \left(\rho+\frac{\rho^2}{1-\lambda}\right)E_0 .
 \end{aligned}
\]
Finally \(B_{Q+W}(m)/T\le ((Q+W+m-1)/(r+m-1))^{m-1}\le(2/3)^{m-1}\). By (8) the displayed bound divided by \(T\) is at most
\[
 (2/3)^7+\frac3{20}\left(1+\frac32+\frac{72}{23}\right)<1 .
\]
Thus \(t_J<r\), even though the recursion initially allowed arbitrary formal indices. Section 3 now supplies the required pure order ideal.

## 5. Low-cogirth stress family

Take \(m\ge36\) and a prime \(n\ge4m^2\). Colour the \((m+1)\)-subsets of \(\mathbb F_n\) by their sum and their sum of squares in the field. Fix a largest colour class \(\mathcal H\) of size at least \(\binom n{m+1}/n^2\). Two distinct members meet in at most \(m-2\) elements: otherwise removing their common part leaves one or two elements determined by their first two power sums, since the characteristic is odd.

Define \(N\) by taking as independent all sets of size at most \(m-1\), and the \(m\)-sets not contained in any \(H\in\mathcal H\). This is a rank-\(m\) paving matroid. An \((m-1)\)-set belongs to at most one designated \(H\); if so it extends precisely by points outside \(H\), which exist, and any independent \(m\)-set contains such a point. Otherwise it extends by every new element. This verifies augmentation, the smaller sizes being immediate, and verifies that the large hyperplanes are exactly \(\mathcal H\).

Now \(M=N^*\) has rank \(r=n-m\), cogirth exactly \(m\), and \(W=1\); in particular it is not itself paving. Its top first difference satisfies
\[
 g_r=\binom{n-2}{m-2}-(m-1)|\mathcal H|<0,
\]
since \((m-1)\binom n{m+1}/(n^2\binom{n-2}{m-2})=(n-1)(n-m)/(n\,m(m+1))>1\). Thus it cannot be handled by a first-difference O-sequence argument, whereas §4 applies. This comparison does not exclude every other sufficient condition in the literature.
