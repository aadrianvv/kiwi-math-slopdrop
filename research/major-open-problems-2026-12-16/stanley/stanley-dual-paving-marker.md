# Stanley’s conjecture at small cogirth: one-marker packing for duals of paving matroids

Research note, 16 December 2026. A separate lower-cogirth theorem that does not require increasing \(h\)-vectors. No claim to the general conjecture or to priority clearance.

The [linear-width improvement](stanley-dual-paving-linear.md) gives the best bound in this packet.

## 1. Statement

Let \(M=N^*\) be a rank-\(r\) matroid on \(n=r+m\) elements whose dual \(N\) is paving of rank \(m\ge2\), meaning that all its \((m-1)\)-subsets are independent. Assume \(r\ge1\), and let
\[
 W=\max\bigl(\{0\}\cup\{|H|-m:\ H\text{ a hyperplane of }N\}\bigr).
\]
Equivalently \(M\) has girth at least \(r-W\) and \(W\) is the smallest nonnegative such integer. Write \(h_i=[z^i]\sum_{j=0}^r f_j z^j(1-z)^{r-j}\), where \(f_j\) counts independent \(j\)-sets of \(M\), and \(g_i=h_i-h_{i-1}\) with \(h_{-1}=0\).

**Theorem.** The independence \(h\)-vector of \(M\) is a pure O-sequence if either
1. \(g_r\ge0\) (in particular if \(r\le m-2\)), or
2. \(m\ge4(W+2)^2\), with *no* restriction on \(r\).

The second case allows unbounded \(W\), arbitrarily large \(r/m\), and decreasing \(h\)-vectors at the top, as §5 shows. The usual theorem for [paving matroids](https://arxiv.org/abs/1008.2031) concerns \(M\) paving, not \(N\) paving, and includes the \(W=0\) case here. See [Oh’s relaxed coparking method](https://arxiv.org/abs/2609.17446) and [Davis’s dense conditions](https://itsdavis.com/solved-conjectures/results/stanley-pure-o-sequence/) for other sufficient conditions. The proof below uses no choice of a basis, no compatible coparking fibres and no representability assumption.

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

## 3. One marker and separated starting rows

Use \(m-1\) suffix variables and a marker \(x\). Suppose the hyperplanes can be assigned to batches indexed by distinct integers \(A\in[0,r-W-1]\), with starting indices differing by at least \(W+2\). Suppose also that
\[
 \sum_{H\text{ in batch }A} B_{w_H}(m-1)\le B_{r-A}(m-1).
 \tag{4}
\]
For each batch use the Macaulay lemma on its suffix variables with \(d=m-1,\ L=r-A,\ u_H=r-A-w_H\). Write \(J_A\) for the resulting upward-closed forbidden family. Forbid every \(x^b v\) of degree at most \(r\) for which \(b\ge A,\ v\in J_A\). This is closed upward. The batch affects only rows \(A\le b\le A+W\), since its minimum forbidden suffix degree is at least \(r-A-W\). Distinct batches therefore do not overlap. In total degree \(i\), the contribution of a single \(H\) is
\[
 \sum_{b\ge A} B_{i-b-(r-A-w_H)}(m-1)
 =B_{i-r+w_H}(m)
\]
by the hockey-stick identity. The complementary order ideal has the counts \(h_i\) by (2).

Every allowed word of degree below \(r\) extends. Indeed multiplying by \(x\) cannot introduce a forbidden suffix in a batch already started; the suffix does not change. If such multiplication is blocked, the next row must be the start of a new batch. In that case the current row is completely free even through degree \(r\), by the \(W+2\) separation from the preceding starting row. Multiplication by any suffix variable is then allowed. Thus all maximal words have degree \(r\).

## 4. Existence of batches

Assume \(m\ge4(W+2)^2\); we can take \(r\ge m-1\) by §2. The total demand of (4) is at most
\[
 \frac{W+1}{m}\binom n{m-1}
 \le \frac{2(W+1)}m B_r(m)
 \le\frac1{2(W+2)}B_r(m)
 \tag{5}
\]
by (1), (3) and \(\binom n{m-1}/B_r(m)=(m+r)/(r+1)\le2\). Take starting rows \(A=0,W+2,2(W+2),\ldots\) up to \(r-W-1\). Their total capacity is at least
\[
 \sum_A B_{r-A}(m-1)\ge
 \frac{B_r(m)-B_W(m)}{W+2}\ge \frac{3B_r(m)}{4(W+2)}.
 \tag{6}
\]
Indeed these are left endpoints of blocks of length at most \(W+2\) in a nonincreasing sequence. The sum on all rows \(0,\ldots,r-W-1\) telescopes. Also \(B_W(m)/B_r(m)\le (W+1)/(m+W)\le1/4\).

Each single demand is at most \(B_W(m-1)\le B_{W+1}(m-1)/4\), since \((W+1)/(m+W-1)\le1/4\). Thus each fits within a quarter of *every* starting capacity. Assign the hyperplanes in any order, moving on to the next row when the next item would not fit. If this failed even on the last row, over three quarters of all capacity would already have been used, contradicting (5)–(6) since \(9/16>1/2\). The batches exist, finishing the proof.

## 5. Low-cogirth stress family

Take \(m\ge36\) and a prime \(n\ge4m^2\). Colour the \((m+1)\)-subsets of \(\mathbb F_n\) by their sum and their sum of squares in the field. Fix a largest colour class \(\mathcal H\) of size at least \(\binom n{m+1}/n^2\). Two distinct members meet in at most \(m-2\) elements: otherwise removing their common part leaves one or two elements determined by their first two power sums, since the characteristic is odd.

Define \(N\) by taking as independent all sets of size at most \(m-1\), and the \(m\)-sets not contained in any \(H\in\mathcal H\). This is a rank-\(m\) paving matroid. An \((m-1)\)-set belongs to at most one designated \(H\); if so it extends precisely by points outside \(H\), which exist, and any independent \(m\)-set contains such a point. Otherwise it extends by every new element. This verifies augmentation, the smaller sizes being immediate, and verifies that the large hyperplanes are exactly \(\mathcal H\).

Now \(M=N^*\) has rank \(r=n-m\), cogirth exactly \(m\), and \(W=1\); in particular it is not itself paving. Its top first difference satisfies
\[
 g_r=\binom{n-2}{m-2}-(m-1)|\mathcal H|<0,
\]
since \((m-1)\binom n{m+1}/(n^2\binom{n-2}{m-2})=(n-1)(n-m)/(n\,m(m+1))>1\). Thus it cannot be handled by a first-difference O-sequence argument, whereas §4 applies. This comparison does not exclude every other sufficient condition in the literature.
