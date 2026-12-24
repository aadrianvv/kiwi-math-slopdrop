# Dual-paving h-vectors: cubic-width condition at fixed corank
Extension of the [linear-width marker construction](stanley-dual-paving-linear.md). December 17, 2026.

**Theorem.** Let \(M=Q^*\) have rank \(r\), with \(Q\) paving of rank \(q\ge3\), on \(n=r+q\) points. Put
\[
W=\max\bigl(\{0\}\cup\{|H|-q : H \text{ a hyperplane of }Q\}\bigr).
\]
Stanley's conclusion holds whenever
\[
 r>\frac{(q+W)(q+W-1)}{q-2}
       \bigl(1+(2W+3)2^{q-2}\bigr). \tag{1}
\]
In particular at *every* fixed corank \(q\ge3\) this allows unbounded width \(W=O_q(r^{1/3})\) with an explicit sufficiently small constant, even at small corank. Corank four, for example, has the sufficient inequality \(r>(W+4)(W+3)(8W+13)/2\). There is no bound on the number, arrangement, or intersections (other than dual paving itself) of the large hyperplanes.

The earlier theorem covers \(q\ge8(W+1)\) for any \(r\), and also the first-difference regime \(g_r\ge0\), independently. Our new range has fixed \(q\) and arbitrarily large \(W\) as \(r\) grows, so it is not that earlier large-corank condition. The usual [paving theorem, MNRV, arXiv:1008.2031](https://arxiv.org/abs/1008.2031) assumes the primal is paving, not \(Q\); rather than the dual. For corank three, see also [Pullagurla's bounded-line and weighted results](https://doi.org/10.5281/zenodo.24908685); we make no priority claim for overlapping cases. The \(q=4\) and fixed-\(q\ge5\) scopes do not follow from corank-three proofs.

## 1. Imported exact marker lemma and notation

Only use §§2–3 of [the earlier marker construction](stanley-dual-paving-linear.md): the exact hyperplane deficit, the subadditive lex-shadow overflow calculation (León Sánchez, Lemma 2.5), and the pure-marker construction once its intervals fit. We repeat the notation and specify the compatibility and cost seams. Set
\[
 B_b(q)=\binom{b+q-1}{q-1},\quad
 P_b=\binom{b+q-2}{q-2}
\]
for \(b\ge0\), zero for \(b<0\), and \(T=B_r(q)\). For large hyperplanes \(H\) of size \(\ge q\), put \(w_H=|H|-q\), and at depth \(s\) set
\[
 D_s=\sum_H B_{w_H-s}(q),\qquad
 E_s=\sum_H P_{w_H-s}=D_s-D_{s+1}.
\]
Thus \(D_s\) is the missing count from the uniform coefficient in degree \(r-s\); \(\sum_s E_s=D_0\). As every \((q-1)\)-subset has a unique closure hyperplane,
\[
              \sum_H {q+w_H\choose q-1}\le{n\choose q-1}. \tag{2}
\]
There are no large hyperplanes if the debts \(E_s\) are all zero, in which case take the uniform ideal. Otherwise choose \(Q_0=W+1\), and define the formal intervals by
\[
 w_i=\max\{s\in[0,W]:E_s>\sum_{h<i}P_{t_h-s}\},\qquad
 t_1=Q_0+w_1,\quad t_i=t_{i-1}+w_i+2\ (i>1). \tag{3}
\]
Stop when the defining set is empty. The widths are nonincreasing. The process terminates since the indices grow, and eventually every \(E_s\) is paid by the preceding capacities. The imported construction assigns \(E_s\) as lex suffix holes, greedily filling capacities \(P_{t_i-s}\) at each depth. Each original \(P_{w_H-s}\) fits the first capacity, and the lex shadow-overflow inequality ensures the holes form an upward family in every used interval. Taking the complementary order ideal in \(q\) variables (one marker, \(q-1\) suffix variables) supplies the indicated Hilbert vector if \(t_J\le r\). Purity in that lemma uses a blank marker row between intervals: multiplying by the marker works unless entering a new interval; just before that interval all suffix extensions are allowed. We do not change this construction.

## 2. Last partial bin and telescoping gaps

For \(W>0\), whenever \(1\le s\le W\) with \(E_s>0\),
\[
 E_{s-1}\ge (1+(q-2)/W)E_s
\]
since every positive summand has \(P_{w_H-s+1}/P_{w_H-s}=1+(q-2)/(w_H-s+1)\) and \(w_H-s+1\le W\). Conversely, earlier capacities grow from depth \(s\) to \(s-1\) by ratios at most \(1+(q-2)/(Q_0+1)\) whenever \(s\le w_i\). Indeed \(w_h\ge w_i\) for \(h<i\), so \(t_h-s\ge Q_0\). This ratio is strictly smaller. Starting with the positive residual at \(s=w_i\), descend to obtain
\[
 E_s>\sum_{h<i}P_{t_h-s}\quad (0\le s\le w_i). \tag{4}
\]
For \(W=0\) this is immediate from the definition. Thus, for any initial interval segment \(1,\ldots,j\), at each fixed depth \(s\) the active intervals \(i\le j\) with \(w_i\ge s\) are full before their final one. The total capacity at depth \(s\) is at most \(E_s+P_{t_j}\), even if we stop the process early. At depth zero all \(i<j\) are full for sure, so \(\sum_{i<j}P_{t_i}\le E_0\).

Now count the suffix levels \(b=0,\ldots,t_j\) with weights \(P_b\). The initial unused levels \(0,\ldots,Q_0-1\) have weight at most \((W+1)P_{t_j}\). The interval levels \(b=t_i-s\) contribute at most \(D_0+(W+1)P_{t_j}\) by (4). The level gaps are precisely \(t_i+1\) for \(i<j\), with total
\[
 \sum_{i<j}P_{t_i+1}
 \le E_0+\sum_{i<j}(P_{t_i+1}-P_{t_i})
 \le E_0+P_{t_j}.
\]
The final inequality telescopes on the full integer interval, because increments are nonnegative and the \(t_i\)'s strictly increase. Consequently any formal initial segment satisfies
\[
                  B_{t_j}(q)\le D_0+E_0+(2W+3)P_{t_j}. \tag{5}
\]
Fixed \(q\) is what makes the single-layer error small. Unlike the large-corank proof, no extra geometric assumption on \(W/q\), or on the tail first difference, is needed.

## 3. Why formal overflow is impossible under (1)

Suppose an interval first crosses \(r\) at \(L=t_j>r\). Since every hyperplane is proper, \(W\le r-1\). If \(j>1\), (3) gives \(L\le r+W+2\); if \(j=1\), \(L\le2W+1\le r+W+2\) too. In either case
\[
 \frac{P_L}{T}\ \le\ 2^{q-2}\frac{P_r}{B_r(q)}
       = 2^{q-2}\frac{q-1}{r+q-1}.
\]
Indeed each factor of \(P_{r+W+2}/P_r\) is \((r+W+2+\ell)/(r+\ell)\le2\), for \(\ell=1,\ldots,q-2\).

The exact price per hyperplane is
\[
 \frac{B_w(q)+P_w}{\binom{q+w}{q-1}}
 =\frac{(w+1)(2q+w-2)}{(q+w)(q+w-1)}
 =1-\frac{(q-1)(q-2)}{(q+w)(q+w-1)}.
\]
Set \(\delta=(q-1)(q-2)/((q+W)(q+W-1))\). By (2) and \(\binom n{q-1}/T=(r+q)/(r+1)\), we obtain
\[
 \frac{D_0+E_0}{T}\le (1-\delta)\left(1+\frac{q-1}{r+1}\right).
\]
Therefore the right side of (5), divided by \(T\), is at most
\[
 1-\delta+\frac{q-1}{r+1}+
    (2W+3)2^{q-2}\frac{q-1}{r+q-1}
 \ <\ 1
\]
by (1), contradicting \(B_L(q)>T\). All intervals fit, and the unchanged exact marker construction proves the theorem.

## 4. A genuinely growing-width family

Fix \(q\ge3\), let \(k\to\infty\), and choose primes \(p\asymp_q k^2\) with the implicit lower constant sufficiently large for (1) (Bertrand's postulate suffices). Take \(k\) distinct first coordinates in \(\mathbb F_p\) and ground set their product with \(\mathbb F_p\). Prescribe as large hyperplanes the graphs, on those \(k\) coordinates, of all polynomials of degree at most \(q-2\). Two graphs meet in at most \(q-2\) points. Declare a \(q\)-set to be a basis unless it lies in one of these graphs. This is paving: a \((q-1)\)-set is in at most one graph, so it extends; for basis exchange, if every replacement from a second basis were forbidden, that whole basis would lie in the unique graph containing the preserved \((q-1)\)-set, a contradiction. Each prescribed graph is a hyperplane and all other hyperplanes have at most \(q-1\) elements, by the basis definition.

There are \(p^{q-1}\) large hyperplanes with \(W=k-q\). The rank of the primal is \(r=kp-q\), hence \(W\asymp_q r^{1/3}\). Complements of the size-\(k\) hyperplanes are primal circuits of size \(r-W\), so the primal is not paving. Moreover \(E_0=p^{q-1}P_W\) and \(E_0/P_r\sim p\), where \(P_r\) is the uniform top first difference. Thus \(h_r-h_{r-1}=P_r-E_0<0\) eventually. This family is not covered by the earlier large-corank condition or by nonnegativity of the first difference; it is not a claim that no other method recognizes individual members.
