# Conant's finite four-values extension as a consequence of prior machinery

**Priority.** This is an explicit, unranked consequence of the one-sided cut monoid of [Hubička–Konečný–Nešetřil–Sauer, October 2026, arXiv:2610.26167, §3](https://arxiv.org/pdf/2610.26167#page=4) and [Sauer's finite closure and ceiling argument](https://arxiv.org/pdf/1203.6024#page=16), not a new solution independent of the mathematical scope of that prior. The exact Banff problem is not stated in those papers. Section 5 spells out the short deduction; §§2–4 give a self-contained ordered-group comparison proof of the same result.

## 1. The exact question

**Theorem.** Let \(S\subseteq(0,\infty)\) have the four-values condition, and let \(A\subseteq S\) be finite. There is a finite \(T\) with \(A\subseteq T\subseteq S\) that still has the four-values condition. If \(A\ne\varnothing\), we can require \(T\subseteq[\min A,\max A]\).

Here a triple is metric when it satisfies all three ordinary weak triangle inequalities. The four-values condition means that, when \(a,b,c,d,x\in S\) and \((a,b,x),(c,d,x)\) are metric, some \(y\in S\) makes \((a,c,y),(b,d,y)\) metric. Replacing \(c,d\) by \(d,c\) gives the equivalent other pairing. This is the full Problem 1 in §2, posed by Gabriel Conant at the 2015 Banff workshop and printed on p. 128 of [Homogeneous Structures: A List of Open Problems](https://cdm.ucalgary.ca/article/download/71723/55020/218407#page=1). The theorem does not assert the separate integer coordinate profile in Problem 2.

The original prior method for distance sets closed under floor sums is [Sauer, Oscillation of Urysohn type spaces, §7, Lemmas 7.1–7.4 and Corollary 7.1](https://arxiv.org/pdf/1203.6024#page=16), as credited by Conant. The self-contained proof below reuses Sauer's finite closure and ceiling ideas, expressing the 2026 cut monoid as a larger ordered set where the floors exist even at missing suprema. It is important to distinguish a left limit from a distance actually present, and to realize finite subsets of that larger set back in \(S\) with *every* triangle inequality preserved.

## 2. A one-sided completion and finite realization

Empty or one-point \(A\) is immediate (take \(T=A\)). Otherwise set \(m=\min A\) and \(M=\max A\); replace \(S\) by \(S\cap[m,M]\). This inherits the four-values condition. If a witness \(y<m\) is supplied by the original set, its lower bounds \(|a-c|,|b-d|\) are below \(m\), and the two upper bounds \(a+c,b+d\) are at least \(2m\); use \(m\). If \(y>M\), use \(M\), since both lower bounds are at most \(M-m\) and both upper bounds exceed \(M\). Thus we may assume \(0<m\le S\le M<\infty\), with the two extrema in \(S\).

Write \(r^0\) for the ordinary copy of \(r\in S\). Adjoin a distinct left-limit element \(r^{-}\) whenever \(r\) is approached strictly from below by elements of \(S\), even if \(r^0\) is also present. Call the enlarged set \(R\) and write \(\bar u\) for the real value of \(u\in R\).

Here is a convenient additive comparison on \(R\). Let
\[
G=\mathbb R\ \mathbin{\mathrm{lex}}\ \bigoplus_{r\in[m,M]}\mathbb R e_r .
\]
First compare the real components; if they agree, compare the coefficients at the largest index where the finitely supported second components differ. This is a totally ordered abelian group. Regard \(r^0=(r,0)\), \(r^{-}=(r,-e_r)\) as elements of \(G\), all positive. Use triangle inequalities in \(G\) on \(R\). For \(u,v,w\in R\), when \(\bar w=\bar u+\bar v\), both \(\bar u,\bar v<\bar w\); thus
\[
w\le u+v
\quad\Longleftrightarrow\quad
\text{\(w\) is a left-limit element, or \(u,v,w\) are all ordinary}.
\tag{1}
\]
Strict comparisons between the real components are decisive whenever they differ.

**Finite realization.** Every finite \(F\subseteq R\) embeds into \(S\) preserving the order, all weak triangle inequalities and their failures, and every ordinary element exactly. The images can be taken arbitrarily close to their real values. For ordinary \(r^0\) use \(r\). For every \(r^{-}\in F\), choose its image \(r-\delta_r\in S\), with \(\delta_r>0\). Choose in descending order of \(r\), requiring every later displacement to be less than one quarter of each displacement chosen earlier. Also require all displacements less than one quarter of each nonzero difference between two real values in \(F\), and one quarter of each nonzero absolute gap \(|\bar w-\bar u-\bar v|\) in \(F\). These are finite restrictions with positive bounds, possible by left accumulation. They preserve all comparisons between distinct real values and all inequalities with nonzero real gap. At the same real value, the displaced element lies strictly below the ordinary one. At a triangle equality, the displacement of the largest real value, if nonzero, is greater than the sum of the other two, even for a repeated operand. If that largest element is ordinary, only zero displacements on both operands retain the inequality. This is exactly (1).

## 3. The four-values condition survives the completion

Take \(a,b,c,d,x\in R\) for which the two input triangles hold in \(G\). By finite realization choose simultaneous approximants \(a_j,b_j,c_j,d_j,x_j\in S\), all approaching their real values from below or at equality, and keeping the two triangles metric. The four-values condition in \(S\) gives \(y_j\in S\) with \((a_j,c_j,y_j),(b_j,d_j,y_j)\) metric. Pass to a subsequence with \(y_j\to r\in[m,M]\). Put
\[
L=\max(|\bar a-\bar c|,|\bar b-\bar d|),\qquad
U=\min(\bar a+\bar c,\bar b+\bar d).
\]
Then \(L\le r\le U\), and \(y_j\le U\) for every \(j\), since each input approximant is at most its real value. Pass to a further infinite subsequence on which \(y_j=r\), \(y_j>r\), or \(y_j<r\).

* If \(y_j=r\), take \(y=r^0\). Indeed, any strict real comparison persists for large \(j\). In an equality comparison in the output triangles involving \(y=r^0\), the same displacement rule as in §2 still holds: \(y\) has displacement zero, and all other displacements retain their hierarchy. Thus the two triangles hold in \(G\).
* If \(y_j>r\), then \(r<U\), and for large \(j\), \(L<y_j<U\). Take any such \(y_j\) as the ordinary element \(y=y_j^0\); all output triangle inequalities hold with strict real gaps.
* If \(y_j<r\), take \(y=r^{-}\). At any binding upper inequality \(\bar y=\bar u+\bar v\), where \(\{u,v\}\) is one of the two output pairs, (1) gives \(y\le u+v\). For a binding lower inequality, write \(\bar u=\bar v+r\). If \(u\) were ordinary, \(u_j=\bar u>\bar v+y_j\ge v_j+y_j\), contrary to the triangle. So \(u\) is a left-limit element; (1) now gives \(u\le v+y\). This handles every binding inequality in both triangles, and the other inequalities have strict real gaps.

This proves the four-values condition for \(R\) in its ordered-group triangle convention. Merely adjoining the missing real limits with the ordinary equality convention would not justify this step. For instance, [Sauer, Distance sets of Urysohn metric spaces, Example 5.3](https://www.cambridge.org/core/journals/canadian-journal-of-mathematics/article/distance-sets-of-urysohn-metric-spaces/4455EE7890A76F38BA42B3A007E8732A) uses \(S=([0,1)\cap\mathbb Q)\cup\{2\}\): the ordinary closure has the new triangle \((2,1,1)\) and fails four-values. Its added \(1^{-}\) does not turn \((2^0,1^{-},1^{-})\) into a triangle.

## 4. Finite closure and descent

Every pair \(u,v\in R\) has a floor sum
\[
u\oplus v=\max\{z\in R:z\le u+v\}.
\tag{2}
\]
To see this, let \(r=\sup\{s\in S:s^0\le u+v\}\), which exists since this subset contains \(m\) and is bounded by \(M\). No element \(z\le u+v\) can have real value above \(r\): for an ordinary element this is immediate, and the real values approaching a left-limit element strictly from below would also be eligible for the supremum. If \(r^0\) is eligible, it is the maximum. Otherwise there are eligible elements approaching \(r\) strictly from below, so \(r^{-}\in R\). When \(r<\bar u+\bar v\) it is eligible by strict comparison; when \(r=\bar u+\bar v\) it is eligible by (1). In both cases \(r^{-}\) is the maximum. This establishes (2). The operation is monotone and at least the maximum of the two operands. The upper extreme \(M^0\) is absorbing. We do not use any zero element; if one adjoins ordinary \(0\), it can be made the identity, but there are no zero or infinitesimal distances here.

Start with \(C_0=\{a^0:a\in A\}\), and iterate \(C_{j+1}=C_j\cup\{u\oplus v:u,v\in C_j\}\). Each round is finite. Let \(w_j\) be the least newly appearing element at round \(j\), with \(w_0=m^0\), for as long as rounds are nonempty. If \(w_{j+1}\) exists it has an operand newly appearing at round \(j\): otherwise it would already have been in \(C_j\). For \(j=0\) either operand is in the initial round. Thus
\[
w_{j+1}\ge w_j\oplus m^0\ge w_j,
\qquad w_{j+1}>w_j
\]
by monotonicity and newness. If \(w_{j+2}\) exists, then \(w_{j+2}>w_j\oplus m^0\), so (2) gives \(w_{j+2}>w_j+m^0\) in \(G\). In particular \(\overline{w_{j+2}}\ge\bar w_j+m\), even if the lexicographic inequality is infinitesimal at its real endpoint. It follows that \(w_{2h}\), if defined, has real value at least \((h+1)m\), hence cannot exist for \(h\ge\lfloor M/m\rfloor\). Therefore the sequence stabilizes at a finite set \(C\) containing both extrema and closed under (2). This is Sauer's finite closure proof with only the real-part inequality needed.

Apply the ceiling map \(q(z)=\min\{c\in C:c\ge z\}\), defined on \(R\) since \(M^0\in C\). For any \(w\le u+v\) from \(R\), one has \(w\le q(u)+q(v)\) and hence
\[
q(w)\le q(u)\oplus q(v)\le q(u)+q(v),
\]
where the middle element belongs to \(C\). Thus ceilings preserve triangles and fix \(C\). The four-values condition of \(R\) from §3 now descends to \(C\), by taking the ceiling of its witness. Finally apply finite realization to \(F=C\). Its image \(T\subseteq S\) contains all the original \(A\). Preservation of metric and nonmetric triples means that any four-values instance in \(T\) pulls back to \(C\), and its witness maps to a witness in \(T\). This proves the theorem.

## 5. Direct derivation from the later papers

[Hubička–Konečný–Nešetřil–Sauer, arXiv:2610.26167, Proposition 3.2](https://arxiv.org/pdf/2610.26167#page=5) makes the nonempty bounded downward initial segments \(X\) of \(S\) into an associative distance monoid under \(X\oplus Y=\{s\in S:s\le x+y\text{ for some }x\in X,\ y\in Y\}\); these are precisely the principal cuts \(r^0\) and left-limit cuts \(r^-\) above, and that operation is (2) because when real parts tie, a virtual cut excludes its supremum and a principal cut requires the real sum to be attained. After clamping to \([m,M]\), Sauer's minimum-new-element proof applies unchanged with real parts as in §4, producing a finite submonoid containing the original finite distances, and every distance monoid satisfies the four-values condition: for \((a,b,x),(c,d,x)\) take \(y=\min(a\oplus c,b\oplus d)\), since \(a\le b\oplus x\le b\oplus d\oplus c\) and likewise for the other three bounds. The same 2026 paper's [Lemma 3.7 and the remark after Proposition 3.8](https://arxiv.org/pdf/2610.26167#page=7) round finitely many virtual cuts arbitrarily closely down to principal cuts while fixing the principal ones and preserving all metric triangles; the choices preserve failures too, because a failed comparison either has a strictly positive real gap on its left (use sufficiently close rounding), or is a principal left cut at equal real sum with at least one virtual operand (any downward rounding stays strictly below that sum), and similarly the finite order is preserved. This gives the finite \(T\) inside \(S\), not just an approximation in its ordinary topological closure.
