# Superlinear switching stability near a full affine plane

For a partial affine plane \(\mathcal Q\) of order \(q\), write \(e=q^2+q-|\mathcal Q|\) for its deficit. For a full affine plane \(\mathcal P\) on the same points, write \(r=|\mathcal Q\setminus\mathcal P|\) for the number of inserted lines relative to that reference. The number of removed lines is \(t=|\mathcal P\setminus\mathcal Q|=r+e\).

**Theorem.** There is an absolute \(c>0\) such that, for sufficiently large \(q\), if
\[
 e\le q/100,\qquad |\mathcal Q\setminus\mathcal P|\le c q^{4/3}
\]
for some full affine plane \(\mathcal P\) on the same points, then \(\mathcal Q\) is contained in a relabeling of \(\mathcal P\), and hence completes to an affine plane. Equivalently, every noncompletable partial affine plane in this deficit range is more than \(c q^{4/3}\) inserted lines away from **every** full affine plane on the given points. In particular for every fixed \(C\), if \(e=o(q)\) and \(r\le Cq\), switching from a full affine plane cannot produce a noncompletable partial one for sufficiently large \(q\), uniformly under these bounds.

This is a stability statement with an assumed nearby full reference, not a way to find such a reference for arbitrary partial planes and not an unrestricted linear completion threshold. The proof uses a relabeling contraction, not a finite search. For general conditional and small-deficit affine completion comparators see [Grace–Metsch–Van de Voorde, §1, Theorems 2–4](https://arxiv.org/html/2505.23995v2#S1); our numerical hypothesis involves a different invariant, namely edit distance to an existing plane.

## 1. Find the hubs and match almost every line away from them

Let \(R=\mathcal P\setminus\mathcal Q\) and \(S=\mathcal Q\setminus\mathcal P\). If \(r>0\), any \(L\in S\) determines at least \(q\) old secants, all in \(R\); otherwise a pair of points of \(L\) would be covered twice in \(\mathcal Q\). Indeed, since \(L\) is not an old line, the restriction of \(\mathcal P\) to \(L\) is a nontrivial linear space on \(q\) points. Its secant count is at least \(q\) by [de Bruijn–Erdős (1948)](https://www.renyi.hu/~p_erdos/1948-01.pdf), also immediate from its point-secant incidence Gram matrix \(J+\operatorname{diag}(r_x-1)\): each point lies on at least two secants, making the rank \(q\). Thus \(r\ge q-e\ge q/2\) if nonzero.

Write \(a_x\) and \(b_x\) for the numbers of removed and inserted lines through \(x\), respectively. Since \(\mathcal Q\) has point degrees at most \(q+1\), \(b_x\le a_x\). Pairwise linearity of the removed old lines gives
\[
 \sum_x a_x^2\le qt+t(t-1)\le8r^2,
 \qquad
 \sum_{L\in S}\sum_{x\in L}a_x=\sum_x b_xa_x\le8r^2,
 \tag{1}
\]
using \(t\le2r\) and \(r\ge q/2\). Choose \(A=K r/q\) with \(K=1024\), and call an inserted line suitable if its inner sum is at most \(Aq\). By (1) at most \(B_0=8r/K\) inserted lines are unsuitable.

For any suitable \(L\), take an old line \(M\) maximizing \(m=|M\cap L|\). Since every old secant to \(L\) is removed, the \(q-1\) other points of \(L\) seen from any \(x\in L\) give \(a_x\ge(q-1)/(m-1)\). Therefore \(m\ge1+(q-1)/A\ge q/(2A)\). Every outlier \(y\in L\setminus M\) has \(a_y\ge m\) from its distinct old joins to \(M\cap L\). Define
\[
 k=\frac{q}{2A},\qquad H=\{x:a_x\ge k\},\qquad h=|H|.
\]
For any \(\ell\) points of \(H\), their total incidences on removed lines count each line at most once plus at most \(\binom\ell2\) extra incidences (each extra can be charged to a different pair). Hence \(\ell k\le t+\binom\ell2\) whenever \(\ell\le h\). If \(t<k^2/3\), then \(h<\lfloor k\rfloor\) for all sufficiently large \(k\): otherwise taking \(\ell=\lfloor k\rfloor\) would give \(t\ge\ell k-\binom\ell2>k^2/3\). Taking \(\ell=h\) then yields
\[
 h\le 2t/k\le 8K(r/q)^2 .
 \tag{2}
\]
To see that the hypothesis holds in the range of the theorem, choose \(c\) so small that \(2048K^2c^3\le1\). Since \(t\le2r\) and \(k=q^2/(2Kr)\), we have \(t/k^2\le8K^2r^3/q^4\le8K^2 c^3<1/3\), and \(k\to\infty\) uniformly. In particular (2) gives \(h=O(q^{2/3})<(q-1)/2\) for large \(q\).

Thus \(L\setminus H\subseteq M\setminus H\), and \(M\in R\) because \(m\ge2\) for large \(q\) in the theorem's range. The assignments \(L\mapsto M\) are injective: each suitable \(L\) contains at least \(q-h\) points on its matched \(M\), so two matching the same \(M\) would share at least \(q-2h>1\) points.

A lost nonhub of a matched pair is a point in \((M\setminus H)\setminus L\). Because \(L,M\) both have size \(q\) and there are no inserted nonhub outliers, the number of lost nonhubs in that pair is \(|L\cap H|-|M\cap H|\). At every hub the total number of inserted incidences is at most the removed incidences. Summing shows that the total number of such losses over matched pairs is at most the hub incidences on the unmatched removed old lines, at most
\[
 e+B_0+\binom h2.
 \tag{3}
\]
Indeed there are at most \(e+B_0\) unmatched removed lines, and every hub incidence beyond the first on one of them uses a distinct hub pair. Discard every matched pair with even one lost nonhub and treat all kept original lines as matched to themselves. All resulting matches are exact outside \(H\), and still injective. Discard any matched pair whose old line contains at least two hubs (its new line contains the same number because the outside parts are equal); this loses at most \(\binom h2\) additional lines. There are now at most
\[
 u=e+2B_0+2\binom h2
 \tag{4}
\]
unmatched \(\mathcal Q\)-lines, and every remaining match either has no hubs on each side or is simple, i.e. has exactly one hub on each side.

## 2. Relabel the strong hubs and contract the distance

The point defect \(h_x=q+1-r_{\mathcal Q}(x)\) satisfies \(h_x\le qe/(q-1)\) for every \(x\): all \((q-1)h_x\) unjoined neighbors of a deficient point are themselves deficient, and there are at most \(qe\) deficient points. Hence every point has degree at least \(q+1-qe/(q-1)\) in \(\mathcal Q\).

Call a new hub strong if it is on more than \((q+1)/2\) aligned simple \(\mathcal Q\)-lines and weak otherwise. Every weak hub has at least \(q/3\) incidences with unmatched lines, for large \(q\) using \(e\le q/100\). The total hub incidences of unmatched \(\mathcal Q\)-lines are at most \(u+\binom h2\), again by pairwise linearity; thus deleting the remaining matches through weak new hubs loses at most \(2(u+\binom h2)\) matches (multiply their count bound \(3(u+\binom h2)/q\) by \((q+1)/2\)).

For a strong new hub \(v\), all its simple matched lines come from the same old hub. To see this, if their old sources \(u_1,u_2\) differ, the two simple old lines have no common hub. If they meet outside \(H\), their new lines would share that same point in addition to \(v\), impossible. So two old source pencils for \(v\) must be pairwise parallel across the pencils. If one contributes two lines, they have different directions and no line of the other pencil could be parallel to both. Thus if \(v\) has multiple old sources, it has at most one line per source, at most \(h<(q+1)/2\), contradiction. Moreover distinct strong new hubs cannot come from the same old hub, because each receives more than half of its at most \(q+1\) distinct old lines. This gives an injective correspondence from strong new hubs to old hubs. Invert it and extend arbitrarily to a permutation of \(H\), fixing every point outside \(H\).

Let \(\mathcal P'\) be the relabeled reference plane. Every preserved match is a line of \(\mathcal P'\) (the empty hub trace is unchanged, and each preserved simple old hub is mapped to its new one). Thus its inserted distance \(r'\) from \(\mathcal Q\) is bounded by the number not preserved:
\[
 r'\le3u+2\binom h2
       \le 3e+6B_0+8\binom h2
       \le 3e+\frac{48r}{K}+4h^2.
 \tag{5}
\]
By (2) and the displayed choice of \(c\), \(4h^2\le256 K^2(r/q)^4\le 256K^2 c^3 r\le r/8\). Also \(48/K<1/8\) and \(3e\le r/8\) under \(e\le q/100,\ r\ge q-e\). Thus any nonzero distance in the theorem's range contracts to at most \(r/2\), at the same fixed \(q,e\). Iterating relabelings is legitimate: the reference stays a full affine plane and the upper bound on distance continues to hold. The distance eventually drops below \(q-e\), and the secant bound in §1 then forces it to be zero. The resulting relabeling contains \(\mathcal Q\). \(\square\)
