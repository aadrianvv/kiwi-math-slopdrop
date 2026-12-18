# A uniformly rigid transitive-or-periodic system

**Theorem.** There exists a compact metric system \((Y,S)\) which is transitive but not minimal, every point of which is either forward transitive or periodic, and for which \(S^{r_t}\longrightarrow{\rm id}_Y\) uniformly along an increasing divisibility sequence \(r_t\mid r_{t+1}\). In fact \(S\) is a homeomorphism. The Downarowicz–Ye one-sided construction over any infinite odometer can be made to have these properties.

This answers affirmatively the uniform-rigidity part of Question 1 of T. Downarowicz and X. Ye, [*When every point is either transitive or periodic*, Colloq. Math. 93 (2002), 137–150, pp. 149–150](https://www.impan.pl/shop/en/publication/transaction/download/product/87399#page=14). Their ToM definition requires transitivity, nonminimality, and every point transitive or minimal; ToP, which we obtain, requires every minimal point to be periodic. Transitivity here is in the positive direction, not merely for the two-sided orbit. The other subquestion about a totally transitive or mixing ToP \(\mathbb N\)-action is not answered here.

## 1. The existing ToP construction with two choices

Take a topological odometer \(\Omega=\varprojlim\mathbb Z/d_t\), \(d_t\mid d_{t+1}\), \(d_t\to\infty\), with translation by \(1\). Work over the authors' compact convex simplex \(K=\mathcal P(\Omega\sqcup\{c\})\), with the isolated symbol \(c\) and the original \(\Omega\) symbols identified with point masses. Only the point masses in \(\Omega\) are called *pure*. The affine metric
\[
 \|\mu-\nu\|=\frac12\sum_{j\ge1}2^{-j}\sum_{C\in\mathscr P_j}
 |\mu(C)-\nu(C)|
\]
uses the finite clopen partition into residue classes modulo \(d_j\) and the singleton \(\{c\}\). It has diameter at most one, separates measures because the clopen cylinders generate the topology, and metrizes weak convergence by approximation of continuous functions by locally constant ones. Use the supremum of this norm over coordinates for equal-length words. For pure symbols with the same residue modulo \(d_t\) the distance is at most \(2^{-t}\).

Here are the [authors' stages 1–4](https://www.impan.pl/shop/en/publication/transaction/download/product/87399#page=6), stated with separate notation for the successive master words. Start with \(r_0=1\) and \(y^{(0)}=(x_0+i)_{i\ge0}\) in pure symbols. A pure symbol is spoiled at stage \(s\) by the affine mixture \((1-\epsilon_s)x+\epsilon_s c\), where \(\epsilon_s=10^{-s-1}\). The one-letter path \(A_0(\alpha)\), \(0\le\alpha\le1\), goes linearly from the spoiled first symbol to \(c\).

* Given the continuous family \(A_{s-1}(\alpha)\) of words of length \(r_{s-1}\) on \([0,2^{s-1}]\), choose \(q_s=(2m_s+1)r_{s-1}\). The word \(B_s(\alpha)\), for \(\alpha\in[0,2^{s-1}]\), is the concatenation of \(A_{s-1}(\beta)\) with \(\beta\) proceeding in \(m_s\) equal steps from \(0\) to \(2^{s-1}-\alpha\) and in \(m_s\) steps back to \(0\). In particular both endpoint constituent words are \(A_{s-1}(0)\). There are no pure symbols in \(B_s\).
* Take \(p_s\) a large multiple of \(r_{s-1}\), and insert \(B_s(0)\) after coordinates \((2k-1)p_s\), \(k\ge1\), of \(y^{(s-1)}\), counted from one before inserting. The result \(y^{(s)}\) has aligned frames of length \(r_s=2p_s+q_s\), each consisting of a left slice of length \(p_s\) from \(y^{(s-1)}\), the new insertion, and a right slice of length \(p_s\) from \(y^{(s-1)}\). Both outer slices are made of whole aligned \((s-1)\)-frames. The master words themselves are never spoiled.
* In the first such frame, spoil only the pure positions in its two outer slices, making \(U_s^*,V_s^*\) of length \(p_s\), and leave all previously inserted symbols unchanged. For \(0\le\alpha\le2^{s-1}\) define \(A_s(\alpha)\) by concatenating the affine blend of \(U_s^*\) toward the repeated \(A_{s-1}(0)\) with weight \(\alpha/2^{s-1}\), the center \(B_s(\alpha)\), and the corresponding blend of \(V_s^*\). For \(2^{s-1}\le\alpha\le2^s\) simply repeat \(A_{s-1}(\alpha-2^{s-1})\) to fill the word. The two formulas agree at the join, and \(A_s(2^s)\) is the constant \(c\)-word.

Make the following two choices, tightening only the freedom already given in the original construction.

1. After \(A_{s-1}\) has been fixed, choose \(m_s\) large enough that the maximum parameter step \(2^{s-1}/m_s\) decreases to zero and satisfies all the original size conditions. In addition, choose it so that any two consecutive constituent words in any \(B_s(\alpha)\) have word distance at most \(\eta_s:=2^{-s}\). This is possible by uniform continuity of that one fixed family on its compact parameter interval.
2. After \(q_s\) is fixed, choose \(p_s\) a multiple of \(r_{s-1}d_s\) and sufficiently large relative to \(q_s\) and all prior scales. This still permits the original small-density requirement \(\sum_s q_s/r_s<\zeta/2\) for any prescribed \(\zeta>0\), if retaining their measure statement.

The masters converge coordinatewise to \(y'\): all later first insertions are beyond any specified initial finite segment. Let \(Y\) be its one-sided shift orbit closure. All choices fall within the hypotheses of Downarowicz–Ye's actual construction: \(q_s\) is an odd multiple, \(p_s\) is an arbitrarily large multiple, and the maximum ramp step goes to zero. Their Stage 4 proof (printed pp. 147–148) therefore gives that every point of \(Y\) is either forward transitive or periodic. In particular no extra classification of limits is being assumed. The point \(y'\) is transitive by construction. The central constituent of each \(B_s(0)\) is a constant \(c\)-word of length \(r_{s-1}\); the first copy persists in \(y'\), so \(c^\infty\in Y\). The first symbol of \(y'\) is pure and not \(c\), so \(Y\) is nonminimal. If desired, the original Stage 5 conclusion about an induced measure-theoretic extension of the odometer on a set of invariant measure at least \(1-\zeta\) is unchanged.

## 2. Comparing aligned frames

Let \(a_s\) be the number of pure slots in an aligned \(s\)-frame of the master \(y^{(s)}\). The type mask is the same in every such frame: the old insertion words occur at identical places, and the only varying entries are the successive pure symbols from \(y^{(0)}\). Thus \(a_0=1\) and
\[
 a_s=2(p_s/r_{s-1})a_{s-1},\qquad d_s\mid a_s .
\]
The pure symbols in corresponding slots of any two \(t\)-frames of \(y^{(t)}\) differ by an integer multiple of \(a_t\) in the odometer coordinate. Consequently all such frames are within word distance \(2^{-t}\) of the first one. Compare them with the template \(A_t(0)\), which differs from the first one only by spoiling of size at most \(\epsilon_t\).

Fix \(t\ge1\). In any later aligned master, each \(t\)-frame is either an intact frame from \(y^{(t)}\), or lies completely in one of the higher insertions \(B_u(0)\), \(u>t\), made directly in the master. Indeed all frame lengths and insertion cuts are multiples of \(r_t\); more strongly, an insertion is at an \((u-1)\)-frame boundary and therefore does not cut any earlier inserted word. The first and last \(t\)-frames of every later aligned master frame are intact \(t\)-frames: at both ends of each higher frame are whole earlier master frames, and the assertion follows by descent. The same holds at either end of an outer slice \(U_s,V_s\) for \(s>t\), since each slice consists of whole \((s-1)\)-frames. It follows that:
* all those intact frames, including those whose pure slots are spoiled once at a stage \(s>t\), are within \(\theta_t:=2^{-t}+\epsilon_t+\sup_{s>t}\epsilon_s\) of \(A_t(0)\);
* the first and last \(t\)-frames of \(A_s(0)\), for \(s>t\), are within \(\theta_t\), since these are precisely the endpoints of the spoiled outer slices;
* the first and last \(t\)-frames of \(B_s(\alpha)\), for \(s>t\), are within \(\theta_t\), since each comes from an endpoint of \(A_{s-1}(0)\). If \(s-1=t\), it is exactly \(A_t(0)\).

## 3. Summable errors, including seams

Write \(\Delta_{s,t}\) for the supremum over \(\alpha\) of the distance between two consecutive aligned \(t\)-frames in the **periodic repetition** of \(A_s(\alpha)\). Set \(\Delta_{t,t}=0\). For \(s>t\), two such consecutive frames inside one \(B_s(\alpha)\) have distance at most \(\Delta_{s-1,t}+\eta_s\): if they belong to one constituent \(A_{s-1}(\beta)\), use \(\Delta_{s-1,t}\); at a join between two constituents, first compare across the cyclic seam of the first constituent, then change the first frame of the second constituent at cost at most \(\eta_s\).

In a spoiled outer slice \(U_s^*\) or \(V_s^*\), \(s>t\), there are two possibilities. If both frames lie in the same inserted \(B_u(0)\) with \(t<u<s\), use the bound \(\Delta_{u-1,t}+\eta_u\); these slots are nonpure, so the stage-\(s\) spoiling has not touched them. Otherwise each frame is either an intact \(t\)-frame, or is at an endpoint of a higher insertion; both are within \(\theta_t\) of the template, even after any one spoiling, giving distance at most \(2\theta_t\). In the repeated \(A_{s-1}(0)\) references the distance is at most \(\Delta_{s-1,t}\). Convexity of the norm therefore bounds adjacent frames inside each blended outer slice by the largest of these bounds. At a join of an outer slice with the center \(B_s(\alpha)\), and at the cyclic join of the outer ends, both endpoint frames are within \(\theta_t\) of the template, using convexity for the endpoints of the blend. This handles the first parameter interval. The second parameter interval is just repetitions of one \(A_{s-1}\) word and is covered by \(\Delta_{s-1,t}\).

This proves inductively
\[
 \Delta_{s,t}\le 2\theta_t+\sum_{u=t+1}^{s}\eta_u\quad (s\ge t).
\]
The same argument for adjacent \(t\)-frames in the unspoiled \(y^{(s)}\) gives that same bound: either the frames lie together within a single inserted \(B_u(0)\), \(t<u\le s\), or both are intact or endpoint frames as in Section 2. Passing to \(y'\) at each pair of coordinates gives
\[
 \sup_{j\ge1}\|y'_{j+r_t}-y'_j\|\le 2\theta_t+\sum_{u>t}\eta_u\longrightarrow0 .
\]
The coordinate/product metric \(d(y,z)=\sum_{j\ge1}2^{-j}\|y_j-z_j\|\) gives the same bound for \(d(S^{r_t}y,y)\) on every shift of \(y'\), and then on the whole orbit closure by continuity for fixed \(t\). This is uniform rigidity. Injectivity follows by applying \(S^{r_t-1}\) to \(Sx=Sy\) and taking the limit. Surjectivity holds since every \(S^{r_t}y\) lies in the compact image \(S(Y)\), and its limit is \(y\). Thus the one-sided presentation actually defines a homeomorphism.

## Prior scope

Huang and Ye, [*Minimal sets in almost equicontinuous systems*, 2004, Lemma 2.1 and Theorem 2.3](https://www.mathnet.ru/eng/tm450), already used slow aligned ramps to produce uniformly rigid transitive nonminimal systems and described all their minimal sets. That does not imply ToM. In their Section 2 example, for each \(0<a<1\), the rescaled sequence \(a y\) is in the orbit closure, by starting at a constituent \(B_{n_\ell}^{j}(0)=(1-j/m_\ell)B_{n_\ell}\) with \(1-j/m_\ell\to a\). It is nonconstant and hence not minimal by their list; its range is bounded by \(a\), so it cannot be transitive because the original range contains \(1\). The version above uses the different, already established ToP classification of Downarowicz–Ye, with the odometer congruence preventing seam error from the intact master frames. A targeted primary search did not locate an earlier affirmative answer to the exact uniform-rigidity question; this is not a certification of priority.
