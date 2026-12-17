# The periodic torus dispersion lower constant is not sharp in dimension three

**Theorem.** There is an absolute \(\varepsilon>0\) such that the supremal volume of an empty periodic axis-parallel box for every \(n\)-point set \(P\subset\mathbb T^3\), \(n\ge7\), is at least \((3+\varepsilon)/n\). In fact the stronger two-dimensional statement holds: every \(n\)-label list on \(\mathbb T^2\), with repetitions allowed, has a periodic axis-parallel rectangle of area supremum at least \((3+\varepsilon)/n\) whose interior contains at most one label.

This is about **periodic boxes** and an **absolute strict gap**, not the ordinary nonperiodic square or the exact limiting optimal constant. Open circular intervals of lengths \(<1\) suffice for the suprema. In the three-dimensional application, project a 3D point list onto two coordinates; any one surviving label in the 2D rectangle can be excluded by a third-coordinate interval of length arbitrarily close to 1. Thus the one-label result implies the stated empty-box result. [Ullrich, Math. Comput. Simulation 143 (2018), 186–190, Theorem 1](https://doi.org/10.1016/j.matcom.2015.12.005) gives \(\min(1,d/n)\) for periodic empty-box dispersion. [Breneis–Hinrichs, 2019 preprint, §6 and Theorem 11](https://arxiv.org/pdf/1905.03856#page=10), published 2020, give the adjacent-gap obstruction to exact \(3/n\) for rank-one integrations on \(\mathbb T^3\), not a strict asymptotic gap for general configurations. Focused searches on their question, subsequent torus dispersion bounds, and the one-label variant did not find the unrestricted strict gap. This note subsumes the separate equispaced-marginal strict-gap result, but not the 2D lattice equality classification.

## 1. Localizing near equality

Write \(D_1\) for the two-dimensional one-label supremum, and number the labels \(i\bmod n\) cyclically in the first coordinate, with ties ordered arbitrarily. Let \(g_i\ge0\) be the circular gaps in that coordinate, and \(y_i\in\mathbb T\) the second coordinates. Set \(a_i=ng_i\), extending all sequences periodically. An interval between first-coordinate labels \(i,i+3\) contains at most two labels in its interior. A second-coordinate interval of length tending to 1 excludes any one of these two labels. Therefore
\[
 s_i:=a_i+a_{i+1}+a_{i+2}\le B:=nD_1,\qquad
                  \frac1n\sum_i s_i=3.                          \tag{1}
\]

For a circular list of \(k\ge3\) labels, let \(M(y_i,\ldots,y_{i+k-1})\) denote the maximum sum of two adjacent gaps in its sorted circular order, including gaps of length zero. It is continuous even at ties: locally place the seam away from the finitely many positions and sort on an ordinary interval. Use the first-coordinate slab between the predecessor and successor of the \(k\) labels, spanning \(k+1\) gaps. Its interior contains only labels in the selected list, with boundary ties possibly excluded. Merge the two second-coordinate gaps achieving \(M\) into a circular interval. Its open interior contains at most one label from the selected list: if both gaps are positive the shared point is unique, and if a gap is zero no additional label appears in the open interior. Shrinking deals with length-1 sides. Thus, for \(3\le k\le6<n\),
\[
  \left(\sum_{j=i-1}^{i+k-1} a_j\right)M(y_i,\ldots,y_{i+k-1})
        \le B .                                                \tag{2}
\]
This inequality is trivial when the first-coordinate length is zero.

If no universal gap exists, take lists with \(n\ge7\) and \(B\downarrow3\) (or just \(B\to3\)). These sizes need not tend to infinity. By averaging the nonnegative deficits \(B-s_j\) over cyclic starting indices, choose an index \(i\) whose six deficits \(j=i-1,\ldots,i+4\) have sum at most \(6(B-3)\). Take the eight normalized gaps \(a_{i-1},\ldots,a_{i+6}\) and seven labels \(y_i,\ldots,y_{i+6}\). All gaps are bounded by \(B\); a subsequence converges in this fixed finite compact space. All six limiting triple sums are 3, so the eight gaps are 3-periodic. Write their first three values as \(A,B',C\), with sum 3. Inequality (2) persists on every window within the seven labels by continuity, allowing all zero gaps and repeated labels. For the three consecutive triple windows, \(M\ge2/3\) by averaging the adjacent-gap pairs, so
\[
                          0\le A,B',C\le3/2.                   \tag{3}
\]

## 2. The five-label phase lemma

Take the first five limiting labels and temporarily rename \(B'\) to \(B\), used only for the second phase in this section. The bounds for the three successive triple windows, two quadruple windows, and the five-label window respectively are
\[
 u=\frac3{3+A},\quad v=\frac3{3+B},\quad w=\frac3{3+C},
 \qquad a=\frac3{6-C},\quad b=\frac3{6-A},\quad c=\frac12 .        \tag{4}
\]
Here the phases occur successively starting with the gap before the first label. We show these bounds force \(A=B=C=1\).

For a fixed circular ordering of the five labels \(0,\ldots,4\), use sorted circle coordinates \(\theta_0\le\cdots\le\theta_4\le\theta_0+1\) (indices on \(\theta\) are positions, not labels). For each of the six windows, a pair of adjacent gaps in its subordering is the arc from a position \(i\) to its second successor \(j\). Its width upper bound \(h\) in (4) is the difference inequality
\[
                 \theta_j-\theta_i\le h-\mathbf 1_{\{j<i\}}.
                                                                  \tag{5}
\]
Include also the sorted-coordinate inequalities. Summing inequalities along a directed cycle yields a necessary linear inequality in the six parameters. Circularly start at label 0 and reflect if needed; the 12 orders and their requisite cycle inequalities are certified in §4. The table uses these types:

* **I:** all three pair sums \(u+v,u+w,v+w\) are at least \(3/2\).
* **II:** \(u+v,v+w\ge3/2\), \(2u+v+w,u+v+2w\ge3\), and the specified one of \(u,w\) is at least \(3/4\).
* **III:** \(\min(u,v,w)+a+b\ge2\), plus the displayed auxiliary sum \(2u+c\), \(2w+c\), or \(u+w+c\) at least 2.

Let \(t=\max(A,B,C)\in[1,3/2]\) and \(f(t)=3/(3+t)\). If nonuniform, \(t>1\), and the two smallest of \(u,v,w\) have sum at most
\[
 f(t)+f((3-t)/2)=\frac3{3+t}+\frac6{9-t}<\frac32
\]
since the difference after positive denominator clearing is \(3(t-1)(t-3)<0\). This rules out type I.

For type II and nonuniform phases, the two smallest must consequently be \(u,w\). The double-weight inequalities then require \(u+v+w+f(t)\ge3\). The other two phases have sum \(3-t\) and lie between \(3-2t\) and \(t\); convexity bounds that left side by \(3f(t)+f(3-2t)\). This is strictly convex in \(t\) and equals 3 at both \(1\) and \(3/2\). The only possible nonuniform equality is \(t=3/2\), with the other two phases at the endpoints of their interval, so \(A=C=3/2,B=0\). Then \(u=w=2/3\), contradicting the auxiliary condition.

For type III, \(\min(u,v,w)+a+b\le f(t)+6/(6-t)\le2\); the last inequality is equivalent to \(t(3-2t)\ge0\), with equality within \([1,3/2]\) only at \(3/2\). The first inequality requires both \(A\) and \(C\) equal to \(t\) for equality. Again \(u=w=2/3\) makes every prescribed auxiliary sum \(11/6<2\). Thus only the uniform phases are possible.

## 3. The uniform seven-label contradiction

All eight limiting gaps in §1 now equal 1. The seven circular labels would satisfy \(M\le3/(k+1)\) on every consecutive window of size \(k=3,4,5,6\). This is impossible by the exact finite difference-inequality check in §4: all \(6!=720\) circular orders starting at 0 have a negative-weight cycle. For ties take any compatible circular ordering of the labels; tied sorted coordinates may be equal, including around the seam. All the same difference inequalities (5) still hold. Thus the contradiction applies to arbitrary compactness limits, not just generic ones. This proves the absolute gap. The last check can also be proved by step-pattern analysis, as in the separate equispaced-gap manuscript, but the standalone exact certificate below needs no auxiliary result.

## 4. Finite integer certificate for both steps

For the five labels the table is
\[
\begin{array}{c|l@{\qquad}c|l}
01234&I &01243&III:2u+c\\
01324&II:w &01342&III:2u+c\\
01423&III:2w+c &01432&III:2u+c\\
02134&II:u &02143&III:2u+c\\
02314&I &02413&III:u+w+c\\
03124&I &03214&I .
\end{array}
\]
The code searches only directed simple cycles as certificates for the specified symbolic inequalities, not feasibility over continuous phases. It then tests the seven-label systems by exact integer difference-constraint closure. Edges are stored as (source, destination, symbolic parameter name or None, integer constant). A directed cycle gives the sum of its right sides nonnegative by cancellation of the coordinates.

~~~python
from itertools import permutations

def edges(order, max_k, parameter):
    n = len(order)
    pos = {label: j for j, label in enumerate(order)}
    out = [(j, j-1, None, 0) for j in range(1, n)]
    out.append((0, n-1, None, 1))
    for k in range(3, max_k+1):
        for start in range(n-k+1):
            z = sorted(pos[i] for i in range(start, start+k))
            for j, x in enumerate(z):
                y = z[(j+2) % k]
                out.append((x, y, parameter(k, start), -(y < x)))
    return out

def cycle_inequalities(n, E):
    # Store (sorted multiset of parameter names, lower bound).
    out = set()
    adj = [[] for _ in range(n)]
    for x,y,h,b in E:
        adj[x].append((y,h,b))
    def visit(root, path, names, b):
        for y,h,d in adj[path[-1]]:
            newnames = names + (() if h is None else (h,))
            if y == root:
                out.add(("".join(sorted(newnames)), -b-d))
            elif y not in path:
                visit(root, path+(y,), newnames, b+d)
    for i in range(n):
        visit(i, (i,), (), 0)
    return out

I = {"01234", "02314", "03124", "03214"}
II = {"01324": "w", "02134": "u"}
III = {"01243": "uuc", "01342": "uuc", "01423": "wwc",
       "01432": "uuc", "02143": "uuc", "02413": "uwc"}
seen = set()
for tail in permutations(range(1,5)):
    if tail[0] > tail[-1]:
        continue
    order = (0,) + tail
    key = "".join(map(str, order))
    seen.add(key)
    E = edges(order, 5, lambda k, i: {3:"uvw",4:"ab",5:"c"}[k][i])
    if key in I:
        required = [("uvc",2), ("uwc",2), ("vwc",2)]
    elif key in II:
        required = [("uvc",2), ("vwc",2), ("uuvw",3), ("uvww",3),
                    (II[key]*2+"c",2)]
    else:
        required = [("uab",2), ("vab",2), ("wab",2), (III[key],2)]
    certs = cycle_inequalities(5, E)
    assert all(("".join(sorted(h)), b) in certs for h,b in required)
assert seen == I | set(II) | set(III)

W = {3:315, 4:252, 5:210, 6:180} # 420 * 3/(k+1)
counts = {}
for n in range(4,8):
    feasible = 0
    for tail in permutations(range(1,n)):
        E = edges((0,)+tail, min(6,n), lambda k,i: k)
        INF = 10**9
        d = [[INF]*n for _ in range(n)]
        for i in range(n):
            d[i][i] = 0
        for x,y,h,b in E:
            w = 420*b + (0 if h is None else W[h])
            d[x][y] = min(d[x][y], w)
        for k in range(n):
            for i in range(n):
                for j in range(n):
                    if d[i][k] != INF and d[k][j] != INF:
                        d[i][j] = min(d[i][j], d[i][k]+d[k][j])
        feasible += all(d[i][i] >= 0 for i in range(n))
    counts[n] = feasible
assert counts == {4:6, 5:12, 6:4, 7:0}
~~~

In the numerical part any negative closed walk already precludes the inequalities, so the check is sound independently of the converse feasibility theorem. In both parts the position ordering constraints are present. No sampling, numerical tolerance, or fit is used in either certificate.