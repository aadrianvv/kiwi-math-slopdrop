# A seven-point negative answer to Deza–Huang–Stephen–Terlaky Question 5.4

In [*Colourful Simplicial Depth*, §5.1](https://arxiv.org/html/math/0506003v2#S5.SS1) (arXiv v2, 19 July 2005; [published version, p. 614](https://www.cas.mcmaster.ca/~deza/dcg2006.pdf#page=18), 2006), Question 5.4 asks whether every maximizer of closed simplicial depth is a limit of maximizers of open simplicial depth. Their \(f(S)\) maximizes the closed count over all query points, while \(g(S)\) maximizes over query points generic relative to the data (equivalently, it maximizes the open count over all queries). We use data in general position, and our local exclusion holds even for nongeneric open queries.

**Proposition.** Take, in order, \(S=(p_1,\ldots,p_7)=((2,2),(6,5),(7,3),(9,0),(4,8),(7,0),(1,10))\). Then \(f(S)=21\), \(g(S)=14\), and \(p_3\) attains \(f(S)\) but has a whole neighborhood of open depth at most \(13\). In particular, the asserted inclusion of maximizing sets is false.

### Global bounds

Write \([a,b]=a_1b_2-a_2b_1\). The absolute determinants of data triples are all positive (minimum \(1\)). For any generic query \(y\), let \(a_i\) be the number of other data rays lying in the strictly counterclockwise semicircle of the ray \(p_i-y\). A triangle misses \(y\) exactly when its three rays fit in an open semicircle. In that case its unique first ray is the first ray after the unique gap larger than \(\pi\). Thus its count is \(\sum_i\binom{a_i}{2}\). Also \(\sum_i a_i=21\) because each pair contributes to exactly one count. Discrete convexity gives open depth \(\le 35-7\binom32=14\). This also bounds the open depth at every nongeneric query, since all interior triangles persist at nearby generic queries. The integer query \(y=(6,4)\) is generic: the absolute two-ray determinants there have minimum \(1\). Its seven counts \(a_i\) all equal \(3\), so its depth is \(14\).

At a nonsample query \(x\), the data pairs whose segments contain \(x\) use disjoint endpoints (otherwise three data points are collinear), so there are at most three such segments. A triangle having \(x\) on its boundary has exactly one such edge; hence the number \(b\) of boundary triangles is at most \(3\cdot5=15\). For small opposite generic perturbations \(x\pm\epsilon v\), every interior triangle persists on both sides and exactly one of the two contains \(x\pm\epsilon v\) for each boundary triangle. One perturbation therefore has depth at least \(\operatorname{depth}_{\rm cl}(x)-\lfloor b/2\rfloor\), and \(\operatorname{depth}_{\rm cl}(x)\le14+7=21\).

The convex hull is the hexagon with vertices \(7,1,6,4,2,5\) counterclockwise, and \(p_3\) lies strictly inside. The minimum determinants \([p_j-p_i,p_k-p_i]\), over \(k\ne i,j\), for the six consecutive directed hull edges \(ij\) in this order are \(22,4,4,1,1,5\). At each hull vertex the only incident triangles are the \(15\) containing it as a vertex. At \(p_3\) the six nonincident triangles containing it are \(124,145,246,247,456,457\), all strictly; these can be counted by three cyclic determinant signs on each triangle. Therefore its closed depth is \(15+6=21\).

### The local gap

In a sufficiently small neighborhood of \(p_3\), each nonincident triangle has constant indicator (no edge passes through \(p_3\)), giving open count \(6\). For \(i\ne3\) set \(v_i=p_i-p_3\). The tangent wedge of incident triangle \(3ij\) is the positive hull of \(v_i,v_j\). Orient the pair so that \([v_i,v_j]>0\). A direction \(u\) lies in its open wedge exactly when \([v_i,u]>0\) and \([u,v_j]>0\).

The six rays in circular order are \(1,6,4,2,5,7\); their successive determinants \(15,6,1,1,9,41\) are positive. For every successive pair \(ij\) (cyclically) its sum \(v_i+v_j\) is interior to that sector. The open wedge count on these sectors, from the two strict determinant tests above, is
\[
\begin{array}{c|rrrrrr}
ij&16&64&42&25&57&71\\ \hline
\text{count}&6&3&2&5&6&7 .
\end{array}
\]
Off any one of these positive rays the count is constant in the sector. No point on a ray can give a larger open count, since every open triangle persists under a slight perturbation. Hence the local open depth is at most \(6+7=13\), as claimed.

### Compact exact replay

The code below simply checks the determinant certificates; the upper bounds above are independent of a search over query points.

~~~python
from itertools import combinations

P = [None,(2,2),(6,5),(7,3),(9,0),(4,8),(7,0),(1,10)]
ids = range(1,8)
def sub(a,b): return (a[0]-b[0],a[1]-b[1])
def det(a,b): return a[0]*b[1]-a[1]*b[0]
def side(i,j,x): return det(sub(P[j],P[i]),sub(x,P[i]))
assert min(abs(side(i,j,P[k])) for i,j,k in combinations(ids,3)) == 1
q=(6,4)
assert min(abs(side(i,j,q)) for i,j in combinations(ids,2)) == 1
assert [sum(det(sub(P[i],q),sub(P[j],q))>0 for j in ids) for i in ids] == [3]*7

H=[7,1,6,4,2,5]; edges=lambda L: zip(L,L[1:]+L[:1])
assert [min(side(i,j,P[k]) for k in ids if k not in (i,j))
        for i,j in edges(H)] == [22,4,4,1,1,5]
def in_tri(T,x):
    s=[side(i,j,x) for i,j in edges(list(T))]
    return min(s)>0 or max(s)<0
J=[i for i in ids if i!=3]
assert [T for T in combinations(J,3) if in_tri(T,P[3])] == [
    (1,2,4),(1,4,5),(2,4,6),(2,4,7),(4,5,6),(4,5,7)]

v={i:sub(P[i],P[3]) for i in J}
def in_wedge(i,j,u):
    if det(v[i],v[j])<0: i,j=j,i
    return det(v[i],u)>0 and det(u,v[j])>0
E=[1,6,4,2,5,7]
assert sorted(E)==J and [det(v[i],v[j]) for i,j in edges(E)] == [15,6,1,1,9,41]
assert [sum(in_wedge(a,b,tuple(x+y for x,y in zip(v[i],v[j])))
            for a,b in combinations(J,2))
        for i,j in edges(E)] == [6,3,2,5,6,7]
~~~

This is a deterministic companion to the planar sampled-vertex correction in the asymptotic simplicial-median work, not a second count of that theorem. Targeted searches for Question 5.4, its exact open-versus-closed maximizing-set statement, and its author/title returned the original formulation but no direct earlier resolution inspected.

## Reviewed companion from the December campaign

# K1361 independent targeted audit GROUP K0485 (same simplicial-depth questions 5.4/5.5) with substantive new scope rather than duplicate. Closed planar smooth median law Gaussian optimum plus nearest Poisson displacement if threshold exceeded, nonnormal; expectation exact n^-1 excess all d≥2. Arcones–Chen–Giné 1994 Remark 3.4 explicitly raises closed planar question; open CLT already prior. [Deza et al. 2006 §5.1](https://www.sfu.ca/~tstephen/Papers/csd.pdf#page=17) expected deepest count, only asymptotic here not finite sample formula. Audited two-direction angular containment kernel, population Hessian and projection, localized VC U-process chaos and bounds, diagonal bonus, Gaussian–Poisson joint limit, strict argmax gap and UI. Angularly balanced extension replaces isotropic coefficients by normal law and gives open negative spikes, correctly credits open CLT. Radial α>1 companion L1 Taylor control and local projection entropy/Bernstein permit α=2 critical nonhomogeneous PPP and α<2 dense sample marks; α>2 sparse; critical nonnormal via outward Gaussian tail ratio. α≤1 companion signed angular total-variation scaling, homogeneous Gaussian field with unique directional maximizer from conditional convex derivative across first spherical harmonics, dense marks and UI; stretched Gaussian radial tail. These are strong associated results; do not make a new problem count, but K0485 umbrella merits re-ranking above its seven-point counterexample alone. Jentsch–Nagy–Wendler 2026 fixed point depth is distinct (arXiv:2608.11131). Attach lead+3 companions. See [arcones-chen-gine-planar-simplicial-median-and-deza-expected-maximum](supporting/arcones-chen-gine-planar-simplicial-median-and-deza-expected-maximum.md); [simplicial-median-angularly-balanced-extension](supporting/simplicial-median-angularly-balanced-extension.md); [simplicial-median-logarithmic-and-strong-cusp](supporting/simplicial-median-logarithmic-and-strong-cusp.md); [simplicial-median-radial-density-phase-diagram](supporting/simplicial-median-radial-density-phase-diagram.md).
