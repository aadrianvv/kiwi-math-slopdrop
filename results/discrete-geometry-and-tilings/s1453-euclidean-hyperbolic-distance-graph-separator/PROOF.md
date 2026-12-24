# A finite Euclidean distance graph separates flat from negative curvature at every scale

Research draft, 18 December 2026. The proof and integer certificate were independently checked. Exact priority for the scale-uniform finite separator remains provisional pending comparison with the full text of Farrahi (1981). This is not a new Euclidean or hyperbolic Beckman–Quarles theorem.

**Theorem.** For each integer \(n\ge2\) there is one finite graph that has a unit-distance realization in \(\mathbb R^n\) but has no realization by edges of a common positive length in \(\mathbb H^n\), at any length. Here a target realization is allowed to identify nonadjacent vertices and to create further equal-distance pairs. Conversely, for each positive \(r\), the distance-\(r\) graph of \(\mathbb H^n\) contains a finite graph with no unit-distance realization in \(\mathbb R^n\). Thus the two whole distance graphs in equal dimension are incomparable under graph homomorphism at any pair of positive scales.

The first finite graph is specified recursively by a constant number of simplex operations; the number of vertices is bounded by \(O(n^4)\). It does not depend on the proposed hyperbolic edge length.

## 1. Transporting a simplex diameter

For \(0<a\le b\) in either geometry, let \(T(a,b)\) be the distance between the two points at distance \(b\) from each member of a regular \(n\)-point simplex of edge length \(a\), and put \(D(a)=T(a,a)\). These two points exist and are exactly two.

In Euclidean geometry the \(n\) anchors span an \((n-1)\)-dimensional affine subspace, and their squared circumradius about the centroid is \((n-1)a^2/(2n)\). The two points are opposite heights above that centroid, giving
\[
 T_{\rm E}(a,b)^2=4b^2-\frac{2(n-1)}{n}a^2.
 \tag{1}
\]
In hyperbolic geometry normalize the curvature to \(-1\), let \(x=\cosh a,\ y=\cosh b\), and use the future Lorentz hyperboloid with pairing \(-\cosh d\). The anchor Gram matrix is \((x-1)I-xJ\), so their span is Lorentz nondegenerate with a one-dimensional spacelike complement. Its normalized future centroid \(o\) pairs with each anchor by \(-\sqrt{(1+(n-1)x)/n}\), as follows by summing the Gram rows. The common points are \(\lambda o\pm \sqrt{\lambda^2-1}\,v\) for a unit spacelike perpendicular \(v\), where \(\lambda^2=ny^2/(1+(n-1)x)>1\). The regular anchor simplex itself exists, for instance by embedding a scaled Euclidean regular simplex in a constant-time hyperboloid section. Hence
\[
 \cosh T_{\rm H}(a,b)=G(x,y):=\frac{2ny^2}{1+(n-1)x}-1,\qquad
 \cosh D_{\rm H}(a)=F(x):=G(x,x).
 \tag{2}
\]
In either geometry \(T(a,b)>b\). In (1) this is immediate from \(b\ge a\); in (2) the worst case for fixed \(b\) is \(a=b\), where
\[
 F(y)-y=\frac{(y-1)((n+1)y+1)}{1+(n-1)y}>0 .
\]

**Finite transfer lemma.** Suppose a source-to-target distance implication has already been enforced by finite gadgets for \(a\mapsto a'\) and \(b\mapsto b'\) on arbitrary source pairs, with \(0<a\le b\) and \(0<a'\le b'\). Then one can enforce \(R=T_{\rm source}(a,b)\mapsto R'=T_{\rm target}(a',b')\) by a finite gadget. Indeed, for a desired source pair \(p,q\) at \(R\), place the regular simplex at the appropriate position so that \(p,q\) are its common \(b\)-neighbors; this is possible by two-point homogeneity. Attach the existing gadgets to each anchor pair and each anchor-endpoint pair. This forces the images of \(p,q\) to be either equal or at \(R'\). To exclude collapse, choose \(z\) with \(d(p,z)=R,\ d(q,z)=b\), possible by strict triangle inequalities, and attach the same weak gadget to \(p,z\) and the known \(b\)-gadget to \(q,z\). If \(p,q\) collapsed, the latter would make the image distance of \(p,z\) equal \(b'\), incompatible with the values \(0,R'\) of the weak gadget. All gluing can be done inside the given source space; intersecting unintended vertices can only strengthen the constraints. At the base a desired edge just is the original fixed distance. The construction uses source-geometric placements and length relations only: the very same finite graph works for every target radius for which all listed strict inequalities are valid.

## 2. A failed commutation in negative curvature

The Euclidean squared-length formula is homogeneous and linear in the two squared inputs. Consequently, for every Euclidean \(r>0\),
\[
 D(T(r,D(r)))=T(D(r),D^2(r)).
 \tag{3}
\]
Indeed, with \(q=2(n-1)/n,\ k=4-q\), both squared lengths are \(k(4k-q)r^2\). Use \(r=1\) and choose a pair at the common distance (3) in \(\mathbb R^n\). On that pair glue the two recursively constructed finite transfer gadgets for the left and right expressions. In both the source and the target, all intermediate \(T\) pairs have first input at most second input and all output inequalities in the finite transfer lemma apply. If \(m(t)\) counts supplementary vertices of a gadget for a length \(t\), the construction gives \(m(T(a,b))\le 2n+1+2\binom n2 m(a)+(4n+1)m(b)\), with \(m(r)=0\). Thus \(m(D(r))=O(n)\), \(m(T(r,D(r)))=O(n^2)\), and \(m(D^2(r))=O(n^3)\). The two final expressions, and hence their glued graph, cost \(O(n^4)\).

For a proposed hyperbolic length let \(x>1\) be its cosine hyperbolic. The two forced hyperbolic cosines are
\[
 F(G(x,F(x)))\quad\hbox{and}\quad G(F(x),F(F(x))).
 \tag{4}
\]
They are distinct: the second is strictly larger. The following exact polynomial certificate covers all real \(x>1\) and all integer \(n\ge2\) simultaneously. Put \(h=n-1,\ u=2n,\ P=1+hx,\ Y=ux^2-P,\ Q=P+hY,\ Z=uY^2-PQ,\ W=uY^2-P^3\). Then \(F(x)=Y/P,\ F(F(x))=Z/(PQ),\ G(x,F(x))=W/P^3\). Substituting into (4), the second minus the first equals \(u\) times
\[
 \frac{P^2(P^3+hW) Z^2-W^2 Q^3}{P^3 Q^3(P^3+hW)} .
 \tag{5}
\]
The denominator is positive by the preceding formulas. The numerator has 156 nonzero coefficients in \(h-1=n-2,\ x-1\), all positive, including coefficient \(65536\) at bidegree \((0,2)\). The following executable verification uses integer arithmetic and no libraries beyond the standard collection type. Polynomials are finite maps on exponent pairs.
~~~python
from collections import defaultdict

def add(p, q, sign=1):
    r = defaultdict(int, p)
    for e, c in q.items():
        r[e] += sign*c
    return {e:c for e,c in r.items() if c}

def mul(*ps):
    r = {(0,0):1}
    for p in ps:
        s = defaultdict(int)
        for (i,j), c in r.items():
            for (k,l), d in p.items():
                s[i+k,j+l] += c*d
        r = dict(s)
    return r

one = {(0,0):1}
h = {(0,0):1,(1,0):1}          # 1 + (n - 2)
x = {(0,0):1,(0,1):1}          # 1 + (x - 1)
u = mul({(0,0):2}, add(h,one))
P = add(one,mul(h,x))
P3 = mul(P,P,P)
Y = add(mul(u,x,x),P,-1)
Q = add(P,mul(h,Y))
Z = add(mul(u,Y,Y),mul(P,Q),-1)
W = add(mul(u,Y,Y),P3,-1)
N = add(mul(P,P,add(P3,mul(h,W)),Z,Z),mul(W,W,Q,Q,Q),-1)
assert len(N)==156 and N[(0,2)]==65536 and min(N.values())>0
~~~
Thus no fixed hyperbolic radius realizes this one Euclidean graph.

## 3. The reverse obstruction by growth

Starting from fixed \(r>0\) in \(\mathbb H^n\), put \(r_j=D_{\rm H}^j(r)\). The Euclidean image length of an \(r_j\)-pair under a distance-\(r\mapsto s\) implication would have to be \((2+2/n)^{j/2}s\), by repeated finite transfer. But from (2),
\[
 \cosh D_{\rm H}(r)\le \frac{2n}{n-1}\cosh r, \qquad
 D_{\rm H}(r)\le r+\log(4n/(n-1)).
\]
Therefore \(r_j=O(j+1)\). Any pair at hyperbolic distance \(r_j\) can be joined by at most \(r_j/r+2\) edges of length \(r\): proceed along its geodesic by full \(r\)-steps and bridge the leftover of length less than \(r\) by two \(r\)-edges through opposite-radius sphere intersection (available since \(n\ge2\)). The image triangle inequality bounds its length by \(s(r_j/r+2)\), contradicting exponential growth for some finite \(j\). The finite graph consists of that one path and the finite nested gadget for the same pair. The choice of \(j\) does not depend on \(s>0\).

## 4. Source and priority

The noncollapse transport with regular simplexes is classical. A. V. Kuz'minykh, [*On a characteristic property of isometric mappings* (1976), Theorem 1](https://www.mathnet.ru/links/0b9582023019265d1537bc076698c567/dan39686.pdf#page=1), already gives the stronger equal-curvature hyperbolic rigidity across two proposed lengths (even for multivalued maps). The detailed 1979 [primary proof](https://www.mathnet.ru/eng/smj3884) uses an equal-distance-pair transport of the same type. Its second theorem is restricted-domain Euclidean rigidity, not a flat versus negative-curvature result. Farrahi's [*A characterization of isometries of absolute planes* (1981)](https://link.springer.com/article/10.1007/BF03322964) is cited by Benz for same-geometry rigidity; its full text was not available in this initial check. There is no priority claim for that historical same-space theorem, nor for a planar wheel as an isolated obstruction.

The exact new proposed statement is the **single finite universal separator for each dimension from flat to any strictly negative curvature**, via the opposite-simplex identity (3) and strict sign (5), together with finite incomparability. A targeted search for Euclidean/hyperbolic equal-distance graph homomorphisms, curvature detection by finite unit-distance graphs, and the internal/comparator repositories did not locate the exact all-dimensional, scale-uniform statement. No claim is made for different source and target dimensions, positive curvature globally, or arbitrary variable curvature.