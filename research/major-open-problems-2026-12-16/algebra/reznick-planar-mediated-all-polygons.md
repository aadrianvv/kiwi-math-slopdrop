# Every even convex lattice polygon with at least four vertices is H

**Theorem.** Let \(P\subset\mathbb R^2\) be a convex lattice polygon with at least four extreme vertices. Every nonvertex lattice point of \(P\) is the midpoint of two distinct lattice points of \(P\). Equivalently, every nonvertex lattice point of \(2P\) is the sum of two distinct lattice points of \(P\); in particular, the maximal mediated set for the even vertices of \(2P\) is \(2P\cap\mathbb Z^2\). With the companion exact Reznick triangle classification, this describes every convex even lattice polygon. The count concerns extreme vertices, not extra designated points inside a triangle.

### 1. Excluding a fourth vertex

A boundary nonvertex \(x\) is the midpoint of its two neighbors along the lattice edge. Suppose an interior lattice point \(x\) of \(P\) is not a midpoint. Triangulate \(P\) using only its extreme vertices. If \(x\) lies on a triangulation edge, again the neighboring points along that edge give a midpoint pair. Thus \(x\) lies strictly inside a triangle of three extreme vertices, and is not a midpoint even there. By the midpoint part of the companion theorem, all three edges of this triangle are primitive and \(x\) has integral heights \((k,k,1)\), \(k\ge1\). In the normal form \(T_{2k+1}\) the point is \((1,1)\). Using the integral coordinate map
\[
 (X,Y)\longmapsto (i,j)=(Y-2X+1,\ X-1)
\]
puts \(x\) at \(O=(0,0)\) and the triangle vertices at
\[
 A=(1,-1),\quad B=(-1,0),\quad C=(0,k).
\]
They remain extreme in the transformed polygon. The polygon cannot contain any of \((1,0),(-1,1),(0,-1)\): these are the reflections through \(O\) of \(B,A,(0,1)\), respectively, and \((0,1)\in[O,C]\).

Consider any other extreme vertex \(D=(m,j)\), integral. The map \((i,j)\mapsto(-i,j+i)\) swaps \(A,B\), fixes \(O,C\), and preserves the set of the three forbidden points, so assume \(m\ge0\). If \(m=0\), \(j<0\) would force \((0,-1)\in[O,D]\), while \(j>k\) would put \(C\) strictly inside \([O,D]\), contrary to extremality. Other such \(D\) lie at \(C\) or inside the triangle and are not extra extreme vertices. If \(m=1\), values \(j\ge0\) give \((1,0)\in[A,D]\); values \(j\le-2\) give a point \((0,j/2)\in[B,D]\), hence force \((0,-1)\) by joining it to \(O\). The value \(j=-1\) is \(A\).

Finally let \(m\ge2\). The segment \([B,D]\) has heights \(j/(m+1)\) at \(i=0\) and \(2j/(m+1)\) at \(i=1\). If \(j\le-m-1\) the first and \(O\) force \((0,-1)\); if \(j\ge0\) the second and \(A\) force \((1,0)\). So \(-m\le j\le-1\). But \([C,D]\) has height \((k(m-1)+j)/m\) at \(i=1\), which must be negative or it and \(A\) again force \((1,0)\). Thus \(j\le-k(m-1)-1\). For \(k\ge2\) this contradicts \(j\ge-m\). For \(k=1\) only \(j=-m\) remains, making \(A\) a strict intermediate point of \([O,D]\), also impossible. Therefore the triangle has no additional extreme vertex of the polygon, proving the assertion.

### 2. Distinct sums and priority

For every lattice point \(q\in2P\), a unimodular triangulation of \(P\) gives \(q=y+z\) with \(y,z\in P\cap\mathbb Z^2\), by the same integer barycentric coordinates as for the triangle theorem. If \(q\notin2\mathbb Z^2\) then \(y\ne z\) automatically; if \(q=2x\) is not an extreme vertex, the midpoint assertion supplies the distinct pair. The distinct-sum property is exactly that all points of \(2P\cap\mathbb Z^2\) can belong to the mediated set.

[Powers--Reznick 2019, §5](https://arxiv.org/pdf/1909.11008#page=7) distinguish distinct from potentially equal summands and give a dilation theorem for simplices; they credit Handelman's result for arbitrary polytopes when the summands need not be distinct. For all undilated planar polygons with at least four extreme vertices the distinctive content here is exactly distinctness at the even targets. The [2026 JOTA paper on extremal mediated graphs, §§3 and Future Research](https://link.springer.com/content/pdf/10.1007/s10957-026-03048-5.pdf#page=25) handles general supports computationally and still lists the planar triangle dichotomy, not the above polygon result. Targeted searches for the all-polygon distinct-midpoint or H assertion did not locate exact prior. This is the same Reznick planar package, not an unrestricted non-simplicial claim in higher dimensions.
