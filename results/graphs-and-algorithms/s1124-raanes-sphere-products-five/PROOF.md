# Fixed cyclic generators: the high-chromatic sphere method bottoms out at five

This completes the [mixed](hedetniemi-five.md) and [odd](hedetniemi-odd.md) obstructions. We use [Raanes's generator convention](https://arxiv.org/abs/2608.07818v1), not the all-nonidentity-elements convention. In particular a graph edge tests proximity under a generator or its inverse only.

For a fixed integer \(a\ge2\), let \(B_a(d,\epsilon)\) be the graph on the unit sphere \(S^{2d+1}\) in \(\mathbb C^{d+1}\) given by scalar rotation through \(2\pi/a\), with tolerance \(\epsilon\). All statements are unchanged for any choice of primitive scalar \(a\)-th root. Radii are positive and smaller than the generator displacement.

**Theorem.** For fixed orders, in large dimensions and for all sufficiently small positive radii (which may depend on the dimensions):

1. The individual chromatic numbers tend to infinity precisely for prime-power orders. At any other fixed order there is a uniform upper bound of five.
2. If \(a,b\) are powers of the **same prime**, the chromatic numbers of \(B_a(d,\epsilon)\times B_b(e,\eta)\) tend to infinity as \(\min(d,e)\to\infty\).
3. If \(a,b\) are powers of **distinct primes**, the product has chromatic number exactly five.

The diverging lower bounds here apply uniformly in the radii, as does the lower bound of five in (3). A simultaneous sufficient dimension for that lower bound, writing \(a=p^i,b=q^j\), is
\[
 d\ge 2(ab+1)a/p,\qquad e\ge 2(ab+1)b/q .
\]
The earlier notes use only ordinary cohomology and give sharper thresholds in the prime cases. In particular, if both factors can be made arbitrarily high chromatic at **fixed** cyclic orders, no such family of full sphere products in arbitrarily high dimensions can achieve four colors. This is not a result on arbitrary finite graph products, partial subgraphs of sphere products, or the possibility of keeping dimensions small relative to **varying** orders.

## 1. The fixed point test

Here is the prime-power version of the elementary index test we use. For \(r=p^i,\ i\ge1\), let \(C_r\) act freely on \(S^{2d+1}\) by a primitive scalar and let \(L\) be the line bundle of a primitive character over the quotient. Write \(\theta=1-[L]^{r/p}\) in complex \(K^0\). Then
\[
              \theta^N\ne0 \quad\text{if }d\ge N r/p.         \tag{1}
\]
Indeed the standard lens space calculation is
\[
  K^0(S^{2d+1}/C_r)=\mathbb Z[t]/((1-t)^{d+1},1-t^r),
\]
with \([L]=t^h\) for \(h\) a unit modulo \(r\); see [Karoubi, K-Theory, Chapter IV, p.188](https://web.ma.utexas.edu/users/abhishek/files/k-theory/karoubi.pdf#page=205). Equivalently, use the sphere bundle of the \(r\)-th power of the tautological line over complex projective space: its \(K\)-theory Gysin sequence quotients the projective space ring by \(1-t^r\) since \(K^1(\mathbb CP^d)=0\), and the tautological line pulls back to a primitive character line. At a primitive complex root \(\xi\) of order \(r\), vanishing of the proposed power would imply divisibility of \((1-\xi^{hr/p})^N\) by \((1-\xi)^{d+1}\) in \(\mathbb Z[\xi]\). Taking field norms to \(\mathbb Q\) would give \(p^{d+1}\mid p^{Nr/p}\), impossible. Here \(1-\xi\) has norm \(p\) by the cyclotomic polynomial at 1, and \(\xi^{hr/p}\) has order \(p\).

Conversely, let \(Y\) be a compact polyhedron with a principal \(C_r\)-cover \(\widetilde Y\), and define \(L,\theta\) from this cover. If there is a \(C_r\)-equivariant map of \(\widetilde Y\) into the complement of the full-group fixed set of a finite simplicial \(C_r\)-complex of dimension at most \(D\), then
\[
                      \theta^{D+1}=0.                          \tag{2}
\]
To see this, subdivide barycentrically. On the nonfixed locus use the open stars of vertices corresponding to simplices not stabilized by the full group. They cover, since the barycenter of a stabilized simplex is fixed. Stars for a given simplex dimension are disjoint. On the preimage of one orbit of such stars there is an equivariant map into \(C_r/H\) for the corresponding proper stabilizer \(H\), by the star label. The character defining \(L^{r/p}\) is trivial on \(H\); hence this line is trivial on the quotient of that preimage, as seen by using the resulting circle-valued function as a trivializing section. Thus \(\theta\) vanishes on each of \(D+1\) open subsets covering \(Y\). Shrink to closed subcomplexes still covering after subdivision of \(Y\); the relative product in \(K\)-theory gives (2). The same proof applies to a closed subpolyhedron of a quotient by restricting the cover.

In particular, an equivariant map from \(S^{2d+1}\) as above into a fixed-point-free \(C_r\)-complex of dimension \(D\) is impossible for \(d\ge(D+1)r/p\). Fixed-point-free means no points fixed by **all** of \(C_r\); intermediate stabilizers are allowed.

## 2. First consequences

A proper \(k\)-coloring of \(B_a\) induces a \(C_a\)-map to \(\operatorname{Hom}(C_a,K_k)\) by the finite partition-of-unity construction in [the mixed note, §1](hedetniemi-five.md). As there, \(C_a\) as a graph is the generator cycle (for \(a=2\), just an edge). A point fixed by its full cyclic shift is impossible since consecutive probabilities have disjoint support. The dimension is finite for fixed \(k,a\), so §1 proves divergence when \(a\) is a prime power.

For two factors a \(k\)-coloring induces a \(C_a\times C_b\)-map to
\[
 H_k=\operatorname{Hom}(C_a\times C_b,K_k)
\]
by taking the distributions at all orbit points, using that all simultaneous signed moves in the two factors are product edges. If \(a,b\) are powers of the same prime, assume \(a\ge b\). Take the order-\(a\) diagonal subgroup generated by the pair of generators. On the target the generator has no fixed point, since a simultaneous forward move is always an edge. On the source, a sphere of dimension \(2\min(d,e)+1\) with free primitive order-\(a\) scalar action maps equivariantly to the product. For the standard generators take the inclusion into the first factor and normalized coordinatewise \(a/b\)-th powers into the second. For other generators use a positive exponent yielding the correct scalar. The test in §1 proves (2) of the theorem.

For distinct odd prime powers, the proof of [the odd note, §1](hedetniemi-odd.md) already applies to the target \(H_4\): one connected component cannot contain both a first-factor-fixed and a second-factor-fixed point. The component containing the image is invariant and has dimension at most \(D=ab\) (sum the consecutive support bounds using regularity). Restricting to the appropriate sphere and applying §1 now proves the lower bound of five.

## 3. Mixed prime powers

It remains to prove the lower bound when \(a\) is a power of two and \(b\) an odd prime power. Suppose we have \(F:S^{2d+1}\times S^{2e+1}\to H_4\) equivariant for the shifts \(A,B\) by one on the first and second coordinates respectively. The dimension of \(H_4\) is at most \(D=ab\) as above.

Use [the odd note's](hedetniemi-odd.md) diamond grid, now with periods \((a,0),(0,2b)\). Thus \(F_P(x,y)\) for \(P\in H_4\) is the normalized affine interpolation of the signed centered color distributions \((-1)^x(P_{xy}-\mathbf1/4)\) at the lattice sites \(x\equiv y\bmod2\). Use horizontal diagonals throughout. The nonvanishing argument there applies without change. With the convention that \((AP)_{ij}=P_{i+1,j}\) we have
\[
 F_{AP}(x,y)=-F_P(x+1,y+b),\qquad
 F_{BP}(x,y)= F_P(x,y+b+1).
\]
In particular the \(B\) action on \(y\) has order \(b\).

Take the same parity double cover as in [the mixed note, §2](hedetniemi-five.md), now by disk fillings of the \(y\)-loop \(F_P(0,\cdot)\), with circle parameter \(e^{\pi i y/b}\). Lift \(B\) by precomposing on the disk by the rotation through \(\pi(b+1)/b\), giving \(\widehat B^b=1\). Lift \(A\) by first transporting a disk class along the family of loops \(F_P(x,\cdot)\), \(0\le x\le1\), then replacing the transported disk \(f(z)\) by \(-f(-z)\). These are commuting lifts: transport is path lifting in the parity cover of the loop space, and it commutes with the fixed rotations of the disk and the antipodal action on the sphere. They commute with the sheet involution \(D_0\). A priori \(\widehat A^a\) could be a sheet permutation, a point addressed below.

* For \(A\)-fixed \(P\), the map \(F_P\) is independent of \(x\) by horizontal splitting and satisfies \(F_P(x,y+b)=-F_P(x,y)\). Hence \(\widehat A\) has no fixed point by the odd-degree gluing argument of the mixed note.
* Over \(B\)-fixed \(P\), the \(\widehat B\) action fixes both sheets because \(b\) is odd. There is a preferred continuous sheet preserved by \(\widehat A\). Indeed if vertical splitting were used, \(F_P\) would depend on \(x\) alone, making the \(y\)-loops constant with their constant fillings. For our horizontal splitting transport this choice along the continuous interpolation between the two splittings. This commutes with \(\widehat A\): transporting around the square of \(x\)-positions and splitting parameters gives the same endpoint class in either order. Thus \(A'=D_0\widehat A\) exchanges the two pieces of the \(\widehat B\)-fixed set.

Lift \(F\) from the simply connected spheres' product \(X\) to the parity cover. It intertwines \(B\) with \(\widehat B\) by odd order, and \(A\) with either \(\widehat A\) or \(A'\) by connectedness. Restrict the cover to the entire preimage of the component of \(H_4\) containing \(F(X)\). Here \(\widehat A^a=1\): it covers the identity, fixes a point by the lifted equivariance and evenness of \(a\), commutes with the sheet involution and so fixes the full fiber, then is the identity by transport on the connected base. Thus each choice gives a cyclic action on a finite complex (subdivide and lift the base simplices). Intertwining \(\widehat A\) is impossible by §1 on the first sphere. So the lift intertwines \(A'\).

On \(Y=X/\langle B\rangle\) let \(\theta\) be the class of §1 for this cover of order \(b\). By restriction to a lens-space slice, \(\theta^{2(D+1)}\ne0\) in the stated dimensions. On the other hand \(z=\theta^{D+1}\) vanishes away from two separated regions exchanged by \(A\), as follows. In \(Y\) the preimages of the two pieces of the \(\widehat B\)-fixed set are disjoint closed sets exchanged by \(A\); take disjoint closed polyhedral neighborhoods \(N_+,N_-\) of these preimages, exchanged by \(A\). This is possible by fine invariant subdivision with an invariant metric: the two preimages have positive separation if nonempty, and \(A^2\) preserves each. On the closed subpolyhedron outside their interiors the lift maps the covering space into the nonfixed locus, so (2) gives the claimed vanishing there. Here we may take regular simplicial neighborhoods (or unions of sufficiently fine closed stars with disjoint closures) and subdivide further for their frontiers.

By the relative exact sequence and excision, \(z=z_++z_-\) with \(z_\pm\) supported in the interiors of \(N_\pm\), meaning lifted from the relative groups for their closed complements. Indeed collapsing the complement of both interiors gives a wedge of the two corresponding quotients. The map \(A\) acts trivially on \(K^0(Y)\), by scalar isotopy in its independent sphere factor. Thus each \(z_\pm\) is also supported on the opposite side by pullback. Every pairwise product, including squares, vanishes by the relative cup product. This contradicts \(z^2\ne0\), completing the lower bound.

## 4. Five colors for any coprime pair

Let \(a,b\ge2\) now be any coprime orders. Use \(G=C_a\times C_b\) acting on \(S^3\subset\mathbb C^2\) by independent coordinate rotations through angles
\[
  \omega_h=\begin{cases}
  \pi & h\text{ even},\\
  \pi(1-1/h) & h\text{ odd}
  \end{cases}
 \quad(h=a,b).
\]
There is a \(G\)-equivariant map from any finite-dimensional free simplicial \(G\)-complex into this sphere. Indeed [the mixed note, §4](hedetniemi-five.md) only uses that the two factors have fixed points on the target, trivial action on homotopy groups and coprime orders in the transfer argument. Thus the product of the given spheres maps equivariantly to this target. Also a **single** generator sphere of order \(ab\) admits an equivariant map for the simultaneous action, since its generator identifies by CRT with the pair of generators. Both applications have free actions admitting finite equivariant triangulations, using joins of polygonal circle boundaries and subdivision of product cells.

If neither order is 3, every simultaneous signed move in \(S^3\) has dot product strictly below \(-2/3\) with the original vector. Thus the five-color largest-coordinate test of [the odd note, §2](hedetniemi-odd.md) works robustly, i.e. for all sufficiently small angular perturbations. Uniform continuity gives the result on the original spheres. The case where one order is 3 follows from the following explicit common five-cone partition, again robust.

### Short rotation certificate

Use row vectors in \(\mathbb R^4\). It suffices to separate the two simultaneous moves \(T\) given by block diagonal rotation matrices
\[
 R(c,s)=\begin{pmatrix}c&s\\-s&c\end{pmatrix},\qquad
 T=R(-1/2,\sqrt3/2)\oplus R(\cos\beta,\sigma\sin\beta)
\]
where \(\sigma=\pm1,\ 4\pi/5\le\beta\le\pi\). Their inverses automatically work as well. This covers the other order since it is even or odd and at least five.

Let \(V\) have rows
```
 -7   67  -115  -47
 -7   67   107  -63
105   -9     8  110
-103   1     5   67
 11 -126    -5  -67
```

The first four have determinant \(263403972\), and \(-V_5\) is the positive linear combination of them with coefficients
\[
 65870666/65850993,\quad 14638023/14633554,\quad
 7344949/7316777,\quad130934861/131701986 .
\]
Thus the five closed cones generated by omitting one row cover \(\mathbb R^4\): from any coefficient vector subtract a multiple of the strictly positive relation until all coefficients are nonnegative and one is zero.

For \(\sigma=-1,+1\), respectively, use the following matrices \(W^\sigma\):
```
-53 -31  65  44
-25 -29 -84  28
-50  35  19 -77
 66 -46  -5 -66
 39  87 -15  61

-27 -32  96  17
-51 -30 -56  51
-49  35 -29 -72
 70 -49  -5 -69
 38  84  23  57
```

For every \(i\ne j\),
\[
 V_j(W_i^\sigma)^t\ge20,\qquad
 -V_j T(W_i^\sigma)^t\ge20.                         \tag{3}
\]
Hence the cone omitting row \(i\) is strictly separated on the unit sphere from its rotated image by this linear functional. This produces five colors by arbitrary choice of a containing cone. Compactness of the closed spherical cones gives a positive robustness margin.

Here is an integer check of (3). Use \(866025/10^6\le\sqrt3/2\le866026/10^6\), and enclose \((\cos\beta,\sin\beta)\) in the convex hull of
\[
 (-1,0),\ (-1,325/1000),\
 (-809/1000,587/1000),\ (-809/1000,588/1000).
\]
Indeed \(x=\cos\beta\le-(1+\sqrt5)/4<-809/1000\). The lower line \(y=(587/191)(1+x)\) lies below the arc: \(y/(1+x)=\tan(\beta/2)\ge\cot(\pi/10)>587/191\) on the arc away from \(\pi\), by squaring using \(\cos(\pi/5)=(1+\sqrt5)/4\). For the upper line \(y=325/1000+(263/191)(1+x)\), the intercept exceeds \(\sqrt{1+(263/191)^2}\), so it is above the unit disk. Because the matrices depend affinely on the parameters it suffices to test the listed rational vertices.

```python
from itertools import product
V=[[-7,67,-115,-47],[-7,67,107,-63],[105,-9,8,110],[-103,1,5,67],[11,-126,-5,-67]]
W=[[[-53,-31,65,44],[-25,-29,-84,28],[-50,35,19,-77],[66,-46,-5,-66],[39,87,-15,61]],[[-27,-32,96,17],[-51,-30,-56,51],[-49,35,-29,-72],[70,-49,-5,-69],[38,84,23,57]]]
U=[(-1000,0),(-1000,325),(-809,587),(-809,588)]
checks=[]
for k, i, j, b, (c,s) in product(range(2),range(5),range(5),
                                  (866025,866026),U):
    if i==j: continue
    s *= 2*k-1
    x,y,z,t=V[j]
    vt=[-500000*x-b*y, b*x-500000*y,
        1000*(c*z-s*t),1000*(s*z+c*t)]
    h=W[k][i]
    checks += [10**6*sum(x*y for x,y in zip(V[j],h)),
               -sum(x*y for x,y in zip(vt,h))]
assert len(checks)==640 and min(checks)==20000000
```

This proves the upper bound for coprime factors and for a single order having at least two distinct prime divisors (split into two coprime nontrivial factors). Together with §§1–3 this completes all claims. \(\square\)
