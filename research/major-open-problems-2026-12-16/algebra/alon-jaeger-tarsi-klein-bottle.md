# Alon–Jaeger–Tarsi over F5 through Euler genus two

Research companion, 18 December 2026. The preceding toroidal-support theorem and its §§1–3 are the input. We add the nonorientable case, not a separate conjecture or unrestricted F5 claim.

**Theorem.** If the bipartite nonzero-entry support of \(A\in\mathrm{GL}_n(\mathbb F_5)\) embeds in any closed surface of Euler genus at most two, there is \(x\in(\mathbb F_5^*)^n\) with \(Ax\in(\mathbb F_5^*)^n\). Thus sphere, projective plane, torus and Klein bottle are all included. We use Euler genus \(2-\chi\) of a connected closed surface. No larger-genus claim is made. The closest sparse and large-prime prior is cited in the toroidal note; focused Klein bottle / genus searches did not locate this extension.

## 1. Flat Klein-bottle and deck normal forms

In a minimum-order bad matrix among supports embeddable in the Klein bottle, all arguments in §§1–2 of the toroidal note apply unchanged. Deletion, star contraction and attachment of coordinate-row leaves preserve embeddability in this same surface. The support is connected. Cap the boundary of its regular neighborhood to get a cellular embedding with Euler characteristic at least zero: every complementary connected surface with \(q\ge1\) boundary circles has Euler characteristic at most \(q\), and capping contributes \(q\). With column degrees at least four, the bipartite Euler calculation forces \(\chi=0\) and quadrilateral faces. The inverse-diagonal and two-column arguments yield four-regularity, maximum two common row neighbors for any two columns, and alternating coefficient ratio \(-1\) on every face. The capped surface is either a torus, already covered, or a Klein bottle. The sphere and projective-plane cases are already ruled out by the strict Euler bound \(e<2v\).

The same square development as in the toroidal proof gives a plane grid with columns \((i,j)\in\mathbb Z^2\), rows its unit-square centers, and a properly discontinuous cocompact deck group \(\Gamma\) of grid isometries acting freely and preserving the two vertex classes. Reference coefficients \(b\) at SW, SE, NW, NE are \(1,1,1,-1\). Integrating the trivial alternating ratios over the plane gives \(a_{rv}=\alpha_r\beta_v b_{rv}\) as before. A nonzero function \(f\) on the column grid with the same deck multipliers as \(\beta\), and nowhere-zero stencil
\[
  Lf(i,j)=f(i,j)+f(i+1,j)+f(i,j+1)-f(i+1,j+1),
\]
gives the solution by descending \(x=f/\beta\). It suffices to check one representative for each deck orbit of rows: these sums are proportional under deck maps since \(a\) is invariant and \(f/\beta\) will be invariant.

Every orientation-preserving deck map is a translation. The linear parts of all orientation-reversing maps are thus the same reflection \(R\), because their pairwise products have identity linear part. By a grid isometry before choosing the reference coefficients, \(R\) can be taken as horizontal-coordinate reversal or coordinate swap. Projection of the translation parts onto the reflection axis is a homomorphism from \(\Gamma\) to a discrete subgroup of \(\mathbb R\), since the directions here have integer or half-integer scalar coordinates in grid units. It is nonzero by cocompactness. Its kernel consists of translations along the perpendicular axis: a reversing isometry with zero parallel displacement would have fixed points. The kernel is nonzero and cyclic because the translations of the double cover form a rank-two lattice. Choose a positive generator of its image and an element \(G\) over it. This \(G\) must reverse orientation, or the kernel and \(G\) would generate only translations. Thus \(\Gamma=\langle T,G\rangle\) with \(T\) the primitive perpendicular translation and \(GTG^{-1}=T^{-1}\). In the axial case take \(T(i,j)=(i+a,j)\), \(G(i,j)=(-i+b,j+c)\), with \(a,c>0\); in the diagonal case take \(T(i,j)=(i+a,j-a)\), \(G(i,j)=(j+b,i+c)\), with \(a>0\) and \(b+c>0\).

## 2. Axial glide

Translation \(T\) has constant column multiplier \(k\). In the chosen reference stencil, \(G\) switches the signs on top, not bottom, corners: \(b_{Gr,Gv}/b_{r,v}=(-1)^{y_v-j}\) if the row square has bottom height \(j\). Since \(a\) is invariant and the plane incidence graph connected, the column multiplier is \(\beta_{Gv}/\beta_v=\ell(-1)^{y_v}\) for a constant \(\ell\in\mathbb F_5^*\). The conjugation relation and preservation of \(y\) by \(T\) give \(k=k^{-1}\). Recenter the \(i\)-coordinate and optionally replace \(G\) by a translate \(T^mG\); this changes \(b\) by even integers and multiples of \(a\). We can use \(b=1\) unless \(a,b\) are both even, when we use \(b=0\). Necessarily \(a\ge3\): \(a=1\) identifies corners of a square; \(a=2,c\ge2\) gives the four common row neighbors from the toroidal proof (the representative square corners differ by at most one vertically, so the glide does not merge them); \(a=2,c=1\) identifies \((0,0)\) with \((b,1)\) in its square after this normalization.

Set \(X_{i+a}=kX_i\), and use \(f(i,j)=X_i\) on \(0\le j<c\), extending by the given multipliers. This is consistent because the \(T\) and \(G\) multipliers have the same conjugation relation; reduction to the strip is unique in the vertical coordinate. Interior stencils are \(2X_i\), and the top seam is
\[
        X_i+X_{i+1}+\ell(X_{b-i}-X_{b-i-1}). \tag{A}
\]
If \(k=1\), constant \(X=1\) works. Suppose \(k=-1\).

For \(b=1\), put \(X_0=1,\ X_1=r,\ X_2=\cdots=X_{a-1}=-1\). The only special indices modulo \(a\) are \(0,1,a-1\), where (A) is respectively
\[
        1+r+\ell(r-1),\qquad r-1,\qquad -2+\ell(1+r).
\]
Use \(r=2\) for \(\ell\in\{1,3\}\) and \(r=3\) for \(\ell\in\{2,4\}\). All other positions have both pairs constant and give \(2X_i\).

For \(b=0\) (even \(a\)), if \(\ell=-1\) recenter by \(a/2\) and replace the normalized generator by \(TG\), preserving \(b=0\) while switching the sign of \(\ell\). For \(\ell=1\) use \(X=(1,2,-1,\ldots,-1)\). Since \(a\ge4\), its special indices \(0,1,a-2,a-1\) are distinct, and (A) gives \(3,1,1,-3\) there. For \(\ell\in\{2,3\}\), use \(X=(1,2,\ldots,2)\); the two special indices \(0,a-1\) give \(3(1+\ell)\) and \(1-\ell\). Thus all axial glides are covered.

## 3. Diagonal glide

Use \(s=i+j,\ d=i-j\), and write \(P=b+c,\ \delta=b-c\). Translation \(T\) fixes \(s\) and adds \(2a\) to \(d\); \(G\) adds \(P\) to \(s\) and sends \(d\) to \(\delta-d\). Recenter by an integer grid translation so \(\delta\in\{0,1\}\), \(\delta\equiv P\bmod 2\). Here the canonical stencil is invariant under the coordinate swap, so both column multipliers \(k,\ell\) are constant and \(k=k^{-1}\). We have \(a\ge2\), since \(a=1\) identifies opposite corners via \(T\). Also \(P\ge3\): if \(P=1,2\), the normalized \(G\) sends \((0,0)\) to \((1,0)\) or \((1,1)\) respectively, forbidden corner identifications.

Take \(X_{d+2a}=kX_d\) and set \(f(i,j)=X_d\) for \(0\le s<P\), extending by the multipliers. The parity constraint \(d\equiv s\bmod2\) is preserved by each deck map in the sense that \(G\) changes both by \(\delta\bmod2\). Interior stencils reduce to \(X_{d-1}+X_{d+1}\). At \(s=P-2\), the upper-right corner moves across the seam, giving
\[
       X_d+X_{d-1}+X_{d+1}-\ell X_{\delta-d}\ne0
                     \quad(d\equiv\delta\bmod2).
       \tag{B}
\]
At \(s=P-1\), all three forward corners cross the seam; relabel the transverse coordinate by \(d\mapsto\delta-d\) and divide by \(\ell\). The resulting condition is
\[
       X_{d-1}+X_{d+1}-X_d+\ell^{-1}X_{\delta-d}\ne0
                    \quad(d\text{ odd}).
       \tag{C}
\]
This accounts for all corner types, including \(P=3\). These tests and the interior test are sufficient.

For \(k=1\) use \(X_d=1\) at even \(d\) and \(X_d=t\) at odd \(d\). The interior test holds for \(t\ne0\). If \(\delta=0\), (B) and (C) become \(1+2t-\ell\ne0\) and \(2+(\ell^{-1}-1)t\ne0\); if \(\delta=1\), they become \(t+2-\ell\ne0\) and \(2-t+\ell^{-1}\ne0\). At most two values of \(t\) are excluded, so choose \(t\in\mathbb F_5^*\).

For \(k=-1\), put \(N=2a\). A triple \((m,r,t)\) below means the base \(X_0=1,\ X_d=r\) for \(1\le d\le m,\ X_d=-1\) for \(m<d<N\), then multiply the odd entries by \(t\) and extend antiperiodically. The four entries in each table row correspond to \(\ell=1,2,3,4\) in order.
\[
\begin{array}{c|c|cccc}
N&\delta&1&2&3&4\\\hline
4&0&(2,2,2)&(2,2,1)&(2,2,1)&(2,2,2)\\
4&1&(2,3,2)&(2,2,1)&(2,2,1)&(2,3,2)\\
6&0&(2,2,1)&(2,2,3)&(2,2,2)&(2,2,3)\\
6&1&(2,2,1)&(2,3,2)&(3,2,2)&(2,2,4)\\
8&0&(2,3,3)&(3,2,1)&(2,2,2)&(2,2,3)\\
8&1&(2,3,3)&(2,3,2)&(3,2,2)&(2,3,2)\\
\ge10&0&(2,3,3)&(3,3,2)&(2,2,2)&(2,2,3)\\
\ge10&1&(2,3,3)&(2,3,2)&(3,2,2)&(2,3,2)
\end{array}
\]
Here is why checking \(N=10\) in the last two rows suffices for all larger even \(N\). For \(d=0,\ldots,m+1\), all four tested entries (with their parity multipliers) are independent of \(N\): a negative reflected index is extended with a minus sign from the long \(-1\) plateau at its right. For \(d=N+\delta-m,\ldots,N-1\), use the distance \(N-d\) as index; the three local base entries are \(-1\), including \(X_N=-1\) if needed, and the reflected entry is the negative of its base entry at index \(N+\delta-d\in[1,m]\). The middle indices \(m+2\le d<N+\delta-m\) have all local base entries \(-1\) and the reflected base entry \(+1\); their tests depend only on parity, and the middle interval has both parities already for \(N=10\) because \(m\le3\). This yields an exact finite table calculation, with no untested larger parameters.

The exact verifier below checks the table, and also replays the axial formulas for the representative periods \(3\le a\le12\) as a redundant diagnostic (the axial proof is analytic).
```python
from itertools import product
T = range(1, 5)
W = {
  4: (((2,2,2),(2,2,1),(2,2,1),(2,2,2)),
      ((2,3,2),(2,2,1),(2,2,1),(2,3,2))),
  6: (((2,2,1),(2,2,3),(2,2,2),(2,2,3)),
      ((2,2,1),(2,3,2),(3,2,2),(2,2,4))),
  8: (((2,3,3),(3,2,1),(2,2,2),(2,2,3)),
      ((2,3,3),(2,3,2),(3,2,2),(2,3,2))),
 10: (((2,3,3),(3,3,2),(2,2,2),(2,2,3)),
      ((2,3,3),(2,3,2),(3,2,2),(2,3,2))),
}

def X(x, d):
    q, j = divmod(d, len(x))
    return (-x[j] if q % 2 else x[j]) % 5

diagonal = 0
for N, delta, ell in product(W, (0,1), T):
    m,r,t = W[N][delta][ell-1]
    x = [((1 if d==0 else r if d<=m else -1) * (t if d%2 else 1)) % 5
         for d in range(N)]
    for d in range(N):
        v,w = X(x,d), X(x,d-1)+X(x,d+1)
        assert w%5
        if d%2 == delta:
            assert (v+w-ell*X(x,delta-d))%5
        if d%2 == 1:
            assert (w-v+pow(ell,-1,5)*X(x,delta-d))%5
    diagonal += 1

axial = 0
for a,b,ell in product(range(3,13), (0,1), T):
    if b==1:
        r = 2 if ell in (1,3) else 3
        x = [1,r]+[4]*(a-2)
    elif a%2 or ell==4:
        continue
    elif ell==1:
        x = [1,2]+[4]*(a-2)
    else:
        x = [1]+[2]*(a-1)
    assert all((X(x,i)+X(x,i+1)+ell*(X(x,b-i)-X(x,b-i-1)))%5
               for i in range(a))
    axial += 1
assert (diagonal,axial) == (32,55)
print("PASS", diagonal, axial)
```
