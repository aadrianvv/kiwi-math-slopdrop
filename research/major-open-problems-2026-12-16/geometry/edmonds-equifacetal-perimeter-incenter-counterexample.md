# Dimension seven refutes Edmonds's perimeter-and-incenter criterion

In [Allan L. Edmonds, *The center conjecture for equifacetal simplices*, Adv. Geom. 9 (2009), 563–576](https://doi.org/10.1515/advgeom.2009.027), §5.1 (printed p. 569, [author full text](https://www.researchgate.net/publication/243105743_The_center_conjecture_for_equifacetal_simplices)), **Center Conjecture Version 3** asks whether a vertex-uniform simplex with incenter equal to centroid must be equifacetal. Here vertex-uniform means that every vertex has the same multiset of incident edge lengths. Sections 4.1, 6 and 7 prove the criterion for dimensions at most six. The example below is in dimension seven. It distinguishes Version 3 (a specific criterion with the perimeter centers) from Version 2 (existence of some finite list), which it does not refute. Both the squared edge lengths and the centered Gram matrix here are rational.

## 1. Eight vertices in two blocks

Label vertices by the disjoint union \(A\sqcup B\) of two copies of \(H=(\mathbb Z/2)^2\). Its four real characters, called \(1,\chi_1,\chi_2,\chi_3\), give an orthonormal basis of each block using columns \(\chi_i(x)/2\). In these coordinates specify the centered Gram matrix \(G\) separately on the four orthogonal two-dimensional spaces (the same character in \(A,B\), in that order). On the trivial character set
\[
 G_0=\begin{pmatrix}5&-5\\-5&5\end{pmatrix}.
\]
On the three other characters set
\[
 G_i=\begin{pmatrix} a_i&c_i\\ c_i&b_i\end{pmatrix},\quad
 a=(13/16,25/13,13/9),\quad b=(25/13,13/9,13/16),\quad
 c=(3/4,4/3,5/12).
 \tag{1}
\]
In particular \(a_i b_i-c_i^2=1\) in all three cases. Each \(G_i\) with \(i>0\) is positive definite, and \(G_0\) has eigenvalues \(0,10\). Thus \(G\succeq0\) has exactly the constant vector in its kernel. It is the Gram matrix of centered affinely independent vertices \(v_{A,x},v_{B,x}\) in \(\mathbb R^7\). Indeed the constant vector being in the kernel is equivalent to \(\sum v=0\), and no nontrivial null vector with coordinate sum zero exists.

Write \(s=\sum_i a_i=\sum_i b_i\). The entries \(G_{vv}\) are all \((5+s)/4\). For nonzero \(t\in H\), the squared length of an \(A\)-edge of displacement \(t\) is the sum of the two \(a_i\) with \(\chi_i(t)=-1\); the corresponding \(B\)-edge uses the two \(b_i\). As \(t\) ranges over the three nonzero elements, all three pair sums occur once, in either block. The squared length of a cross edge \((A,x),(B,y)\) is
\[
 5+\frac{s-\sum_i c_i\chi_i(x+y)}2.
 \tag{2}
\]
The four values as \(x+y\) varies are pairwise different. Indeed, any two of its four character-sign triples differ at exactly two coordinates, so a collision would force their two distinct positive \(c_i\) to agree. Every vertex has one cross edge of each value. All internal squared lengths are less than \(4\); all cross lengths squared exceed \(5\), since \(s>3\) and \(\sum_i c_i=5/2\). This proves vertex-uniformity and gives two unambiguously recognizable internal cliques. The equality of norms also shows that the circumcenter equals the centroid (not needed by Version 3).

## 2. The incenter and the forbidden block swap

Let \(V\) be the \(7\times 8\) matrix of vertex columns \(v_j\). The barycentric coordinate of \(z\) at vertex \(j\) is
\[
 \lambda_j(z)=\frac18+\langle V G^+ e_j,z\rangle ,
 \tag{3}
\]
where \(G^+\) is the Moore–Penrose inverse. This follows by evaluation at all vertices from \(G G^+=I-\mathbf1\mathbf1^\top/8\). The squared gradient norm in (3) is \(G^+_{jj}\). The three nontrivial blocks of \(G^+\) are \(\left(\begin{smallmatrix}b_i&-c_i\\-c_i&a_i\end{smallmatrix}\right)\) by their common unit determinant; the constant block has diagonal \((1/20,1/20)\). Transforming back to vertices gives diagonal \(\frac14(1/20+s)\) in both blocks. Thus the interior origin is at exactly the same positive distance from all bounding hyperplanes \(\lambda_j=0\), and so is the incenter. For example, no other point can have all its facet distances strictly larger, since all the gradients have equal length and the \(\lambda_j\) sum to one. Equality in the minimum distance instead forces every \(\lambda_j=1/8\), proving uniqueness as well.

An isometry must preserve the internal-edge union, two disjoint complete graphs on four vertices, so it either preserves the blocks or swaps them whole. If it swaps them by \(A_x\mapsto B_{f(x)}, B_y\mapsto A_{g(y)}\), the four distinct cross colors force \(f(x)+g(y)=x+y\) for every \(x,y\in H\). Therefore \(f(x)=x+h\) and \(g(y)=y+h\) for one constant \(h\). But this preserves displacement \(t\), and at each nonzero \(t\) the two blocks have different squared lengths: writing \(k\) for the unique nontrivial character with \(\chi_k(t)=+1\), these are \(s-a_k\) and \(s-b_k\), with \(a_k\ne b_k\). Thus there is no block swap. In particular the vertex action is not transitive. Equifacetal simplices are vertex-transitive by Edmonds [*The geometry of an equifacetal simplex*, Thm. 3.3](https://arxiv.org/abs/math/0408132); equivalently, since this example is vertex-uniform, any isomorphism between vertex-deleted edge-colored graphs extends by the common incident multisets. The simplex is not equifacetal.

## 3. Integer-only standalone replay

The following JavaScript, with no dependencies, uses integer entries for \(QG\) and \(RG^+\), with \(Q=7488, R=37440\). Every arithmetic operation is exact in JavaScript's safe integer range. It checks all 40,320 vertex permutations as a second way to verify the symmetry obstruction. In the output the squared lengths are the displayed numerators over \(7488\).

```js
const N=8, D=1872, D2=9360, Q=4*D, R=4*D2;
const a=[5*D,1521,3600,2704], b=[5*D,3600,2704,1521];
const c=[-5*D,1404,2496,780];
const ha=[468,...b.slice(1).map(x=>5*x)];
const hb=[468,...a.slice(1).map(x=>5*x)];
const hc=[-468,...c.slice(1).map(x=>-5*x)];
const H=(i,j)=>[1,-1,-1,1][i&j];
const matr=(u,v,w)=>Array.from({length:N},(_,i)=>Array.from({length:N},(_,j)=>{
  const z=(i>>2)===(j>>2)?((i>>2)?v:u):w;
  return z.reduce((s,zq,q)=>s+zq*H(i&3,q)*H(j&3,q),0);
}));
const G=matr(a,b,c), P=matr(ha,hb,hc);
function check(test){if(!test)throw Error("certificate failed");}
for(let k=1;k<4;k++)check(a[k]>0 && a[k]*b[k]-c[k]*c[k]===D*D);
const W=Array.from({length:N},(_,i)=>Array.from({length:N},(_,j)=>G[i][i]+G[j][j]-2*G[i][j]));
for(let i=0;i<N;i++){
  check(G[i].reduce((u,v)=>u+v,0)===0 && G[i][i]===17185 && P[i][i]===39593);
  check(JSON.stringify(W[i].slice().sort((u,v)=>u-v))===JSON.stringify(W[0].slice().sort((u,v)=>u-v)));
  check(new Set(W[i]).size===8);
  for(let j=0;j<N;j++)check(G[i].reduce((u,v,k)=>u+v*P[k][j],0)===Q*R*((i===j?1:0)-1/N));
}
let visited=0;const orbit=new Set(),aut=[];
function perm(s,t){
  if(s.length===N){
    visited++;
    for(let i=0;i<N;i++)for(let j=0;j<i;j++)if(W[i][j]!==W[s[i]][s[j]])return;
    orbit.add(s[0]);aut.push(s);
  } else for(let i=0;i<t.length;i++)perm([...s,t[i]],t.filter((_,j)=>j!==i));
}
perm([],Array.from({length:N},(_,i)=>i));
check(visited===40320 && orbit.size===4 && aut.length===4);
console.log({visited,aut:aut.length,orbit:[...orbit],squaredDistanceNumerators:W[0].sort((u,v)=>u-v),denominator:Q});
```