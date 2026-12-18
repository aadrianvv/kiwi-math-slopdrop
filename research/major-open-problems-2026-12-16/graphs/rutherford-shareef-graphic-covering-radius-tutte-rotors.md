# Equal Tutte polynomials with a linear covering-radius gap, even for 3-connected simple graphs

**Theorem.** For every integer \(r\ge1\) there are two simple, 3-vertex-connected graphs \(G_r,H_r\), each with \(48r+3\) vertices and \(100r+3\) edges, with equal Tutte polynomials but binary cut-code covering radii
\[
\rho(C(G_r))=23r+1,\qquad \rho(C(H_r))=22r+1.
\]
Here \(C(G)\) is the row space over \(\mathbb F_2\) of the vertex–edge incidence matrix. In particular its associated column matroid is the graphic matroid \(M(G)\). The two radii differ by a positive fraction of the order along this family. The result does not claim the analogous assertion for the cycle code of the same graphs.

**Original question and known priority.** [Rutherford–Shareef, Cameron BCC17.19/DM361 (1999 problem session, published 2001), p.47](https://webspace.maths.qmul.ac.uk/p.j.cameron/bcc/allprobs.pdf#page=47) asks for binary linear codes of equal Tutte polynomial with different covering radii. [Britz–Rutherford (2005), Theorem 1](https://doi.org/10.1016/j.disc.2005.03.002) already answers that unrestricted question. Their two displayed binary rank-six matrices are nongraphic: a Fano minor results by contracting columns \(\{4,6,8\}\) for the first or \(\{3,5,6\}\) for the second, and deleting column 10 or 11, respectively. In the natural surviving coordinate bases the quotient images, in surviving column order, are \(1,2,4,3,7,6,5\) and \(1,2,4,7,3,6,5\) as three-bit masks. Their Theorem 2 for graphical bond codes gives different **coset-leader distributions** at equal Tutte polynomial but equal radius; Theorem 3 gives different bond-code radii at equal **weight enumerator**, not equal Tutte polynomial. Searches for further results on graphic/cographic covering radii, Tutte-equivalent covering radii and signed-rotor examples did not find the 3-connected linear-gap strengthening. The rotor invariance itself is classical [Tutte, *Codichromatic graphs* (1974)](https://doi.org/10.1016/0095-8956(74)90060-4); the contribution is the explicit boundary cut-distance profile and its amplification.

## 1. A profile that amplifies exactly under a common triangle

Write \(\delta_G U\) for the indicator vector of the cut of \(U\subseteq V(G)\). For \(\eta\in\mathbb F_2^{E(G)}\), the distance from the cut code is \(\min_U\operatorname{wt}(\eta+\delta_G U)\); its maximum is the covering radius. Let \(X\) be a piece with three marked hubs \(u_0,u_1,u_2\), no edges among the hubs, and let \(s\in\mathbb F_2^2\) prescribe membership of \(u_1,u_2\) in \(U\) with \(u_0\) out. Define
\[
 f^X_\eta(s)=\min_{\substack{U \subseteq V(X)\\
                    u_0\notin U,\;(\mathbf1_{u_1\in U},\mathbf1_{u_2\in U})=s}}
                    \operatorname{wt}(\eta+\delta_X U),\qquad
 M(X)=\max_\eta\sum_{s\in\mathbb F_2^2} f^X_\eta(s).
\]
The convention on \(u_0\) loses nothing, since complements produce the same cut. If \(\eta\) is switched by adding the cut of a hub subset with state \(h\) and no interior vertices, its profile is translated from \(s\) to \(s+h\).

Glue \(4r\) copies of \(X\) at their respective hubs, leaving all other vertices disjoint, and add the hub triangle once; call this \(X[r]\). For each fixed \(s\), minimizing signs over the interiors separates by pieces, so the global minimum is the minimum over \(s\) of the sum of their profiles plus the error on the hub triangle. The average over the four \(s\)'s is at most \(rM(X)+3/2\), because each triangle edge disagrees with a fixed sign in half the states. This gives the integer upper bound \(rM(X)+1\). For the lower bound, assign each quartet all four hub translates of a maximizing sign pattern for \(X\). The summed piece profile then equals \(rM(X)\) in every hub state. Choose an odd sign pattern on the triangle; every cut of the triangle has even weight and the smallest possible error is \(1\). Thus
\[
 \rho(C(X[r]))=rM(X)+1.
 \tag{1}
\]
If adding the hub triangle to one piece gives a 3-connected graph, so does gluing the pieces as above: after at most two vertex deletions each piece with the shared triangle stays connected and at least one hub remains in common. There are no multiple edges because the pieces have none among their hubs.

## 2. An explicit rooted rotor pair and exact Tutte equality

Use vertex set \(\{0,\ldots,14\}\), write the three four-cycles of labels as \(A_i=i\), \(B_i=4+i\), \(D_i=8+i\) with indices mod 4, and let the hubs be \((12,13,14)\). The rotor \(R\) on labels \(0,\ldots,11\) has the edges
\[
B_iB_{i+2},\quad D_iD_{i+2},\quad
 A_iB_{i+1},\quad A_iB_{i+2},\quad A_iD_{i+1},\quad B_iD_{i+2}.
\]
The first two families are taken as sets of undirected edges, two edges each; the rest have four edges each. Add the stator
\[
 S=\{01,\;(0,14),\;(2,12),\;(2,13),\;(3,12)\},
\]
where \(01\) denotes the single edge \((0,1)\), to form \(X\). In the other piece \(Y\), reflect \(A_i\) to \(A_{-i}\) **only in \(R\)**, leaving the labels \(B_i,D_i\), the hub vertices, and all stator edges as before. Both pieces have 25 edges and no hub–hub edge. Each becomes 3-connected with the shared triangle added, as verified in §3.

For completeness the rotor argument is criterion-exact even with arbitrary stator edges among the terminal set \(A=\{0,1,2,3\}\). An edge subset of a rooted rotor records its size, the number of components not meeting \(A\), and the partition of \(A\) induced by connectivity. The counts for these records are invariant under rotating \(A\), by rotating all three label blocks. Each partition of four cyclic labels is carried by reflection into its rotation orbit: for type \(3+1\) the singleton may be rotated arbitrarily; for \(2+1+1\) only the cyclic distance of the pair matters; for \(2+2\) there is one opposite pairing and the two adjacent pairings are rotations; the other types are trivial. Hence reflection preserves every record count. When glued to any stator that meets the rotor precisely in \(A\), the component count of an edge subset of the union is the sum of the two off-terminal component counts plus the number of blocks in the join of the two terminal partitions. Its edge number is the sum of the two edge numbers. It follows that reflection preserves the rank–size enumerator and hence the Tutte polynomial. Reflect each rotor separately in \(X[r]\); the other pieces and all remaining edges are included in that step's stator. Thus \(X[r]\) and \(Y[r]\) have equal Tutte polynomials.

## 3. Exact finite check, with an independently reproducible certificate

Let \(B_0\) be the subspace of cuts generated by the twelve interior vertex cuts of a piece. For fixed hub state \(s\), the feasible cuts form the translate \(B_0+h_s\) by the cut of that hub subset. In the quotient \(\mathbb F_2^{25}/B_0\), the minimum Hamming weight of a representative equals the graph distance from zero in the Cayley graph whose generators are the images of the 25 single-edge vectors. A path represents its sum with weight at most its length, and any representative gives a path of exactly its Hamming weight. Thus breadth-first search determines all distances. Pivot elimination below constructs canonical quotient representatives, counts all \(8192\) states in both pieces, checks all \(105\) double vertex deletions after adding the triangle, and computes the maximal sum of the four translated distances, giving \(M(X)=23\) and \(M(Y)=22\). The maximizing state profiles in the given order are \((5,6,6,6)\) and \((5,6,5,6)\), respectively. An independent replay uses a spanning tree after identifying the three hubs: lift it to a forest rooted at the three hubs, and for each forest edge use the **root-free** side of its deletion cut to compute its quotient generator. That replay gives exactly the same full histograms. The proof uses only the exact, tiny finite certificate, not a search or floating-point step.

```javascript

const n=15, roots=[12,13,14];
const R=[[4,6],[5,7],[8,10],[9,11],[0,5],[1,6],[2,7],[3,4],
         [0,6],[1,7],[2,4],[3,5],[0,9],[1,10],[2,11],[3,8],
         [4,10],[5,11],[6,8],[7,9]];
const S=[[0,1],[0,14],[2,12],[2,13],[3,12]];
const tri=[[12,13],[12,14],[13,14]];
function check(flip) {
  const reflect=x=>flip&&x<4?(4-x)%4:x;
  const E=R.map(([a,b])=>[reflect(a),reflect(b)]).concat(S);
  for(let u=0;u<n;u++)for(let v=u+1;v<n;v++){
    const allowed=((1<<n)-1)^(1<<u)^(1<<v);
    let seen=allowed&-allowed,old=-1;
    while(seen!==old){
      old=seen;
      for(const [a,b] of E.concat(tri)){
        const m=(1<<a)|(1<<b);
        if((allowed&m)===m&&(seen&m))seen|=m;
      }
    }
    if(seen!==allowed)throw Error("two-vertex deletion disconnects");
  }
  const cut=Array(n).fill(0);
  E.forEach(([a,b],i)=>{cut[a]|=1<<i;cut[b]|=1<<i;});
  const piv=Array(E.length).fill(0);
  function reduce(z){for(let i=piv.length-1;i>=0;i--)if(z>>i&1)z^=piv[i];return z;}
  for(let v=0;v<12;v++){
    const z=reduce(cut[v]);
    if(!z)throw Error("dependent internal cuts");
    piv[31-Math.clz32(z)]=z;
  }
  const moves=[...new Set(E.map((_,i)=>reduce(1<<i)))];
  const d=new Map([[0,0]]), queue=[0];
  for(let j=0;j<queue.length;j++){
    const a=queue[j], da=d.get(a);
    for(const y of moves)if(!d.has(a^y)){d.set(a^y,da+1);queue.push(a^y);}
  }
  if(queue.length!==8192)throw Error("quotient state count");
  const shifts=[0,cut[13],cut[14],cut[13]^cut[14]].map(reduce);
  if(new Set(shifts).size!==4)throw Error("root state collapse");
  let max=-1,w=null,counts={};
  for(const a of queue){
    const z=shifts.map(s=>d.get(a^s)).reduce((x,y)=>x+y,0);
    counts[z]=(counts[z]||0)+1;
    if(z>max){max=z;w=a;}
  }
  return {max,w,profile:shifts.map(s=>d.get(w^s)),counts};
}
const results=[check(false),check(true)];
if(results[0].max!==23||results[1].max!==22)throw Error("covering profile mismatch");
console.log(JSON.stringify(results));

```

Apply (1) to \(G_r=X[r]\) and \(H_r=Y[r]\). Their \(4r\) interiors each have 12 vertices and their three hubs are shared; the \(4r\) edge-disjoint pieces each contribute 25 edges and the hub triangle contributes three. The vertex connectivity is exactly three, because removal of all hubs separates the pieces; the above argument proves connectivity after at most two deletions. This completes the theorem.