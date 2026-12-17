# Nonnegative Ollivier curvature in 5-connected surface triangulations

**Theorem.** Let G be the simple 1-skeleton of a locally finite simplicial triangulation of the sphere (finite) or the plane (possibly infinite), without boundary. Assume G is 5-vertex-connected and has nonnegative Ollivier–Ricci curvature for its half-lazy simple random walk. Then every vertex has degree five or six. Consequently counting/degree volume doubles with a universal constant, the original walk satisfies the rootwise discrete-time bound E_o[d(o,X_n)^2]≤C n, and a scale-invariant (dilated-ball) Poincaré inequality holds. In fact there is a uniform quadratic relative volume bound |B(o,R)|/|B(o,r)|≤C(R/r)^2 for integers R≥r≥1.

Local finiteness of the simplicial triangulation is intrinsic to the topological surface and all stars are finite. For the infinite case, graph 5-connectivity means that deletion of fewer than five vertices leaves a connected graph. It excludes every separating cycle of length at most four, where separating means there are graph vertices on both sides. A bounded degree is **not** assumed: the local argument gives it. The key new statement is the extension of a local degree bound to nonnegative curvature; the analytic consequence is from classical polyhedral comparison. [Esperet–Semaan, arXiv:2610.10307v2 §7.1](https://arxiv.org/html/2610.10307v2#S7.SS1) establish the same degree bound for **strictly positive** curvature on finite plane triangulations (as part of their finite classification). Their bound explicitly uses strict positivity at equality cases. We use their two-fan local model but include and exhaust the previously unexcluded nonnegative equality cases.

## 1. Exact local model and reduction to maximum degree a=7,8,9,10

At v of degree a, enumerate its neighbors v_0,...,v_{a−1} cyclically. The link is an induced cycle: a chord of this link would yield a separating triangle through v. A vertex outside N[v] cannot be adjacent to two nonconsecutive link vertices, because the resulting quadrilateral through v separates the two arc sectors of the link. In particular it has at most two link neighbors. An edge v_i v_{i+1} has exactly two common neighbors v and w_i, on its two faces, since an additional triangle on that edge would be separating. The w_i are outside N[v] and pairwise distinct. Let b_i=d(v_i). Each v_i has its three inner neighbors v,v_{i−1},v_{i+1}, its two shared outer neighbors w_{i−1},w_i and b_i−5 private outer ones between them in the cyclic fan; all the privates are distinct and adjacent to exactly one inner link vertex. These statements also follow from [Esperet–Semaan, Observation 6.1 and Lemma 6.2](https://arxiv.org/html/2610.10307v2#S6). The union of the star at v, the triangles v_i v_{i+1}w_i, and the exterior fans at each v_i is a simplicial disk: in cyclic order its outer ring consists of w_{i−1}, then the privates of i, then w_i. Distinct listed vertices cannot identify by the incidences just proved. The listed fan triangles fill the interior of this disk, so any extra edge between outer ring vertices is a chord on its **exterior** side.

A chord cannot have cyclic gap two or three on the outer ring. Its shorter consecutive arc would form a triangle or quadrilateral with v on the other side. The complementary region on the short-arc side has no vertices by 5-connectivity; otherwise that cycle is separating. A triangulation of this empty triangle or quadrilateral then leaves at least one of the intervening ring vertices with no extra incident edge on that side except its two ring edges (a quadrilateral has at most one diagonal). Its known inner link neighbors number at most two, giving degree at most four, a contradiction. This argument also applies on the plane: an empty region of a simple triangular or quadrilateral boundary in a locally finite triangulation can only be the finite polygonal disk. All possible actual chords thus form a noncrossing subset of the chords of cyclic gap at least four.

We now give the local saturation test, which also reproduces Esperet–Semaan Lemma 6.3. On the edge x=v,y=v_i, put f(v)=0, f(v_i)=1. Let p=v_{i−1}, q=v_{i+1} be its two common neighbors, let X consist of the a−3 remaining inner neighbors of v, and let Y consist of the b−3 outer neighbors of v_i, where b=b_i. With f(p)=f(q)=0, f(X)=−1, f(Y)=1, all Lipschitz constraints hold: every difference-two private pair is nonadjacent by the local model. Curvature implies Δf(v_i)−Δf(v)≤0 for any saturated 1-Lipschitz f, where Δ is simple nonlazy P−I; this follows directly from half-lazy contraction. The displayed f gives Δf(v_i)−Δf(v)=1−4/a−3/b. As all degrees are at least five by connectivity, no degree a≥11 is possible even in an infinite graph. If any degree ≥7 exists, choose a vertex of maximum degree a∈{7,8,9,10}. The upper bounds on each b_i, by this inequality and b_i≤a, are respectively 7,6,5,5.

## 2. Finite negative-curvature witnesses and why the search is exhaustive

Fix such a vertex with allowed b_i and any possible noncrossing chord subset. On each edge v−v_i use all the following saturation tests. Choose f(p),f(q)∈{0,1}, whose sum is c. Choose a subset Y^+ of h outer neighbors to have value 2 and give the rest value 1. Its endpoint w_{i−1} may be selected only if f(p)=1, and its endpoint w_i only if f(q)=1. Give each X vertex value −1 except those forced to 0 as follows:
1. If f(p)=1 or f(q)=1, force the neighboring X vertex v_{i−2} or v_{i+2}, respectively, to 0.
2. Force any X vertex at distance two from some member of Y^+ to 0.

Write k for the cardinality of this union. These assignments are 1-Lipschitz in the full graph metric. Within each private side the value range has length one; the possible differences of two against p,q, or against the two centers, are checked by the declared adjacencies and the restrictions in the two rules. There is no adjacency between X and Y, and the only differences three are between a −1 member of X and a 2 member of Y, which have distance ≥3 by the second rule. Thus extend by McShane. Direct substitution yields the necessary inequality
ab−4b−3a+(a−b)c+a h ≤ b k.                                    (1)

Distance two between x∈X and y∈Y can be computed without any unknown outside vertices: the intermediate neighbor of x lies either on the inner link (or is v, which cannot reach y) or is one of its listed outer neighbors. In the first case use the fixed incidence of y with its inner neighbors and the inner link edges; in the second use a rim edge or one of the offered chords. Thus relative to any chosen chord subset, k is a known fixed bit mask plus, for each selected chord, the union of its possible contributions. This dependence is monotone.

The verifier below loops over one dihedral representative of each b_i pattern. It searches noncrossing chord subsets by enforcing (1). For a partial choice and an unsatisfied constraint, it rejects if even adding all still-available chords could not reach its threshold. Otherwise every feasible completion must contain at least one chord that adds a bit to that constraint's current mask. Branch on which such chord is first selected; whenever including a chord remove all geometrically crossing chords. When moving to the next branch, exclude completed candidates to respect the “first” convention. This is a finite exhaustive search; it does not rely on curvature at any vertex outside the given shell or on approximate arithmetic. The counts (a, dihedral patterns, feasible patterns, total search nodes) are (7,198,0,1478), (8,30,0,166), (9,1,0,3), (10,1,0,4). Therefore no degree ≥7 exists.

## 3. Analytic consequences (distinct from the local gate)

Give each face the metric of a unit Euclidean equilateral triangle. The complete intrinsic surface is nonnegatively curved in Alexandrov's sense: cone angles at all vertices are d(v)π/3≤2π, and the surface is flat elsewhere. Completeness can be seen as follows. In each triangle, reroute a chord between two boundary points along boundary segments at length at most twice its length (use the 60-degree angle if the points lie on different sides). Applying this to piecewise-linear paths gives d_S≤d_G≤2d_S on vertices. Every surface point is within one of a vertex, so bounded surface sets meet only finitely many unit faces, using the locally finite graph and the graph-metric comparison. This gives properness and completeness. The local-to-global Alexandrov comparison is standard for complete length spaces with cone angles at most 2π; compare [Burago–Gromov–Perel'man, §3](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/386.pdf). For these equilateral triangulations this is equivalently the Higuchi combinatorial curvature formula 1−d(v)/6≥0.

The infinite graph doubling and Poincaré results now follow from [Hua–Jost–Liu, *Geometric analysis aspects of infinite semiplanar graphs with nonnegative curvature*, Theorems 1.1–1.2](https://arxiv.org/pdf/1107.2826), with maximal face degree three. The same transfer works also in the finite spherical case, or directly as follows. Partition the area of each triangle equally into vertex Voronoi pieces, each within distance one from its vertex. The resulting vertex cells have area comparable to counting or degree measure, uniformly. Then surface area at radius r/2−1 is bounded by a constant times |B_G(o,r)| and the latter is bounded by a constant times area at radius r+1. Apply the 2D Alexandrov Bishop–Gromov ratio bound; for r≥4 compare radii r/2−1 and R+1, and handle bounded small r with the universal degree bound and the absolute Alexandrov area upper bound. This proves relative quadratic graph growth uniformly, not just an absolute bound.

For Poincaré one may use the same local Hua–Jost–Liu transfer (their equation (1.7) on complete Alexandrov surfaces). Extend a vertex function affinely on each triangle. Its squared L² norm about any constant on a whole unit triangle is comparable to the sum of the three squared vertex deviations (the fixed triangle mass matrix is positive definite), and its energy is comparable to the sum of the three squared edge differences. Triangles incident to B_G(o,r) lie in B_S(o,r+1). Apply the surface Poincaré inequality at radius r+1 and use a fixed larger graph ball to include every triangle meeting the energy domain; all constants are universal. This gives the usual dilated-ball graph inequality on both kinds of surfaces.

Finally under nonnegative Ollivier curvature, the flux-and-distance-martingale proof in §5 of doubling-series-parallel.md derives E_o[d(o,X_n)^2]≤Cn from degree-volume doubling. Its proof works regardless of whether the sphere bounds are linear or quadratic. In particular the result concerns the original half-lazy walk, not only the continuous polyhedral metric.

The triangular lattice lies in the class: translations couple every adjacent one-step law at cost one. Removing at most five vertices leaves it connected: every finite component would meet a removed site on each of six disjoint lattice rays from one of its points; the outside of a large box is connected, giving at most one infinite component. Thus the theorem includes at least a truly two-dimensional unbounded-treewidth nonhyperbolic curved graph. It is not a theorem for lower-connectivity triangulations or general planar graphs.

## 4. Standalone exact verifier (JavaScript)

Run [the standalone verifier](check-plane-triangulations.js) with Node.js. The bit sets of chord indices are arbitrary-precision BigInts; bit sets of inner indices use at most ten bits. The largest numbers entering threshold division are small integers, and the ceiling below is an exact integer operation.

```javascript

const pop=x=>{let k=0;while(x){x&=x-1;k++;}return k;}
function ring(bs) {
  const a=bs.length, nb=Array.from({length:a},()=>[]), S=[], tag=[];
  function make(ns,name){const t=S.length;S.push(ns);tag.push(name);for(const j of ns)nb[j].push(t);}
  for(let i=0;i<a;i++){for(let j=0;j<bs[i]-5;j++)make([i],`t${i}_${j}`);make([i,(i+1)%a],`w${i}`);}
  // nb[i] in linear ring order, but reorder for i=0 so former w_{a-1} first
  nb[0].unshift(nb[0].pop());
  const m=S.length, gap=(u,v)=>{const j=Math.abs(u-v);return Math.min(j,m-j);};
  const E=[], ix=Array.from({length:m},()=>Array(m).fill(-1));
  for(let u=0;u<m;u++)for(let v=u+1;v<m;v++)if(gap(u,v)>=4){ix[u][v]=ix[v][u]=E.length;E.push([u,v]);}
  const eb=E.map((_,j)=>1n<<BigInt(j)), conflict=E.map(([u,v],k)=>E.reduce((z,[x,y],j)=>{
    if(k===j)return z|eb[j];const cross=x!==u&&x!==v&&y!==u&&y!==v&&((x>u&&x<v)!==(y>u&&y<v));return cross?z|eb[j]:z;
  },0n));
  const Cs=[];
  for(let i=0;i<a;i++){
    const b=bs[i], ys=nb[i], Xm=((1<<a)-1)&~((1<<i)|(1<<((i+a-1)%a))|(1<<((i+1)%a))), xadj=[1<<((i+a-2)%a),1<<((i+2)%a)];
    // a source private x sees y at distance 2 if a neighbor inner source reference sees y,
    // or an original ring neighbor of y sees x; all other such two-steps arise via chords.
    const yd=ys.map(y=>{
      let fixed=0;for(let x=0;x<a;x++)if(Xm&(1<<x)){
        if(S[y].some(j=>[(x+a-1)%a,(x+1)%a].includes(j))||nb[x].some(z=>gap(y,z)===1))fixed|=1<<x;
      }
      const opt=new Map();
      for(let z=0;z<m;z++)if(ix[y][z]>=0){const k=ix[y][z], add=S[z].reduce((o,x)=>o|(1<<x),0)&Xm;if(add)opt.set(k,add);}
      return {fixed,opt};
    });
    for(let hi=0;hi<(1<<ys.length);hi++)for(let c=0;c<4;c++){
      if((hi&1)&&!(c&1))continue;if((hi&(1<<(ys.length-1)))&&!(c&2))continue;
      const num=a*b-4*b-3*a+(a-b)*pop(c)+a*pop(hi);
      if(num<=0)continue;const T=Math.floor((num+b-1)/b);
      let fixed=(c&1?xadj[0]:0)|(c&2?xadj[1]:0);const opts=new Map();
      for(let y=0;y<ys.length;y++)if(hi&(1<<y)){
        fixed|=yd[y].fixed;for(const [k,d] of yd[y].opt)opts.set(k,(opts.get(k)??0)|d);
      }
      if(pop(fixed)>=T)continue;const options=[...opts].map(([k,add])=>[k,add&~fixed]).filter(([k,add])=>add);
      Cs.push({i,hi,c,T,fixed,options});
    }
  }
  return {E,eb,conflict,Cs,tag};
}
function solve(bs){
  const {E,eb,conflict,Cs,tag}=ring(bs);let count=0;
  function rec(available,selected){
    count++;
    let best=null, kbest=Number.MAX_SAFE_INTEGER;
    for(const {T,fixed,options} of Cs){
      let mask=fixed;
      for(const [k,add] of options)if(selected&eb[k])mask|=add;
      if(pop(mask)>=T)continue;
      let possible=mask;const list=[];
      for(const [k,add] of options)if((available&eb[k])&&(add&~mask)){possible|=add;list.push(k);}
      if(pop(possible)<T)return null;
      if(list.length<kbest){kbest=list.length;best=list;}
    }
    if(!best)return selected;
    for(const k of best){const r=rec(available&~conflict[k],selected|eb[k]);if(r!==null)return r;available&=~eb[k];}
    return null;
  }
  const z=rec((1n<<BigInt(E.length))-1n,0n);
  return {bs, count, value:z===null?null:E.filter((_,k)=>z&eb[k]).map(([u,v])=>[tag[u],tag[v]])};
}
function patterns(a,max) {
 const out=[]; const rec=(bs)=>{
   if(bs.length<a){for(let b=5;b<=max;b++)rec([...bs,b]);return;}
   const name=bs.join(',');let s=name;for(const v of [bs,[...bs].reverse()])for(let i=0;i<a;i++){const w=v.slice(i).concat(v.slice(0,i)).join(',');if(w<s)s=w;}
   if(name===s)out.push(bs);
 };rec([]);return out;
}
function campaign(){
 const res={};for(const [a,hi] of [[10,5],[9,5],[8,6],[7,7]]){const pp=patterns(a,hi),good=[],bad=[];for(const p of pp){const s=solve(p);(s.value===null?bad:good).push(s);}res[a]={cnts:[pp.length,good.length,bad.length],calls:[...good,...bad].reduce((s,x)=>s+x.count,0),good,bad:bad.sort((x,y)=>y.count-x.count).slice(0,2)};}return res;
}

const expected={7:[198,1478],8:[30,166],9:[1,3],10:[1,4]};
for(const [a,s] of Object.entries(campaign())){
  const [total,pass]=s.cnts;
  if(pass!==0||total!==expected[a][0]||s.calls!==expected[a][1])throw Error(JSON.stringify({a,s}));
  console.log(a,total,pass,s.calls);
}

```
