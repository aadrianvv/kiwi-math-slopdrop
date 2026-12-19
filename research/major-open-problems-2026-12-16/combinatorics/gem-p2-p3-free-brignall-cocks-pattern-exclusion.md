# Pattern-freeness of the remaining gem–\(P_2+P_3\) bigenic class

**Proposition.** The finite \((\mathrm{gem},P_2+P_3)\)-free graphs exclude every Brignall–Cocks \((5,6)\)-pattern as an induced subgraph. Hence the class is pattern-free in the sense of [Duron–Mählmann–Toruńczyk, Definition 3.2](https://arxiv.org/pdf/2607.10939#page=5), is monadically dependent by their Theorem 4.1, and satisfies their low-cut-rank Separator Lemma 5.1. In addition, for every fixed \(k\), no flip on at most \(k\) color classes of such a graph has an induced path on \(28k^6+6\) vertices. None of these conclusions asserts that the class is WQO or has bounded clique-width.

This is a finite-certificate structural step on the \((\mathrm{gem},P_2+P_3)\) class, recorded as unresolved in [Korpelainen, Proposition 4.6.1, 2012](https://wrap.warwick.ac.uk/id/eprint/50011/1/WRAP_THESIS_Korpelainen_2012.pdf#page=119), [Dabrowski–Lozin–Paulusma, Open Problem 1(iii), 2016](https://arxiv.org/pdf/1611.03671#page=21), and Dabrowski–Johnson–Paulusma's 2019 [Open Problem 4.20(iii)](https://arxiv.org/pdf/1901.00335#page=32) and [Open Problem 6.14(ii)](https://arxiv.org/pdf/1901.00335#page=49). We use the 2026 pattern theorem as prior. In its latest version Duron–Mählmann–Toruńczyk explicitly leave pattern-free \(\Rightarrow\) bounded rank-width open in Question 1.5, note a counterexample to pattern-free \(\Rightarrow\) 2-WQO in Question 1.6, and use actual 2-WQO to compress well-linked witnesses in Lemma 5.2. That last gate is not bypassed here.

## Exact reduction

A \((m,6)\)-pattern has vertices \((j,i)\), \(0\le j<6,\ 0\le i<m\), with six layers. Each single layer and each pair of nonconsecutive layers is homogeneous. At consecutive layers \(j,j+1\) the choice is one of \(=,\ne,<,>,\le,\ge\) on their row indices. Equivalently it is obtained from a canonical graph with no edges within layers or between nonconsecutive layers, and a word \(w\in\{=,<,>\}^{5}\) for its consecutive pairs, by toggling any of the 21 unordered layer pairs (including a layer with itself). The alternatives \(\ne,\ge,\le\) are the complements of \(=,<,>\), respectively. Thus for each word there are 21 freely assignable flip bits. Simultaneously reversing the row indices swaps \(<\) and \(>\) throughout. Reversing the layers reverses the word and also swaps \(<\) and \(>\) because the comparison arguments exchange. These two symmetries generate the four word transforms in the certificate. No graph of the target class is lost by retaining one word per orbit.

On an ordered five-set there are ten adjacency bits. The sorted degree sequence \(1,1,1,1,2\) determines \(P_2+P_3\): the degree-two vertex takes two of the leaves and the others form the separate edge. The sequence \(2,2,3,3,4\) determines the gem: delete the universal vertex to get degree sequence \(1,1,2,2\), which determines \(P_4\). Hence exactly 90 labelled ten-bit patterns are forbidden. For any one of them to occur on a chosen five-set, each of the ten corresponding flip bits must equal its forbidden adjacency bit XOR its canonical adjacency bit. If the requirements on a repeated layer-pair bit disagree that forbidden graph cannot occur there; otherwise reject precisely the conjunction of the specified flip bits. All five-sets are checked. Two with the same ordered layers and canonical adjacency mask impose identical constraints. The Boolean satisfiability test below uses only unit propagation and trying both values of a free bit, so a failed test is an exact exhaustive certificate.

Restricting to three common row indices preserves a pattern with the same word and flips. Thus one may first test \(m=3\) and test \(m=5\) only for the surviving words. The certificate checks 70 word orbits and finds 15 survivors at \(m=3\), none at \(m=5\). This proves the claimed finite exclusion. DMT Theorem 4.1 now gives monadic dependence. Their Lemma 5.1 makes the structural content precise: there are \(f\) and \(K\) such that whenever \(|X|\ge f(m)\), the whole graph has a partition \(P_1,\ldots,P_m\) with \(X\) meeting each part and cut rank over \(\mathbb F_2\) at most \(K\) between \(\bigcup_{i<j}P_i\) and \(\bigcup_{i>j}P_i\) for each \(j\).

Finally, an induced path of order \(28k^6+6=7(4k^6+1)-1\) contains \(4k^6+1\) disjoint consecutive six-vertex subpaths with a skipped vertex separating every successive pair. Five of them have the same ordered six-letter word of flip colors, by pigeonhole. On these 30 vertices undoing the flip produces a layer-flip of \(5P_6\), a special case of the forbidden \((5,6)\)-patterns (all consecutive pairs start from equality). This rules out the path in any \(k\)-color flip. The argument is for symmetric class-to-class flips and does not rule out more general ordered asymmetric perturbations.

## Reproducible certificate (plain JavaScript, no libraries)

```js
const I=6, edges=[];
for(let i=0;i<5;i++) for(let j=i+1;j<5;j++) edges.push([i,j]);
const forbidden=[];
for(let g=0;g<1024;g++){
  const d=[0,0,0,0,0];
  edges.forEach(([i,j],z)=>{if((g>>z)&1){d[i]++;d[j]++;}});
  const s=d.sort((a,b)=>a-b).join("");
  if(s==="11112" || s==="22334") forbidden.push(g);
}
if(forbidden.length!==90) throw Error("forbidden mask count");
const v=Array.from({length:I},()=>[]); let t=0;
for(let i=0;i<I;i++)for(let j=i;j<I;j++)v[i][j]=1<<t++;
const U=1<<t;
function findClauses(w,m){
  const shape=new Set(), clauses=new Set();
  function add(S){
    const L=S.map(x=>Math.floor(x/m)), A=S.map(x=>x%m);
    let base=0;const bits=[];
    edges.forEach(([i,j],z)=>{
      const x=L[i],y=L[j];
      bits.push(v[x][y]);
      if(y===x+1 && [A[i]===A[j],A[i]<A[j],A[i]>A[j]][w[x]])base|=1<<z;
    });
    const h=L.reduce((a,j)=>a*I+j,0)*1024+base;
    if(shape.has(h))return; shape.add(h);
    for(const g of forbidden){
      let yes=0,no=0;
      for(let z=0;z<10;z++){if(((g^base)>>z)&1)yes|=bits[z];else no|=bits[z];}
      if(!(yes&no))clauses.add((yes|no)*U+yes);
    }
  }
  function visit(next,S){
    if(S.length===5){add(S);return;}
    for(let i=next;i<=m*I-(5-S.length);i++)visit(i+1,[...S,i]);
  }
  visit(0,[]);
  return [...clauses].map(x=>[Math.floor(x/U),x%U]);
}
function SAT(C, assigned=0, value=0){
  let change;
  do{
    change=false;const D=[];
    for(const [mask,w] of C){
      if(mask&assigned&(w^value))continue;
      const free=mask&~assigned;
      if(!free)return false;
      if(!(free&(free-1))){
        assigned|=free;if(!(w&free))value|=free;
        change=true;
      }else D.push([free,w&free]);
    }
    C=D;
  }while(change);
  if(!C.length)return true;
  let p=C[0][0],min=22;
  for(const [mask]of C){
    let n=0,x=mask;while(x){x&=x-1;n++;}
    if(n<min){min=n;p=mask;if(n===2)break;}
  }
  const b=p&-p;
  return SAT(C,assigned|b,value)||SAT(C,assigned|b,value|b);
}
const survivors=[], bad=[];let checked=0;
for(let i=0;i<3**5;i++){
  const w=Array.from({length:5},(_,j)=>Math.floor(i/3**j)%3);
  const W=w.join(""), R=[...w].reverse().join("");
  const z=w.map(x=>[0,2,1][x]), F=z.join(""), FR=[...z].reverse().join("");
  if(W!==[W,R,F,FR].sort()[0])continue;
  checked++;
  if(SAT(findClauses(w,3))){
    survivors.push(W);
    if(SAT(findClauses(w,5)))bad.push(W);
  }
}
if(checked!==70 || survivors.length!==15 || bad.length!==0) throw Error("check failed");
console.log({checked,survivors,bad});
```
