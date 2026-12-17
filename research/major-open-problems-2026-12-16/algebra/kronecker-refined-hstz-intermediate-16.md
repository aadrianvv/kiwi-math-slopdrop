# Intermediate doubly optimal HSTZ indices 13, 15, and 16 through 21

This supplement extends the result of [the explicit large-index proof](kronecker-refined-hstz-large-explicit.md) to \(m=13,15,16,17,18,19,20,21\), with the same source \(L\), parameters, and flip conventions. In particular every degree \(n\ge152\), each odd degree from 91 through 103, and each even degree from 120 through 150 is now covered. There is no enumeration of target partitions here. The finite verification loops over eight source indices, their admissible \(r\), and bounded integer sums of target prefixes.

## 1. Previously established constructions, with exact finite inequalities

The width-two through five construction of §3 in the large-index proof applies unchanged for the indices in this note: \(n/5-2\ge r\), \((N_m+r-3)/2\ge T\), and \((N_m+r-3)/5\ge m+b+s-1\). These suffice respectively for the short singleton choices and maximum demand in the two width regimes. The two-row, hook, and exceptional constructions in §6 also apply unchanged for these indices. In the hook band's intermediate-width region, \(h\ge N_m-3m+4\ge2r+7\); the separate high-width regime is conditional only on the chosen width. The two-row residue's first row \(\ge n/2-5\) exceeds every grouped row packet size.

For the other targets with \(W_4\le2m+3\), use the same twisted projection, same exceptional odd-\(m\) \(k=4\) case, and the same ordinary feasibility inequalities of §3 for \(t>q\). In particular \(D=2m-7-(m\bmod2)\), \(p=\lfloor(2m+3)/4\rfloor\) and \(D-p-3\ge4\). The short allocation capacity inequality \(4(n-2m-3-2p)/p-4\ge r\) holds throughout. For \(t\le q\le p\) use the explicit small-cut capacity lower bound from §3, but compare it with the **actual** demands, not a uniform largest one. For each number \(a\le4\) of large-pair colors among the \(t\) colors, the sum is bounded by the top \(a\) large-pair demands plus the top \(t-a\) other demands. Add the upper bound \(a\) on the forbidden-edge cost in the odd case, or zero otherwise. The verifier below checks these inequalities. This accounts for all \(W_4\le2m+3\) in the claimed range.

## 2. Adaptive band and prefix-area check

Assume a remaining nonhook and \(W_4\ge K+5\). As in §4 of the large-index proof, reserve three cells in column one and two in column two. Take the least \(d\le4\) with \(W_d\ge K+5\), and put
\[
 j=\min(8,\lfloor(K-7-d)/d\rfloor).
\]
The clearance condition holds with \(q_{\mathrm{band}}=j\) in the ordinary band lemma, and the reserve's cost in the path capacity is at most five. If the band's extra capacity succeeds after the reservation, the signed band transfer proves the target. Otherwise
\[
 H_j\le S=2r+3+j(d+1)
\]
by the pointwise floor bound and the five reserved cells. If \(d>1\), minimality also gives \(W_{d-1}\le K+4\). The ordinary linked-prefix area inequality ([OpenAI Lemma 6.1](https://mathcommunity.github.io/oai-math-revised/papers/Universal-Tensor-Squares-for-Symmetric-Groups-September-24-2026/main.pdf#page=24)) now excludes the regime if
\[
 n>\max\{S+K+3,\lfloor S(K+4)/(j(d-1))\rfloor\}.
\]
It follows by cutting the diagram after \(j\) columns and \(d-1\) rows: either the corner intersection cell is absent and the two strips cover it, or the remaining corner rectangle has at most \((S/j-d+1)((K+4)/(d-1)-j)\) cells.

## 3. Direct fallback, with adaptive \(k\) and short leading allowance

In the remaining regimes write \(q=h_j\), \(1\le q\le\lfloor S/j\rfloor\); otherwise the tail means \(n\le H_j\le S<n\). The capacities \(h_i\) here are the actual target columns, in decreasing order, not the reduced capacities. Choose the least \(k\ge8\) with
\[
 N_k-2k\ge \max\{q+4,\ S-2m+5-(j-2)q\}.
\]
The checker confirms \(k\le m-2\) wherever it is needed. Leave a parity token for \(s=2\) in one tail column, removing that whole column from the flow and allocating its remaining height, at most \(q-1\), to the staircase type. Such a column exists since \(n>S\).

Write \(\delta={\bf1}_{s=2}\). The paired short allocation capacity from otherwise available tail columns \(i>j\) is at least
\[
 C=\frac{4(n-S-\delta q)}{\max(4,q)}-4
\]
by the clipped-height pairing inequality; in the odd case this also bounds the ordinary capacity from below. If \(C\ge r\) take all of the short allocation from this tail. Otherwise, when \(q\ge4\), take \(a=\min(r,8)\) cells from the last two leading columns \(j-1,j\), split \(\lfloor a/2\rfloor,\lceil a/2\rceil\), and the rest from the tail. For even \(r\) this is an equal-height pair, and an even short remainder is available; for odd \(r\) arbitrary component counts work. The verifier confirms \(C\ge r-a\) and the minimum height condition whenever \(a>0\). These leading columns are distinct from the first two since the checker ensures \(j\ge4\) whenever this leading allowance is used.

Use the same direct projected source packets and color demands from §5 of the large-index proof. There are \(D=2m-2k-\epsilon\) real colors and \(B\ge N_k-4-q\ge0\) units of free capacity. Short-agent columns are mandatory full, via the dummy color; this is the same exact-column repair as in the large-index proof.

For \(t>q\), if any residual column exceeds \(t\) then all \(j\) leading original columns were \(\ge q\), while only the leading columns can exceed \(t\). If at least one of them does, their count \(u\) gives
\[
 \sum(z_i-t)_+\le S-(j-u)q-u t\le S-(j-1)q-t .
\]
Thus with a positive part the right side is at most \(B+(D-t)\) for \(t\le D\), by the adaptive choice of \(k\). The omitted color demand is at least \(D-t\). This verifies all large ordinary cuts.

For \(1\le t\le\min(q,D)\), the residual tail area is at least \(A=N_m+r-S+a-\delta q\). All its capacities are \(\le q\). Integer concavity gives the sharper capacity bound \(\lfloor A/q\rfloor t+\min(t,A\bmod q)\) for this tail: concentrate the total mass in full \(q\)-columns and one remainder, minimizing the sum of \(\min(t,z)\). The full ordinary capacity is therefore at least
\[
 \lfloor A/q\rfloor t + \min(t,A\bmod q)
 +(j-2-2{\bf1}_{a>0})t
 +\min(t,(q-3)_+)+\min(t,(q-2)_+)
 +{\bf1}_{a>0}\big[\min(t,q-\lfloor a/2\rfloor)+\min(t,q-\lceil a/2\rceil)\big].
\]
The first two leading columns lost at most three and two, and only the last two leading columns are affected if \(a>0\). The verifier compares this with the sum of the \(t\) largest demands.

For the mandatory short columns in the tail, use equation (**) of the large-index proof with \(r-a\) substituted for \(r\). The remaining mandatory excess, on the two leading short columns when used, is at most
\[
 (S-(j-1)q-\lfloor a/2\rfloor-t)_+ + (q-\lceil a/2\rceil-t)_+
\]
since \(h_j=q\) and \(h_{j-1}\le S-(j-1)q\). Compare the combined excess with the sum of the \(D-t\) omitted demands; this verifies every dummy cut, including \(t=0,D\). All label height, parity, and interval conditions are exactly the same as in §5 of the large-index proof. The bottom staircase retains the nonhook three-plus-two reservation, and its columns are disjoint from all short columns. This gives both signs.

## 4. Exact arithmetic certificate

The following directly checks the stated finite inequalities. It uses only exactly represented small integers. A bound made fractionally from capacity is compared by cross multiplication and rounding **up**, because actual capacities are integers.


```javascript

let narrow=0, ordinary=0, mandatory=0, excluded=0;
const pack=(a,k=4)=>Array.from({length:k},(_,v)=>Math.floor(a/k)+Number(v<a%k));
const prefix=a=>a.sort((x,y)=>y-x).reduce((A,x)=>(A.push(A[A.length-1]+x),A),[0]);
const mids=(lo,hi)=>{
 const a=[];
 for(;hi>=lo+1;hi-=2)a.push(...pack(2*hi-1));
 if(hi===lo)a.push(lo);
 return a;
};
const pos=x=>Math.max(0,x);
for(let m of [13,15,16,17,18,19,20,21]){
 const N=m*(m+1)/2,K=2*m-1,p0=Math.floor((2*m+3)/4);
 for(let r=1;r<=(m%2?(m-1)/2:3*m/2+2);r++){
  const n=N+2*r,T=K+r,odd=r%2,b=Math.floor(r/2);
  if(n-10<5*r || N+r-3<2*T || N+r-3<5*(m+b+odd)
    || N-3*m+4<=2*r+5) throw Error('width or hook');
  if(4*(n-2*m-3-2*p0)-4*p0<r*p0) throw Error('twisted eta');
  const top=prefix(pack(T-odd)),rest=prefix([...mids(4,m-3),m-2]),D0=2*m-7-(m%2);
  if(D0-p0-3<4)throw Error('twisted saturation');
  for(let q=1;q<=p0;q++)for(let t=1;t<=q;t++)for(let a=0;a<=Math.min(t,4);a++){
   if(t-a>=rest.length)continue;
   const lower=t*(N+r-2*m-3-odd)+q*(3*t+Math.min(t,pos(q-7)));
   if(lower<=(top[a]+rest[t-a]+odd*a-1)*q)throw Error('twisted low cut');
   narrow++;
  }
  for(let d=1;d<=4;d++){
   const j=Math.min(8,Math.floor((K-7-d)/d)),S=2*r+3+j*(d+1);
   if(j<3 || n<=S)throw Error('direct prefix shape');
   if(d>1 && Math.max(S+K+3,Math.floor(S*(K+4)/(j*(d-1))))<n){excluded++;continue;}
   for(let q=1;q<=Math.floor(S/j);q++){
    let k=8;
    while(k*(k+1)/2-2*k<Math.max(q+4,S-2*m+5-(j-2)*q))k++;
    if(k>m-2)throw Error('direct k');
    const P=prefix([...mids(k+1,m-2),...pack(T-odd)]);
    const D=P.length-1;
    const den=Math.max(4,q),num=4*(n-S-odd*q)-4*den;
    const a=num>=r*den?0:Math.min(r,8);
    if(num<(r-a)*den || (a&&(q<4||j<4)))throw Error('direct eta');
    const A=N+r-S+a-odd*q;
    const f=Math.floor(a/2),c=Math.ceil(a/2);
    for(let t=0;t<=D;t++){
     const E0=t<q-1 ? Math.floor((r-a)/4)*pos(q-4-t)+(2-odd)*pos(q-1-t)+6*(1-odd)*Number(t<4) : 0;
     const E=E0+(a?pos(S-(j-1)*q-f-t)+pos(q-c-t):0);
     if(E>P[D]-P[t])throw Error(JSON.stringify({m,r,d,q,t,mandatory:E,have:P[D]-P[t]}));
     mandatory++;
     if(!t||t>q)continue;
     const L=Math.floor(A/q)*t+Math.min(t,A%q)
       +(j-2-2*Number(a>0))*t+Math.min(t,pos(q-3))+Math.min(t,pos(q-2))
       +(a?Math.min(t,q-f)+Math.min(t,q-c):0);
     if(L<P[t])throw Error(JSON.stringify({m,r,d,q,t,ordinary:L,need:P[t]}));
     ordinary++;
    }
   }
  }
 }
}
console.log('PASS', {narrow,ordinary,mandatory,excluded});

```
