# Boundary targets for the remaining small HSTZ indices

This note handles all hooks, all widths two through five, all two-row targets, and all low-first-four-row-sum targets in the 61 degrees of still uncovered source indices \(m=10,11,12,14\), with the standard source \(L\) of the [large-index proof](kronecker-refined-hstz-large-explicit.md). The degree parameters in this note are \(n=N_m+2r\ge65,\ 1\le r\le (m-1)/2\) for odd \(m\), and \(1\le r\le3m/2+2\) for even \(m\). Width one is sign, which has ordinary multiplicity one. No statement about all remaining nonhook targets follows from this boundary note alone.

## Two rows, hooks and low first-four-row sums

The two-row assembly of §6 in the large-index proof works unchanged: \(L\) contains \(\rho_4=(4,3,2,1)\) as distinct rows, and its remaining equal-row packet sizes are at most \(7m/4+2\), which is at most \(n/2-5\) for all these \(m,n\). The three ordinary exceptional labels exist by the ordinary OpenAI theorem and have no exterior occurrence by multiplicity-free Pieri restriction.

For hooks of height \(\ge3\) and width \(K-2=2m-3\le W\le N_m-3\), use the flip-equivariant band transfer with one attachment column. Choose the least \(1\le d\le4\) with \(W-K+d\ge2\) and \(W-K+d\ne k=m-2\). Put \(d+2r\) cells in the tall first column, and \(K-d\) path cells in different singleton columns. The band clearance \(K\ge7+2d\) holds for \(m\ge10\). The original height \(H=N_m+2r-W+1\) satisfies \(H\ge 2r+d+3\): for \(d=1\) this follows from \(W\le N_m-3\); for \(d>1\) the only possible widths are \(K-2,K-1,K,3m-4\), where \(N_m-W+1\ge N_m-3m+5\ge30\). The residual hook has width \(W-K+d\), not the excluded critical width, and at least three rows.

For a hook of height \(\ge3\) with \(W\ge N_m-2\), use the big pair and \(C_{m-2}\), whose short type is the trivial \((r)\) on different true singleton columns (those other than the first column). If \(H=3\), put all \(T+r\) charges in true singleton columns, which exist in sufficient number: \(W-1-(T+r)=N_{m-2}-3\). The staircase residue retains height three and width \(N_{m-2}-2>m-2\). If \(H\ge4\), put one cell of the big pair's trivial type in the first column and all other \(T+r-1\) charges in different true singleton columns. The residue then has height \(H-1\ge3\), width \(W_0=W-T-r+1\ge N_m-2m-2r\ge1\). If \(W_0=1\) or \(W_0=m-2\), instead take the big pair's ordinary hook type \((T-1,1)\): put its height-two column in the first column and all \(T+r-2\) other charges in different true singleton columns. For \(W_0=1\), the parameter bounds force \(m=10,r=17,W=53\), with \(H=37\); for \(W_0=m-2\), \(H=N_m-3m+5\ge30\). So the modified residue still has height at least three, and width \(W_0+1\) is neither 1 nor \(m-2\). Both big-pair choices have an odd-height column if \(s=2\). Consequently the residue has both cyclic signs in all cases. Smaller hook widths \(W\le K-3\) are covered by the low-first-four-row argument when \(W\ge6\), or by the width test below. Hooks of height at most two are handled before these steps (the sign/identity endpoints and the two-row assembly).

For low first-four-row sums \(W_4\le2m+3\) and width at least six, §3 of the large-index proof applies with the finite small-cut check of §1 from the [intermediate proof](kronecker-refined-hstz-intermediate-16.md), using the exact color demands rather than a common maximum. The patched \(k=4\) near-hook accommodates the only excess first-column capacity at odd \(m\). The paired-tail and large-cut arithmetic below verifies all the needed instances. It does not import the large-index direct fallback outside its stated range.

## Low width, by exact histograms

Let \(w=\lambda_1\in\{2,3,4,5\}\). Work on the transpose capacities: \(h_i=\lambda_i\). A histogram of the heights \(1,\ldots,w\), with at least one height \(w\) and total weighted sum \(n\), gives every such output once. This does not identify a target with its transpose. Hooks may already be handled except when \(W\le5\); the replay below includes hooks in this width to check the required narrow hook cases directly (selection may use a smaller bottom shape as explained there).

For width 2 choose \(k=2\), bottom staircase label with columns \((2,1)\), and a single trivial top-pair color of demand \(T\). For width 3 choose \(k=2\), bottom sign column \((3)\), and the big source columns individually trivial. These choices give bottom ranks 2 and 3, strictly larger than the corresponding top ranks 1 and 2. The short type is \((r)\) in both cases. For width 4 choose \(k=3\), ordinary cyclic bottom columns \((4,2)\) for nonhooks, and allow at most two rows on the big pair plus the trivial third top column, giving top rank at most three. For width 5 choose \(k=3\), bottom staircase columns \((5,1)\), and allow at most three rows on the big pair plus the trivial third, giving top rank at most four. The necessary bottom cyclic occurrences are ordinary (the twisted orthogonality turns them into both signs). The generic OA cyclic theorem for these tiny staircases suffices.

Short type heights of 1 or 2 suffice in the width-4 and width-5 tests. Choose a number \(u\) of height-2 columns and \(r-2u\) height-1 columns. If \(r\) is even impose \(u\) even so both resulting row lengths are even; if \(r\) is odd all such short types are available. Attach them to the highest remaining capacities outside the staircase reserve columns. The rank of the bottom label remains its staircase rank; the short allocation never overlaps any staircase reserve. For odd \(r\) at widths 4 and 5, designate a column with positive residual, put one top-pair cell there, and forbid the other top-pair colors from that column, supplying the required odd-height column.

The flow test is the same upper Hall criterion as in the twisted proof. At \(t\) colors, \(a\) of which are big-pair colors, the forbidden loss is exactly at most \(\min(t,z_j)-\min(t-a,z_j)\). Once \(t\ge w+\#\{\text{big-pair colors}\}\) all capacity terms saturate, including the designated column. Thus only boundedly many exact cut inequalities are needed per histogram; the largest possible omitted demand for a fixed \(t,a\) is computed directly. The resulting top rank is smaller than the bottom rank, so the twisted test proves both signs.

The verifier uses the alternate width-4 **hook** case separately: a width-4 hook has only one column of capacity at least two in the transpose profile. Use \(k=2\), bottom staircase sign height three, two individual top columns as in width 3, and short \((r)\) in distinct unreserved singleton columns. All profiles, including width-4 hooks, are tested.

## Arithmetic and histogram replay

The two excerpts below verify only their respective claims; the high-first-four-row-sum nonhook profile enumeration is separate.

```javascript


let narrow=0,total=0;
const pack=(a,k=4)=>Array.from({length:k},(_,v)=>Math.floor(a/k)+Number(v<a%k));
const prefix=a=>a.sort((x,y)=>y-x).reduce((A,x)=>(A.push(A[A.length-1]+x),A),[0]);
const mids=(lo,hi)=>{
 const a=[];
 for(;hi>=lo+1;hi-=2)a.push(...pack(2*hi-1));
 if(hi===lo)a.push(lo);
 return a;
};
const pos=x=>Math.max(0,x);
for(let m of [10,11,12,14]){
 const N=m*(m+1)/2,K=2*m-1,p0=Math.floor((2*m+3)/4);
 for(let r=1;r<=(m%2?(m-1)/2:3*m/2+2);r++){
  const n=N+2*r,T=K+r,odd=r%2,b=Math.floor(r/2);if(n<65)continue;total++;
  if(4*(n-2*m-3-2*p0)-4*p0<r*p0) throw Error('twisted eta');
  const top=prefix(pack(T-odd)),rest=prefix([...mids(4,m-3),m-2]),D0=2*m-7-(m%2);
  if(D0-p0-3<4)throw Error('twisted saturation');
  for(let q=1;q<=p0;q++)for(let t=1;t<=q;t++)for(let a=0;a<=Math.min(t,4);a++){
   if(t-a>=rest.length)continue;
   const lower=t*(N+r-2*m-3-odd)+q*(3*t+Math.min(t,pos(q-7)));
   if(lower<=(top[a]+rest[t-a]+odd*a-1)*q)throw Error('twisted low cut');
   narrow++;
  }

 }
}
console.log('PASS narrow',total,narrow);

```

```javascript

let checks=0, passing=[], failed=[];
const pack=(a,k=4)=>Array.from({length:k},(_,i)=>Math.floor(a/k)+Number(i<a%k));
const prefix=a=>a.sort((x,y)=>y-x).reduce((A,x)=>(A.push(A[A.length-1]+x),A),[0]);
const mids=(lo,hi)=>{
 const a=[];
 for(;hi>=lo+1;hi-=2)a.push(...pack(2*hi-1));
 if(hi===lo)a.push(lo);
 return a;
};
function widthCheck(m,r,w,counts){
 let h=[];
 for(let j=w;j>=1;j--) for(let q=0;q<counts[j];q++) h.push(j);
 const hook=h[1]===1;
 const beta=w===2?[2,1]:w===3||w===4&&hook?[3]:w===4?[4,2]:[5,1],n=h.length;
 const T=2*m-1+r,b=Math.floor(r/2),odd=r&1, parity=(odd&&w>=4&&!(w===4&&hook))?1:0;
 const tcols=w===2?1:w===3||w===4&&hook?0:w===4?2:3;
 const top=prefix(tcols?pack(T-parity,tcols):[]);
 const oth=prefix(w===2?mids(3,m-2):w===3||w===4&&hook?[...mids(3,m-2),m+b+odd,m+b-1]:[...mids(4,m-3),m-2]);
 const D=top.length+oth.length-2;
 for(let a=0;a<beta.length;a++)if(beta[a]>h[a])return false;
 for(let tw=(w>=4&&!(w===4&&hook)?Math.floor(r/2):0);tw>=0;tw--){
   if(!(r&1)&&(tw&1))continue;
   const on=r-2*tw;
   if(tw+on>n-beta.length)continue;
   if(tw&&h[beta.length+tw-1]<2)continue;
   const z=h.map((x,i)=>i<beta.length?x-beta[i]:i<beta.length+tw?x-2:i<beta.length+tw+on?x-1:x);
   const v=[0,0,0,0,0,0];
   for(const g of z) v[g]++;
   for(let J=parity?w:0;J>=0;J--){
     if(parity&&(J===0||!v[J]))continue;
     const u=v.slice();if(parity){u[J]--;u[J-1]++;}
     let good=true;
     for(let t=1;t<=Math.min(D,w+tcols);t++){
       let C=0;for(let j=1;j<=w;j++)C+=u[j]*Math.min(t,j);
       for(let a=0;a<=Math.min(t,tcols);a++){
         if(t-a>=oth.length)continue;
         const loss=parity?Math.min(J-1,t)-Math.min(J-1,t-a):0;
         if(top[a]+oth[t-a]>C-loss){good=false;break;}
       }
       if(!good)break;
     }
     if(good)return true;
   }
 }
 return false;
}
for(const m of [10,11,12,14]){
 const N=m*(m+1)/2;
 for(let r=1;r<=(m%2?(m-1)/2:3*m/2+2);r++){
   const n=N+2*r;
   if(n<65)continue;
   for(let w=2;w<=5;w++){
     const counts=new Int32Array(w+1);
     let ntests=0,fail=null;
     function gen(rest,j){
       if(j===1){counts[1]=rest;ntests++;checks++;if(widthCheck(m,r,w,counts))return true;fail=[...counts.slice(1)];return false;}
       for(let q=Math.floor(rest/j);q>=(j===w?1:0);q--){
         counts[j]=q;
         if(!gen(rest-q*j,j-1))return false;
       }
       return true;
     }
     if(gen(n,w))passing.push([m,r,w,ntests]);
     else failed.push([m,r,w,ntests,fail]);
   }
 }
}
if(failed.length)throw Error(JSON.stringify({checks,passing:passing.length,failed}));
console.log('PASS width',checks,passing.length);

```