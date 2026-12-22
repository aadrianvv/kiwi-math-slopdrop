function generic(m,r,d,q) {
 const N=m*(m+1)/2,K=2*m-1,n=N+2*r,T=K+r,odd=r%2,j=Math.min(8,Math.floor((K-7-d)/d)),S=2*r+3+j*(d+1);
 if(d>1 && Math.max(S+K+3,Math.floor(S*(K+4)/(j*(d-1))))<n)return true;
 let k=8;
 while(k*(k+1)/2-2*k<Math.max(q+4,S-2*m+5-(j-2)*q))k++;
 if(k>m-2)return false;
 const dem=[];
 function pack(a){for(let i=0;i<4;i++)dem.push(Math.floor(a/4)+Number(i<a%4));}
 let l=m-2;
 for(;l>=k+2;l-=2)pack(2*l-1);
 if(l===k+1)dem.push(l);
 pack(T-odd);
 dem.sort((a,b)=>b-a);const P=[0];for(let x of dem)P.push(P.at(-1)+x);
 const den=Math.max(4,q),num=4*(n-S-odd*q)-4*den;
 const a=num>=r*den?0:Math.min(r,8);
 if(num<(r-a)*den || (a&&(q<4||j<4)))return false;
 const v=N+r-S+a-odd*q, f=Math.floor(a/2),c=Math.ceil(a/2),pos=x=>Math.max(0,x);
 for(let t=0;t<=dem.length;t++){
   let E=t<q-1 ? Math.floor((r-a)/4)*pos(q-4-t)+(2-odd)*pos(q-1-t)+6*(1-odd)*Number(t<4) : 0;
   if(a)E+=pos(S-(j-1)*q-f-t)+pos(q-c-t);
   if(E>P.at(-1)-P[t])return false;
   if(t&&t<=q){
    const L=Math.floor(v/q)*t+Math.min(t,v%q)+(j-2-2*Number(a>0))*t+Math.min(t,pos(q-3))+Math.min(t,pos(q-2))+(a?Math.min(t,q-f)+Math.min(t,q-c):0);
    if(L<P[t])return false;
   }
 }
 return true;
}
function probe(m,r){
 const n=m*(m+1)/2+2*r,K=2*m-1;
 let nodes=0,prune=0,leaves=0,byWidth={},examples=[];
 const S=(a,j)=>a.slice(0,j).reduce((x,y)=>x+y,0);
 const qd=Array.from({length:5},(_,d)=>d?Math.min(8,Math.floor((K-7-d)/d)):0);
 const good=Array.from({length:5},(_,d)=>{if(!d)return [];let j=qd[d];return Array.from({length:1+Math.floor((2*r+3+j*(d+1))/j)},(_,q)=>q?generic(m,r,d,q):true);});
 function comp(W,H) {
   if(H.length<2||H[0]<3||H[1]<2)return false;
   let h=H.slice();h[0]-=3;h[1]-=2;h.sort((a,b)=>b-a);
   for(let d=1;d<=4;d++){
     let w=S(W,d);
     w-=Math.min(d,H[0])-Math.min(d,H[0]-3)+Math.min(d,H[1])-Math.min(d,H[1]-2);
     if(w<K)continue;
     let capacity=h.slice(0,qd[d]).reduce((a,v)=>a+Math.max(0,Math.floor((v-d)/2)),0);
     if(capacity>=r)return true;
   }
   return false;
 }
 function gc(W,H){
   if(H.length<2 || H[0]<3 || H[1]<2)return false;
   const d=[1,2,3,4].find(d=>S(W,d)>=K+5);
   if(!d)return false;
   if(good[d].every(Boolean))return true;
   const j=qd[d];
   return H.length>=j && (H[j-1]>=good[d].length || good[d][H[j-1]]);
 }
 function fill(A,B,k){
   let a=A.slice();
   for(let i=k+1;i<=B[0];i++)a.push(B.reduce((a,b)=>a+Number(b>=i),0));
   return a;
 }
 function go(left,W,H){
   nodes++;
   let k=W.length;
   if((k && S(W,4)+Math.max(0,4-k)*Math.min(W[k-1],k+left)<=2*m+3)||comp(W,H)||gc(W,H)){prune++;return;}
   if(left===0){
     let ww=fill(W,H,k),hh=fill(H,W,k);
     if(S(ww,4)<=2*m+3||comp(ww,hh)||gc(ww,hh)||ww[0]<=5||hh[0]<=2||hh[1]<=1){prune++;return;}
     leaves++; let f=S(ww,4);byWidth[f]=(byWidth[f]||0)+1;
     examples.push(hh);
     return;
   }
   for(let x=1;x<=Math.min(left,k?W[k-1]-k:n);x++){
     for(let y=Math.ceil(left/x);y<= Math.min(left+1-x,k?H[k-1]-k:n);y++)go(left+1-x-y,[...W,x+k],[...H,y+k]);
   }
 }
 go(n,[],[]);return {m,r,nodes,prune,leaves,byWidth,examples};
}


function twisted(h,m,r){
 const n=h.reduce((a,b)=>a+b,0), odd=r%2,T=2*m-1+r,mx=h[0];
 // h is target's ROW lengths, hence column sizes of the selected untwisted label.
 if(mx<6)return false;
 const k=3,Aset=allMids(4,m-3).map(a=>ps([...a,m-2]));
 for(let i=0;i<h.length;i++){
   if(h[i]<6)break;
   if(i&&h[i]===h[i-1])continue;
   const zr=h.slice();zr[i]-=6;
   const ids=Array.from({length:h.length},(_,x)=>x).filter(x=>x!=i);
   const orders=[];
   for(let dir of [1,-1]){
     let w=ids.slice().sort((i,j)=>dir*(h[i]-h[j]));
     for(let a=0;a<Math.min(w.length,5);a++)orders.push([...w.slice(a),...w.slice(0,a)]);
   }
   for(let order of orders){
    const z=zr.slice(),Q=Array(h.length).fill(false);
    let r0=r,K=odd?1:2;
    for(let u=0;u+K<=order.length&&r0;u+=K){
     let a=Math.min(4,Math.floor(r0/K));
     for(let i=0;i<K;i++)a=Math.min(a,z[order[u+i]]);
     if(!a)continue;
     for(let i=0;i<K;i++){let p=order[u+i];z[p]-=a;Q[p]=true;}
     r0-=a*K;
    }
    if(r0)continue;
    if(!odd){const B=ps(pack(T));for(let A of Aset)if(feasible(z,Q,A,B))return {type:'twisted',i,z,Q,A,B};}
    else {
     const Seen=new Set();
     for(let p=0;p<z.length;p++){
      if(Q[p] || !z[p] || Seen.has(z[p]))continue;
      Seen.add(z[p]);
      for(let token of [1,3]){
       if(z[p]<token)continue;
       const v=z.slice();v[p]-=token;const B=ps(pack(T-token));
       for(let A of Aset)if(feasible(v,Q,A,B,p))return {type:'twisted',i,z:v,Q,j:p,A,B,token};
      }
     }
    }
   }
 }
 return false;
}
function trans(h){
 const v=[];for(let i=1;i<=h[0];i++)v.push(h.reduce((a,x)=>a+Number(x>=i),0));return v;
}

const plus=x=>Math.max(0,x);
function ps(a){let A=[0];for(let x of a.sort((a,b)=>b-a))A.push(A.at(-1)+x);return A}
function pack(n,k=4){ return Array.from({length:k},(_,i)=>Math.floor(n/k)+(i<n%k));}
function allMids(lo,hi) {
  function one(l,u){const out=[];for(let i=l;i<u;i+=2)out.push(...pack(2*i+1));return out;}
  if(hi<lo)return [[]];
  if((hi-lo+1)%2===0)return [one(lo,hi)];
  const out=[];for(let i=lo;i<=hi;i+=2)out.push([...one(lo,i-1),i,...one(i+1,hi)]);
  return out;
}
function feasible(z,Q,A,B=undefined,j=-1) {
 const D=A.length-1, TD=A.at(-1);
 B=B??[0];
 for(let t=0;t<=D+B.length-1;t++){
  let C=0,E=0;
  for(let i=0;i<z.length;i++){
    C+=Math.min(t,z[i]);
    if(Q[i]) E+=plus(z[i]-t);
  }
  let mx=0;
  for(let a=0;a<B.length&&a<=t;a++){
   if(t-a>D)continue;
   const loss=j<0?0:Math.min(t,z[j])-Math.min(t-a,z[j]);
   const req=A[t-a]+B[a];
   if(req+loss>C)return false;
   mx=Math.max(mx,req);
  }
  if(E>TD+B.at(-1)-mx)return false;
 }
 return true;
}
function trial(h,k,r,m,trip=false, mode=0){
 const T=2*m-1+r, odd=r%2,s=odd+1, c=trip?(m-3):(m-2), z0=h.slice();
 const mu = k>=8 ? [3,2] : [k*(k+1)/2-1,1];
 const q=z0.length;
 const muPlaces=[];
 // choices by descending size; distinct heights, retain several placements
 for(let i=0;i<q;i++){
  if(z0[i]<mu[0])continue;
  if(i && z0[i]===z0[i-1])continue;
  for(let j=0;j<q;j++){
   if(i===j||z0[j]<mu[1])continue;
   if(j && j-1!==i && z0[j]===z0[j-1])continue;
   muPlaces.push([i,j]);
  }
 }
 const As=allMids(k+1,c).map(ps), B=trip?[0]:ps(pack(T-odd));
 for(let [i,j] of muPlaces) {
  const zr=z0.slice();zr[i]-=mu[0];zr[j]-=mu[1];
  const base=Array.from({length:q},(_,i)=>i).filter(x=>x!=i&&x!=j&&z0[x]>0);
  const variants=[];
  for(let key of [1,-1]){
   const order=base.slice().sort((i,j)=>key*(z0[i]-z0[j]));
   for(let rotate=0;rotate<Math.min(order.length,4);rotate++) variants.push(order.slice(rotate).concat(order.slice(0,rotate)));
  }
  for(const order of variants){
   const z=zr.slice(),Q=Array(q).fill(false);
   let left=r,K=odd?1:2;
   for(let u=0;u+K<=order.length && left;u+=K){
    let a=Math.min(4,Math.floor(left/K));
    for(let i=0;i<K;i++)a=Math.min(a,z[order[u+i]]);
    if(!a)continue;
    for(let i=0;i<K;i++){let p=order[u+i];z[p]-=a;Q[p]=true;}
    left-=K*a;
   }
   if(left)continue;
   if(trip||!odd){
    for(let A of As) if(feasible(z,Q,A,B))return {k,res:[i,j],z,Q,j:-1,A,B};
   } else {
    let Seen=new Set();
    for(let p=0;p<q;p++){
     if(Q[p] || !z[p] || Seen.has(z[p]))continue;
     Seen.add(z[p]);
     for(const token of [1,3]){
      if(z[p]<token)continue;
      const v=z.slice();v[p]-=token;const U=ps(pack(T-token));
      for(let A of As) if(feasible(v,Q,A,U,p))return {k,res:[i,j],z:v,Q,j:p,A,B:U,token};
     }
    }
   }
  }
 }
 return false;
}

function certify(h,m,r){
 for(let k of [8,4]){
   const v=trial(h,k,r,m);
   if(v)return 'pair'+k;
 }
 return twisted(trans(h),m,r)?'twisted':false;
}
function narrow12(r){
 const n=78+2*r,T=23+r,odd=r%2,p=6,U=27;
 if(n-15<5*r || 78+r-3<2*T || 78+r-3<4*(12+Math.floor(r/2)+odd))throw Error('boundary inequality');
  for(let W=21;W<T+r+11;W++) {
    const d=[1,2,3,4].find(d=>W-23+d>=2&&W-23+d!==10);
    if(!d || n-W+1<2*r+d+3)throw Error('hook height');
  }
 if(4*(n-U-2*p)-4*p<r*p)throw Error('twisted eta');
 const top=ps(pack(T-odd)),rest=ps([...allMids(4,9)[0],10]),D=17;
 if(D-p-3<4)throw Error('twisted saturation');
 for(let q=1;q<=p;q++)for(let t=1;t<=q;t++)for(let a=0;a<=Math.min(t,4);a++){
    if(t-a>=rest.length)continue;
    const h=t*(78+r-U-odd)+q*(3*t+Math.min(t,Math.max(0,q-7)));
    if(h<=(top[a]+rest[t-a]+odd*a-1)*q)throw Error('twisted small cut');
 }
}
const counts = {
 13:[251,25,0],14:[647,0,0],15:[1283,0,0],16:[2245,0,4],17:[8923,268,579],
 18:[16811,1393,1518],19:[26609,261,9218],20:[33695,4388,21742]
};
let nodes=0;
const args=process.argv.slice(2).map(Number);
for(let r of args.length?args:Array.from({length:20},(_,i)=>i+1)){
 if(!Number.isInteger(r)||r<1||r>20)throw Error('need 1 <= r <= 20');
 narrow12(r);
 const x=probe(12,r),C={pair8:0,pair4:0,twisted:0};
 for(let h of x.examples){const v=certify(h,12,r);if(!v)throw Error(JSON.stringify({r,h}));C[v]++;}
 const expected=counts[r]||[0,0,0];
 if(C.pair8!==expected[0]||C.pair4!==expected[1]||C.twisted!==expected[2])throw Error(JSON.stringify({r,C,expected}));
 nodes+=x.nodes;
 console.log(JSON.stringify({m:12,r,nodes:x.nodes,leaves:x.leaves,C}));
}
console.log('PASS nodes',nodes);

