const P=new Map();
function pp(n,max=n,L=n){
 const key=n+':'+max+':'+L;
 if(P.has(key))return P.get(key);
 if(n===0)return [[]];if(!L)return [];
 let a=[];
 for(let j=Math.min(max,n);j>=1;j--) for(const t of pp(n-j,j,L-1)) a.push([j,...t]);
 P.set(key,a);return a;
}
const add=a=>a.reduce((x,y)=>x+y,0);
function tr(a){return Array.from({length:a[0]||0},(_,i)=>a.filter(t=>t>i).length);}
function contain(a,b){return b.every((u,i)=>u<=(a[i]||0));}
function dominates(a,b){let delta=0;for(let i=0;i<b.length;i++){delta+=(a[i]||0)-b[i];if(delta<0)return false;}return true;}
function strips(a,b){return contain(a,b)&&a.slice(1).every((x,i)=>x<=(b[i]||0));}
function res(a,b){
  const A=tr(a),B=tr(b);
  return tr(A.map((x,i)=>x-(B[i]||0)).filter(x=>x).sort((x,y)=>y-x));
}
const tab=[];
tab[1]=new Set();tab[2]=new Set();tab[3]=new Set(['4,1,1','3,3','3,2,1','3,1,1,1','2,2,1,1','2,1,1,1,1']);
function test(k,l){
 let A=k*(k+1)/2;
 const tau=[2,1],w=tr(l), mid=[2*k-1,...Array.from({length:k-4},(_,i)=>k-2-i)];
 if(contain(w,tau)&&dominates(res(w,tau),mid))return true;
 for(const v of tab[k-1]) if(strips(l,v.split(',').map(Number)))return true;
 for(const a of pp(2*k-1,2*k-1,4)) if(contain(l,a)&&tab[k-2].has(res(l,a).join(',')))return true;
 return false;
}

for(let k=4;k<=7;k++) tab[k]=new Set(pp(k*(k+1)/2).filter(a=>test(k,a)).map(a=>a.join(',')));
function makeProfile(M,r){
 const b=r>>1, s=1+(r&1), K=2*M-1, T=K+r, n=M*(M+1)/2+2*r;
 const bins=(lo,hi)=>{
    let q=[];
    while(hi>lo){q.push([2*hi-1,4]);hi-=2;}
    if(hi===lo)q.push([hi,1]);
    return q;
 };
 const eta=pp(r,r,4).filter(a=>s===2||a.every(x=>x%2===0)||(a.length===4&&a.every(x=>x&1))).map(tr);
 const recipes=[];
 for(let k=3;k<=M-2;k++){
   let cap=bins(k+1,M-2),t=k*(k+1)/2;
   let source=[];
   if(k<=7)source=[...tab[k]].map(a=>a.split(',').map(Number));
   else {
     // a lists column heights; its transpose is the row-shape stored in source.
     for(let q=2;q<=9;q++){
       for(let j=1;j<=Math.min(t/q,t);j++){
         let a=Array(q).fill(j);a[0]+=t-q*j;
         if(a[0]>2&&t-q*j!==t-k&&a[0]<t-1)source.push(tr(a));
       }
     }
   }
   source=source.map(tr);
   const shapes=[];
   for(const u of source)for(const e of eta){
      const shape=u.concat(e).sort((a,b)=>b-a);
      shapes.push(shape);
   }
   const seen=new Set(), uniq=shapes.filter(x=>{const key=x.join(',');if(seen.has(key))return false;seen.add(key);return true;});
   uniq.sort((a,b)=>a.length-b.length||b[0]-a[0]);
   recipes.push({k,cap,options:uniq,top:T,topParity:s===2,nLeft:n-r-t});
 }
 return recipes;
}
function certify(h, prefixLen, recipes){
 const mx=h.length, pre=h.slice(0,prefixLen),hi=pre[0]||0;
 if(!hi)return false;
 const nc=h.reduce((v,x)=>v+Math.min(4,x),0);
 for(const a of recipes){
   const top=a.top, caps=a.cap, noParity=!a.topParity;
   if(nc<top)return false;
   const C=Array.from({length:mx+1},(_,k)=>caps.reduce((z,[v,j])=>z+Math.min(v,j*k),0));
   for(const beta of a.options){
      if(beta.length>prefixLen)break;
      if(beta[0]>hi||hi-beta[0]>C[1]+4)continue;
      if(beta.some((x,i)=>x>pre[i]))continue;
      const raw=h.map((x,i)=>x-(beta[i]||0)), h2=raw.slice().sort((x,y)=>y-x);
      if(h2.reduce((v,x)=>v+Math.min(4,x),0)<top)continue;
      let s=0,pass=true;
      for(let d=1;d<=mx;d++){s+=h2[d-1];if(s>C[d]+Math.min(top,4*d)){pass=false;break;}}
      if(!pass)continue;
      if(noParity)return true;
      const tried=new Set();
      for(let i=0;i<prefixLen;i++){
         const val=raw[i];
         if(!val||tried.has(val))continue;
         tried.add(val);
         for(const z of [1,3]){
            if(z>val)continue;
            let good=val-z<=C[1],s1=0,s2=0,d=0;
            if(!good)continue;
            let drop=false;
            for(let j=0;j<mx;j++){
              if(!drop&&h2[j]===val){drop=true;continue;}
              s1+=h2[j];d++;s2=s1+val-z;
              const tt=Math.min(top-z,4*d);
              if(s1>C[d]+tt||s2>C[d+1]+tt){good=false;break;}
            }
            if(good)return true;
         }
      }
   }
 }
 return false;
}
function realBand(M,r,h,flex=false){
 if(h.length<2||h[0]<3||h[1]<2)return false;

 const K=2*M-1,N=(M-2)*(M-1)/2,w=h.length;
 function fit(a){
   for(let d=1;d<=4;d++){
     const q=Math.min(8,Math.floor((K-7-d)/d));
     if(a.reduce((z,x)=>z+Math.min(x,d),0)<K)continue;
     if(a.slice(0,q).reduce((z,x)=>z+Math.max(0,Math.floor((x-d)/2)),0)>=r)return true;
   }
   return false;
 }
 function dec(i,x,j,y){
   return fit(h.map((v,l)=>v-(l===i?x:l===j?y:0)).sort((v,u)=>u-v));
 }
 if(dec(0,3,1,2))return true;
 if(!flex)return false;
 const dep=N<=2*w,crit=h[0]>=N-(M-2)+1;
 if(!dep&&!crit)return fit(h);
 let visited=new Set();
 for(let i=0;i<w;i++){
   const x=dep?3:2;
   if(h[i]<x)break;
   for(let j=0;j<w;j++){
      if(j===i)continue;
      if(h[j]<2)break;
      const key=h[i]+':'+h[j];
      if(visited.has(key))continue;
      visited.add(key);
      if(dec(i,x,j,crit?2:0))return true;
   }
 }
 return false;
}


function tw(M,r,h){
 const H=tr(h),n=H.length,T=2*M-1+r,odd=r&1,w=H[0];
 const pack=(l,k=4)=>Array.from({length:k},(_,i)=>Math.floor(l/k)+Number(i<l%k));
 const mids=(lo,hi)=>{
    let a=[];
    for(;hi>=lo+1;hi-=2)a.push(...pack(2*hi-1));
    if(hi===lo)a.push(lo);
    return a;
 };
 const sums=(a)=>a.sort((x,y)=>y-x).reduce((s,v)=>(s.push(s[s.length-1]+v),s),[0]);
 const et=pp(r,r,4).filter(a=>odd||a.every(x=>x%2===0)||(a.length===4&&a.every(x=>x&1))).map(tr);
 for(let k=3;2*k<=M;k++){
    const N=k*(k+1)/2;
    const topRest=mids(M-k+1,M-2);
    const topCap=4+topRest.length;
    const Bs=[];
    if(w>=N)Bs.push([N]);
    if(w>=N-1&&H[1]>=1)Bs.push([N-1,1]);
    if(w>=Math.ceil(N/2)&&k===3)for(const u of [[4,2],[5,1]]) if(contain(H,u))Bs.push(u);
    for(const B of Bs){
      if(B[0]<=topCap)continue;
      const top=sums(pack(T-odd)),rest=sums([...topRest,...mids(k+1,M-k)]);
      const D=top.length+rest.length-2;
      for(const E of et){
        if(E.length+B.length>n||!E.every((x,j)=>x<=H[j+B.length]))continue;
        const z=H.map((x,j)=>x-(j<B.length?B[j]:E[j-B.length]||0));
        const count=Array(w+1).fill(0);for(const x of z)count[x]++;
        for(let p=odd?w:0;p>=0;p--){
          if(odd&&(!p||!count[p]))continue;
          const q=count.slice();
          if(odd){q[p]--;q[p-1]++;}
          let ok=true;let cnt=0, cap=0;
          for(let t=1;t<=Math.min(D,w+4);t++){
             if(t<=w){cnt+=q[t-1];cap+=n-cnt;}
             for(let a=0;a<=Math.min(4,t);a++){
               if(t-a>=rest.length)continue;
               const loss=odd?(Math.min(p-1,t)-Math.min(p-1,t-a)):0;
               if(cap-loss<top[a]+rest[t-a]){ok=false;break;}
             }
             if(!ok)break;
          }
          if(ok)return true;
        }
      }
    }
 }
 return false;
}

function direct(M,r,d,limit){
 const b=r>>1, s=1+(r&1), K=2*M-1, T=K+r, n=M*(M+1)/2+2*r;
 const q=Math.min(8,Math.floor((K-7-d)/d)), pre=[], need=K+5;
 const recipes=makeProfile(M,r);
 let went=0, cuts=0, bandcuts=0, counted=0,lastBad=null;
 let hist=[],witnesses=[];
 function go(rest,L,used,w0,w1,w4){
   if(++went>limit)return -3;
   const len=pre.length;
   if(d>1&&w0>=need)return 1;
   if(w1+rest<need||w4+rest<2*M+4)return 1;
   if(len>=2&&pre[1]<2)return 1;
   if(realBand(M,r,pre)){bandcuts++;return 1;}
   if(len===q&&used>2*r+(d+1)*q+3)return 1;
   if(rest===0){
      if(len<6||pre[0]<3)return 1;
      counted++;
      const yes=realBand(M,r,pre,true)||certify(pre,len,recipes)||tw(M,r,pre);
      if(yes){cuts++;return 1;}
      lastBad=pre.slice();
      return -1;
   }
   if(L<1)return 1;
   const e1=rest-Math.max(0,need-w1),e4=rest-Math.max(0,2*M+4-w4);
   const worst=pre.slice();
   let aux=0, future0=0;
   for(let j=1;aux<rest;j++){
     let U=Math.min(rest,j*L,d*j+e1,4*j+e4);
     let v=U-aux; if(v<=0)throw 'bad upper hull';
     worst.push(v);future0+=Math.min(v,d-1);aux=U;
   }
   if(d>1&&w0+future0>=need)return 1;
   if(certify(worst,len,recipes)){cuts++;return 1;}
   let cap=Math.min(rest,L);
   if(len<q)cap=Math.min(cap,2*r+(d+1)*(len+1)+3-used);
   for(let a=cap;a>0;a--){
     pre.push(a);
     let res=go(rest-a,a,used+a,w0+Math.min(a,d-1),w1+Math.min(a,d),w4+Math.min(a,4));
     pre.pop();
     if(res<0)return res;
   }
   return 1;
 }
 const status=go(n,n,0,0,0,0);
 return {M,r,d,n,q,status,went,cuts,bandcuts,counted,lastBad};
}



let tally={regimes:0,nodes:0,allocationPrunes:0,bandPrunes:0,completeProfileChecks:0};
for(let r=5;r<=17;r++) for(let d=1;d<=4;d++){
 const a=direct(10,r,d,30000000);
 if(a.status!==1)throw Error(JSON.stringify(a));
 tally.regimes++;tally.nodes+=a.went;tally.allocationPrunes+=a.cuts;
 tally.bandPrunes+=a.bandcuts;tally.completeProfileChecks+=a.counted;
}
const expected={regimes:52,nodes:5537081,allocationPrunes:989341,bandPrunes:1516192,completeProfileChecks:245808};
if(JSON.stringify(tally)!==JSON.stringify(expected))throw Error(JSON.stringify(tally));
console.log('PASS M10',tally);

