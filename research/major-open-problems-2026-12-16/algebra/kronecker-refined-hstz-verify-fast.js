'use strict';
function solve(n, opts={}){
 const dp=Array.from({length:n+1},()=>new Int32Array(n+1));
 dp[0].fill(1);
 for(let m=1;m<=n;m++) for(let s=1;s<=n;s++) dp[s][m]=dp[s][m-1]+(s>=m?dp[s-m][m]:0);
 const sizes=dp.map(x=>x[n]), A=[], H=[];
 const invParity=new Uint8Array(65536);
 for(let i=1;i<65536;i++) invParity[i]=invParity[i>>1]^(i&1);
 const pc=x=>invParity[x&65535]^invParity[x>>>16];
 const lowmask=Array.from({length:32},(_,i)=>(2**i-1)|0);
 const bits=Array.from({length:32},(_,i)=>(1<<i));
 function h(a,b,c,d){
   let x=Math.imul(a,0x64515aff)^Math.imul(b,0x531ab442)^Math.imul(c,0x13c7540b)^Math.imul(d,0x2fee8821);
   x=Math.imul(x^(x>>>16),0x51af199d);
   return x^(x>>>16);
 }
 function locate(s,a,b,c,d){
   const a4=A[s], t=H[s], mm=t.length-1;
   let j=h(a,b,c,d)&mm;
   while(true){
     const u=t[j];
     if(!u) return ~j;
     let l=(u-1)<<2;
     if(a4[l]===a&&a4[l+1]===b&&a4[l+2]===c&&a4[l+3]===d) return u-1;
     j=(j+1)&mm;
   }
 }
 for(let s=0;s<=n;s++){
   A[s]=new Int32Array(sizes[s]*4); let hlen=1;
   while(hlen < 2*sizes[s]) hlen*=2;
   H[s]=new Int32Array(hlen);
   let count=0;
   let b=[-1,-1,0,0];
   function gen(r,m,v){
     if(!r){
       const i=count*4;
       A[s][i]=b[0];A[s][i+1]=b[1];A[s][i+2]=b[2];A[s][i+3]=b[3];
       const loc=locate(s,b[0],b[1],b[2],b[3]);
       if(loc>=0) throw 'double partition';
       H[s][~loc]=++count;
       return;
     }
     for(let j=Math.min(r,m);j>0;j--){
       const w=v+j;
       b[v>>>5]^=bits[v&31]; b[w>>>5]^=bits[w&31];
       gen(r-j,j,v-1);
       b[v>>>5]^=bits[v&31]; b[w>>>5]^=bits[w&31];
     }
   }
   gen(s,s,63);
   if(count!==sizes[s]) throw 'partition count';
 }
 const lift=new Int32Array(4);
 const get=new Int32Array(4);
 const par=new Int32Array(4);
 let P, inv, ifac, dims;
 let moves=0, calls=0;
 // beta moves; for inverse use the same leg length on moving a bead downward.
 function slowOp(s,k,direction,v,w,save){
   const out=s+direction*k;
   const ans=new Int32Array(sizes[out]), ans2=w?new Int32Array(sizes[out]):null;
   const ch=A[s], jump=k>>>5, rem=k&31;
   const size=sizes[s], up=(direction>0);
   let nz=false, nz2=false;
   for(let i=0;i<size;i++){
     const a=save?1:v[i],b=w?w[i]:0;
     if(save)save.off[i]=save.used;
     if(a===0&&b===0) continue;
     if(a) nz=true; if(b) nz2=true;
     const o=i<<2; let a0=ch[o],a1=ch[o+1],a2=ch[o+2],a3=ch[o+3];
     lift[0]=a0; lift[1]=a1; lift[2]=a2; lift[3]=a3;
     par[0]=0;par[1]=pc(a0);par[2]=par[1]^pc(a1);par[3]=par[2]^pc(a2);
     for(let j=0;j<4;j++){
       const x=up?j+jump:j-jump;
       if(x<0||x>3||!lift[j]) continue;
       let vacant;
       if(up) vacant=((~lift[x])>>>rem)|(rem&&x<3?((~lift[x+1])<<(32-rem)):0);
       else vacant=((~lift[x])<<rem)|(rem&&x>0?((~lift[x-1])>>>(32-rem)):0);
       let mask=lift[j]&vacant;
       while(mask){
         const b1=mask&-mask;
         mask^=b1;
         const x1=31-Math.clz32(b1);
         const yy=(j<<5)+x1+direction*k, q=yy>>>5,y1=yy&31;
         const b2=bits[y1];
         const leg=par[j]^par[q]^pc(lift[j]&lowmask[x1])^pc(lift[q]&lowmask[y1])^(up?1:0);
         get[0]=a0;get[1]=a1;get[2]=a2;get[3]=a3;
         get[j]^=b1;get[q]^=b2;
         const l=locate(out,get[0],get[1],get[2],get[3]);
         if(l<0) throw 'destination not found';
         if(save){
           if(save.used===save.edges.length){const newv=new Int32Array(2*save.edges.length);newv.set(save.edges);save.edges=newv;}
           save.edges[save.used++]=leg?(-l-1):(l+1);continue;
         }
         if(a){let d=ans[l]+(leg?-a:a);if(d>=P)d-=P;else if(d<0)d+=P;ans[l]=d;}
         if(b){let d=ans2[l]+(leg?-b:b);if(d>=P)d-=P;else if(d<0)d+=P;ans2[l]=d;}
         moves++;
       }
     }
   }
   if(save)save.off[size]=save.used;
   return [nz?ans:null,nz2?ans2:null];
 }
 const opCache=new Map(), visits=new Int32Array(2*(n+1)*(n+1));
 let bytes=0;
 function op(s,k,direction,v,w){
   const key=2*(s+k*(n+1))+(direction>0?1:0), size=sizes[s];
   let C=opCache.get(key);
   if(!C&&s<=((direction>0)?49:43)&&visits[key]++===2&&bytes<210000000){
     C={off:new Int32Array(size+1),edges:new Int32Array(8*size+1),used:0};
     slowOp(s,k,direction,v,null,C);
     bytes+=C.off.byteLength+C.edges.byteLength;
     opCache.set(key,C);
   }
   if(!C)return slowOp(s,k,direction,v,w,null);
   const len=sizes[s+k*direction],ans=new Int32Array(len),ans2=w?new Int32Array(len):null;
   const off=C.off, ed=C.edges;
   let nz=false,nz2=false;
   for(let i=0;i<size;i++){
     const a=v[i],b=w?w[i]:0;
     if(!a&&!b)continue;
     if(a)nz=true;if(b)nz2=true;
     const a1=P-a,b1=P-b;
     for(let j=off[i],e=off[i+1];j<e;j++){
       const dest=ed[j],l=(dest<0?-dest:dest)-1;
       if(a){let u=ans[l]+(dest<0?a1:a);if(u>=P)u-=P;ans[l]=u;}
       if(b){let u=ans2[l]+(dest<0?b1:b);if(u>=P)u-=P;ans2[l]=u;}
     }
     moves+=off[i+1]-off[i];
   }
   return [nz?ans:null,nz2?ans2:null];
 }
 function nonzero(v){
   if(!v)return null;
   for(let i=0;i<v.length;i++)if(v[i])return v;
   return null;
 }
 function dot(a,b){
   let d=0;
   for(let i=0;i<a.length;i++){if(b[i]) d=(d+a[i]*b[i])%P;}
   return d;
 }
 function add(target,part,f){
   if(!target||!part)return;
   for(let i=0;i<target.length;i++) if(part[i]){
     target[i]=(target[i]+f*part[i])%P;
   }
 }
 function calc(s,k,e,v,w){
   calls++;
   const d=dims[s],cz=d.length, t=v?new Int32Array(cz):null, u=w?new Int32Array(cz):null;
   if(v){let fv=dot(d,v);fv=(fv*fv%P)*ifac[s]%P;if(fv)for(let l=0;l<cz;l++)t[l]=fv*d[l]%P;}
   if(w){let fw=dot(d,w)*ifac[s]%P;if(fw)for(let l=0;l<cz;l++)u[l]=fw*d[l]%P;}
   for(let j=Math.min(k,s);j>=2;j--){
     let a,b;
     if(j&1){
       if(v===w){a=v?op(s,j,-1,v,null)[0]:null;b=a;}
       else if(v&&w){[a,b]=op(s,j,-1,v,w);}
       else if(v){[a]=op(s,j,-1,v,null);b=null;}
       else{[b]=op(s,j,-1,w,null);a=null;}
     }else{
       a=v?op(s,j,-1,v,null)[0]:null;
       if(w){const half=j/2,y=op(s,half,-1,w,null)[0];b=y?op(s-half,half,-1,y,null)[0]:null;}
       else b=null;
     }
     a=nonzero(a);b=nonzero(b);
     if(!a&&!b)continue;
     const ee=(j===k)?e+1:1;
     const back=calc(s-j,j,ee,a,b);
     const f=inv[j]*inv[ee]%P;
     if(back[0]&&back[1]){
       let [u0,u1]=op(s-j,j,1,back[0],back[1]);add(t,u0,f);add(u,u1,f);
     }else if(back[0]) add(t,op(s-j,j,1,back[0],null)[0],f);
     else add(u,op(s-j,j,1,back[1],null)[0],f);
   }
   return [t,u];
 }
 function lab(s,i){
   let ar=[]; let w=0;
   const flat=A[s],pos=4*i;
   for(let x=127;x>=0;x--){
     if(flat[pos+(x>>>5)]&bits[x&31]){
       let part=x-63+w++;
       if(!part)break;
       ar.push(part);
     }
   }
   return ar;
 }
 function fromParts(s,lambda){
   const b=[-1,-1,0,0];
   for(let i=0;i<lambda.length;i++){
     const p=63-i,q=p+lambda[i];
     b[p>>>5]^=bits[p&31];b[q>>>5]^=bits[q&31];
   }
   const i=locate(s,b[0],b[1],b[2],b[3]);
   if(i<0)throw 'missing label';
   return i;
 }
 function hookscore(s,i){
   const p=lab(s,i); let y=0;
   for(let j=0;j<p.length;j++)for(let k=0;k<p[j];k++){
     let h=p[j]-k;
     for(let l=j+1;l<p.length&&p[l]>k;l++)h++;
     y+=Math.log(h);
   }
   return y;
 }
 function setup(prime){
   P=prime;
   for(let j=2;j*j<=P;j++)if(P%j===0)throw 'bad prime '+P;
   inv=new Int32Array(n+1);ifac=new Int32Array(n+1);dims=[];
   inv[1]=1;ifac[0]=1;dims[0]=Int32Array.of(1);
   for(let j=1;j<=n;j++){
     if(j>1)inv[j]=P-Math.floor(P/j)*inv[P%j]%P;
     ifac[j]=ifac[j-1]*inv[j]%P;
     dims[j]=op(j-1,1,1,dims[j-1],null)[0];
   }
 }
 const candidates=[];
 function genSym(r,m,b){
   if(!r){
     const i=locate(n,b[0],b[1],b[2],b[3]);
     if(i<0)throw 'bad self-conj';
     candidates.push([hookscore(n,i),i]);
     return;
   }
   for(let k=Math.min(m,r-((r&1)?0:1));k>0;k-=2){
     const a=(k-1)/2,w=63-a,z=64+a;
     b[w>>>5]^=bits[w&31];b[z>>>5]^=bits[z&31];
     genSym(r-k,k-2,b);
     b[w>>>5]^=bits[w&31];b[z>>>5]^=bits[z&31];
   }
 }
 genSym(n,n-((n&1)?0:1),[-1,-1,0,0]);
 candidates.sort((r,t)=>r[0]-t[0]||r[1]-t[1]);
 const except=[fromParts(n,[n]),fromParts(n,[n-1,1]),fromParts(n,[n-2,2])],sgn=fromParts(n,Array(n).fill(1));
 const forcedSource=opts.force?fromParts(n,opts.force):null, results=[];
 for(let [score,i] of forcedSource===null?candidates:[[0,forcedSource]]){
   const marks=new Uint8Array(sizes[n]);
   let missing=Infinity;
   for(let prime of (opts.primes||[67108859,67108837])){
      setup(prime);
      const v=new Int32Array(sizes[n]);v[i]=1;
      const [ordinary,trace]=calc(n,n,0,v,v);
      if(opts.receive) opts.receive(prime,lab(n,i),ordinary,trace,j=>lab(n,j));
      missing=0;let misses=[];
      for(let j=0;j<sizes[n];j++){
         const a=(ordinary[j]+trace[j])%P,b=(ordinary[j]-trace[j]+P)%P;
         if(a)marks[j]|=1;if(b)marks[j]|=2;
         const isHead=except.includes(j);
         if(isHead&&b)throw 'antisym exception arithmetic failure n='+n;
         if(j===sgn&&a&&b)throw 'self-conj sign arithmetic failure n='+n;
         if(opts.debug && n===10&&lab(n,j).join(',')==='7,3')opts.debug(a,b,P);
         const need=isHead?1:j===sgn?0:3;
         if(need?(marks[j]&need)!==need:!marks[j]){
           missing++;if(misses.length<10)misses.push(lab(n,j));
         }
      }
      results.push({part:lab(n,i),prime,missing,misses});
      if(!missing){
        return {n,p:sizes[n],part:lab(n,i),prime,attempts:results.length,moves,calls,results:opts.verbose?results:undefined};
      }
   }
 }
 return {n,failed:true,p:sizes[n],moves,calls,results};
}

if(typeof require !== 'undefined' && require.main===module) {
  const argv=process.argv.slice(2);
  let fixed=null, tests;
  if(argv[0]==='--fixed'){
    if(argv.length!==3)throw new Error('usage: node verify.js --fixed n a,b,...');
    tests=[Number(argv[1])];
    fixed=argv[2].split(',').map(Number);
    const n=tests[0], size=fixed.reduce((a,b)=>a+b,0);
    if(size!==n||fixed.some((x,i)=>!Number.isInteger(x)||x<=0||(i>0&&x>fixed[i-1])))
      throw new Error('bad fixed partition');
    const transpose=Array.from({length:fixed[0]},(_,j)=>fixed.filter(x=>x>j).length);
    if(transpose.join(',')!==fixed.join(','))throw new Error('fixed source must be self-conjugate');
  } else {
    tests=argv.length?argv.map(Number):Array.from({length:55},(_,i)=>10+i);
  }
  for(const n of tests) {
    if(!Number.isInteger(n)||n<10||n>64)throw new Error('need 10 <= n <= 64');
    const t=Date.now(), q=solve(n,{verbose:true,force:fixed});
    console.log(JSON.stringify({ms:Date.now()-t,...q}));
    if(q.failed)process.exitCode=2;
  }
}
if(typeof module !== 'undefined')module.exports=solve;

