function coftab(N=20,Nq=48,Nv=48,T=72){
 const z0=[.12523340851146891547,.36783149899818019375,.58731795428661744730,.76990267419430468704,.90411725637047485668,.98156063424671925069],w0=[.24914704581340278500,.23349253653835480876,.20316742672306592175,.16007832854334622633,.10693932599531843096,.04717533638651182719]
 const x=[],a=[],b=[],J=N+1
 const P8=x=>x*x*x*x*x
 for(let i=0;i<N;i++)for(let k=0;k<12;k++){
  let h=k%6,t=(1+(k>=6?1:-1)*z0[h])/2
  x.push((i+t)/N);a.push(w0[h]*(1-t)/(2*N));b.push(w0[h]*t/(2*N))
 }
 let tab=Array.from({length:7},()=>new Float64Array(J**3)),mom=Array.from({length:7},()=>new Float64Array(4*J**3)), w=new Float64Array(7)
 const pair=(A,B,C,D)=>{
  const s=A+B+C+D,v=A*B+C*D, e=v+(A+B)*(C+D)
  return s*(s*s*s*s-4*(v*e+(A*A+B*B)*C*D+(C*C+D*D)*A*B))
 }
 for(let i=0;i<x.length;i++){
  const X=x[i], xx=1+X
  for(let j=0;j<x.length;j++){
   const Y=x[j], xy=1+X*Y, yy=1+Y, base=X*X*Y
   for(let k=0;k<x.length;k++){
    const Z=x[k], r=Z*Y*X,s=Z*Y,t=Z, zz=1+Z,yz=1+s,xyz=1+r
    w[0]=P8(1/(xx*xy*xyz))
    w[1]=P8(1/(xx*yy*yz))
    w[2]=P8(Y/(xy*yy*zz))
    w[3]=P8(Y*Z*Z/(xyz*yz*zz))
    w[4]=P8(Y/(xy*xyz*yy*yz))*pair(r,s,t,1)
    w[5]=P8(1/(xx*xyz*yy*zz))*pair(r,t,s,1)
    w[6]=P8(1/(xx*xy*yz*zz))*pair(r,1,s,t)
    let p=((i/12|0)*J+(j/12|0))*J+(k/12|0)
    for(let d=0;d<7;d++){
     let f=tab[d],Pi=base*w[d],ui=a[i]*Pi,vi=b[i]*Pi,u=ui*a[j],v=ui*b[j],l=vi*a[j],m=vi*b[j]
     let mm=mom[d],m0=(u+v+l+m)*(a[k]+b[k])
     mm[p*4]+=m0; mm[p*4+1]+=m0*X; mm[p*4+2]+=m0*X*Y; mm[p*4+3]+=m0*r
     f[p]+=u*a[k];f[p+1]+=u*b[k];f[p+J]+=v*a[k];f[p+J+1]+=v*b[k]
     f[p+J*J]+=l*a[k];f[p+J*J+1]+=l*b[k];f[p+J*J+J]+=m*a[k];f[p+J*J+J+1]+=m*b[k]
    }
   }
  }
 }
 const ids=[1,2,4,8,3,5,9]
 let ret=Array.from({length:Nq+1},()=>new Float64Array(T+1))
 const D=13/720-Math.PI**2/15015
 const arg=new Float64Array(4)
 for(let i=0;i<=N;i++)for(let j=0;j<=N;j++)for(let k=0;k<=N;k++){
  let p=(i*J+j)*J+k
  const fav=[1,i/N,i*j/N/N,i*j*k/N/N/N]
  for(let d=0;d<7;d++){
   let f=tab[d][p]*48/(64*D),id=ids[d]
   for(let a=0;a<4;a++)arg[a]=(id&(1<<a))?fav[a]:-fav[a]
   for(let a=0;a<4;a++)for(let b=0;b<4;b++)if(a!=b){
    let h=0;while(h==a||h==b)h++
    let g=6-a-b-h
    let l=(arg[h]+arg[g])/2,u=Math.abs(arg[h]-arg[g])/2,E=(arg[a]+arg[b])/2,dv=(arg[a]-arg[b])/Nv
    for(let m=0;m<=Nq;m++){
     let e=(m*l+(Nq-m)*E)/Nq,W=m*u/Nq,rr=ret[m]
     for(let v=0;v<=T;v++){
      let m0=Math.abs(e+dv*v)
      rr[v]+=f*(m0<W?m0+(W-m0)*(W-m0)/(2*W):m0)
     }
    }
   }
  }
 }
 let gi=Array.from({length:17},()=>0),gu=Array.from({length:17},()=>0),M=0
 for(let i=0;i<=N;i++)for(let j=0;j<=N;j++)for(let k=0;k<=N;k++){
  let p=(i*J+j)*J+k
  const fav=[1,i/N,i*j/N/N,i*j*k/N/N/N]
  for(let d=0;d<7;d++)for(let sig=0;sig<2;sig++){
   let f=48/(64*D)*(sig?tab[d][p]:1),id=ids[d]
   for(let a=0;a<4;a++)arg[a]=((id&(1<<a))?1:-1)*(sig?fav[a]:mom[d][p*4+a])
   for(let a=0;a<4;a++)for(let b=0;b<4;b++)if(a!=b){
    let h=0;while(h==a||h==b)h++
    let g=6-a-b-h
    let l=(arg[h]+arg[g])/2,u=Math.abs(arg[h]-arg[g])/2,E=arg[a]
    if(sig)M+=f*Math.abs(arg[a]-arg[b])
    for(let m=0;m<=16;m++){
     let e=Math.abs((m*l+(16-m)*E)/16),W=m*u/16
     ;(sig?gu:gi)[m]+=f*(e<W?e+(W-e)*(W-e)/(2*W):e)
    }
   }
  }
 }
 return [M,gi,gu,ret.map(x=>Array.from(x))]
 
}

function certificate(W){
 const n=128**2, p=48, QD=n*48*20000, H=QD/n, Nq=48,Nv=48
 const B=W.map(r=>r.map(x=>Math.ceil(x*1e6)/1e6+.00001))
 const integ=B.map(r=>{let b=[0];for(let j=0;j<72;j++)b.push(b[j]+(r[j]+r[j+1])/96);return b})
 const I=(i,v)=>{
   if(v<=0)return v*B[i][0]
   let u=v*Nv,j=Math.floor(u),t=u-j
   if(j>=72)throw Error('height overflow')
   return integ[i][j]+t*(B[i][j]*(1-t/2)+B[i][j+1]*t/2)/48
 }
 const P=Array.from({length:129},(_,i)=>n-(128-i)**2)
 const D=x=>n*(n*n+x*n+x*x), test=(x,k)=>1000*x*x*x-k*D(x)
 let got=[],calls=0
 for(let k=54;k<334;k+=17){
  let e=(2*k+17)/2000, J=n*(20000+7*(2*k+17)), R=(1+.7*e)**2
  let best=0,arg=[]
  function run(s,t,u,v){
   calls++
   const hs=s*H,ht=t*H,r=R*n*n/(n*n+s*n+s*s),z=R*n*n/(n*n+t*n+t*t)
   function L(y){return u*r*(y<=hs?1:(QD-y)/(QD-hs))+v*z*(y<=ht?1:(QD-y)/(QD-ht))}
   function A(y){return R*((1-2*e)+(3*e-1)*(y/QD))*.5}
   let acc=0
   function slab(i,l,h){
    const t0=(l-i*J)/J,t1=(h-i*J)/J,q0=l/(48*J),q1=h/(48*J)
    let a=A(l),b=A(h),x=L(l)-a,y=L(h)-b
    let u0=I(i,a)+I(i,x),u1=I(i,b)+I(i,y),w0=I(i+1,a)+I(i+1,x),w1=I(i+1,b)+I(i+1,y)
    let U=u0+(w0-u0)*t0,V=u1+(w1-u1)*t1,Z=u0+(w0-u0)*t1+u1+(w1-u1)*t0
    acc+=(h-l)/(96*J)*(q0*(3*U+Z+V)+q1*(U+Z+3*V))
   }
   for(let i=0;i<48;i++){
    let left=i*J,rt=Math.min((i+1)*J,QD)
    if(left>=rt)break
    for(let b of [hs,ht,QD]){
      let h=Math.min(b,rt)
      if(left<h){let m=(left+h)/2;slab(i,left,m);slab(i,m,h);left=h}
    }
   }
   if(acc>best){best=acc;arg=[s,t,u,v]}
  }
  for(let s of P){
   if(test(s,k+17)>0)continue
   if(test(s,k)>=0)run(s,s,1,0)
   for(let t of P)if(t>s&&test(t,k)>=0)for(let l of [k,k+17])if(test(s,l)<=0&&test(t,l)>=0){
    let u=test(t,l)*D(s),v=-test(s,l)*D(t)
    run(s,t,u/(u+v),v/(u+v))
   }
  }
  got.push([k,best,...arg])
 }
 return [calls,got]
}

const [M,lo,hi,W]=coftab()
for(let r of W)for(let j=0;j<=72;j++){
 if(r[j]<0||r[j]>5.9||(j&&r[j-1]>r[j]))throw Error('grid')
}
if(M>=3.449)throw Error('M')
const [calls,rows]=certificate(W)
if(calls!==119416||rows.some(r=>!(r[1]<.9991)))throw Error('profiles')
console.log(M,lo,hi,calls,rows)
