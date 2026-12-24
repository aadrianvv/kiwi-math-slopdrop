// Independent direct integer Koszul replay for the maximal cubic Gorenstein diagrams.
// This small-r replay is not used in the theorem proof. Entries of the symmetric
// third-derivative tensors are normalized to 1 on their indicated monomials.

const C=(n,k)=>{if(k<0||k>n)return 0;let a=1;for(let i=1;i<=k;i++)a=a*(n+1-i)/i;return Math.round(a);};
const perms=t=>[[t[0],t[1],t[2]],[t[0],t[2],t[1]],[t[1],t[0],t[2]],[t[1],t[2],t[0]],[t[2],t[0],t[1]],[t[2],t[1],t[0]]];
const pc=x=>{let c=0;while(x){c++;x&=x-1;}return c;};
function exactRank(cols) {
 const base=new Map;
 for (let v of cols) while (v.size) {
  let i=Math.min(...v.keys()), c=v.get(i),u=base.get(i);
  if (!u) {
   if (c!==1n && c!==-1n) throw Error("nonunit pivot "+c);
   if (c===-1n) for(const [j,z] of v) v.set(j,-z);
   base.set(i,v); break;
  }
  for(const [j,z] of u) {const x=(v.get(j)||0n)-c*z;if(x!==0n)v.set(j,x);else v.delete(j);}
 }
 return base.size;
}
function tensor(m,t) {
 const q=m*(m+1)/2,r=q+m+t;
 const form=[];
 for(let i=0,X=m;i<m;i++)for(let j=i;j<m;j++)form.push([i,j,X++]);
 if(t===1)form.push([r-1,r-1,r-1]);
 if(t>=2)for(let i=0;i<t-1;i++)form.push([i,q+m,q+m+1+i]);
 return {r,form};
}
function test(m,t) {
 const {r,form}=tensor(m,t),L=r-1,k=2*m+Math.min(t,2),s=r-k;
 const arr=Array.from({length:r},()=>Array.from({length:r},()=>[]));
 for(const T of form)for(const h of new Set(perms(T).map(u=>u.join(",")))) {
  const [a,b,c]=h.split(",").map(Number);arr[a][b].push(c);
 }
 const allowed=[];
 for(let a=1;a<=L;a++)for(let b=a;b<=L;b++)allowed.push(b);
 const G=i=>allowed.slice(allowed.length-s).reduce((a,b)=>a+C(b-1,i-1),0);
 let ranks=[];
 for(let p=1;p<r;p++){
  let cols=[];
  for(let S=0;S<(1<<r);S++)if(pc(S)===p)for(let b=0;b<r;b++){
   let M=new Map,e=1n;
   for(let a=0;a<r;a++)if((S>>a)&1){
    for(let c of arr[a][b])M.set((S^(1<<a))*r+c,e);
    e=-e;
   }
   if(M.size)cols.push(M);
  }
  let rank=exactRank(cols);
  if(rank!==k*C(L,p-1)+G(p)+G(r-p+1))throw Error([m,t,p,rank].join(","));
  ranks.push(rank);
 }
 return ranks;
}

for(let m=1;m<=3;m++)for(let t=0;t<=m+1;t++){
  const r=m*(m+3)/2+t;
  console.log(r, test(m,t).join(","));
}
