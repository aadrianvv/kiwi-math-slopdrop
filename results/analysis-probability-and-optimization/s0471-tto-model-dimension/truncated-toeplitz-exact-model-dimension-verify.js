"use strict";
const p = 104729;
for (let d=2; d*d<=p; ++d) if (p%d===0) throw Error("not prime");
const m=x=>((x%p)+p)%p;
function inv(a) {
  a=m(a);
  if (!a) throw Error("zero denominator");
  let v=1;
  for(let b=p-2;b;b>>=1,a=m(a*a)) if(b&1) v=m(v*a);
  return v;
}
const data=[
 [[78,246],[180,115],[12,63],[153,98],[21,67]],
 [[52,154,184],[115,36,137],[182,15,184],[228,32,186],[216,157,58]],
 [[27,83,215,183],[121,199,150,80],[11,106,139,245],[60,24,34,19],[107,110,1,161]],
 [[242,77,19,192,88],[90,119,66,230,230],[217,49,107,152,92],[60,210,195,3,175],[92,62,226,231,195]],
 [[94,109,167,216,138,113],[97,58,236,94,192,163],[94,46,188,221,214,43],[157,197,108,207,153,43],[128,142,188,43,216,63]],
 [[6,4,94,132,99,63,45],[166,171,200,132,93,165,121],[140,32,15,247,235,20,142],[128,229,48,185,147,167,99],[78,249,96,88,82,191,220]]
];
function rank(A) {
  let k=0;
  for(let j=0;j<A[0].length&&k<A.length;j++){
    let i=k; while(i<A.length&&!A[i][j]) i++;
    if(i===A.length) continue;
    [A[k],A[i]]=[A[i],A[k]];
    const s=inv(A[k][j]);
    for(let q=j;q<A[0].length;q++) A[k][q]=m(s*A[k][q]);
    for(let l=k+1;l<A.length;l++) if(A[l][j]){
      const t=A[l][j];
      for(let q=j;q<A[0].length;q++) A[l][q]=m(A[l][q]-t*A[k][q]);
    }
    k++;
  }
  return k;
}
for(const [u,zx,zy,ax,ay] of data) {
  const n=u.length, t=Array.from({length:n},(_,i)=>i);
  const W=(i,j)=>m(u[i]*u[j]*inv(t[i]-t[j]));
  const A=[zx,zy].map((z,f)=>t.map(i=>t.map(j=>
    i===j?(f?ay:ax)[i]:m(W(i,j)*(z[i]-z[j])))));
  const cols=[];
  for(let a=0;a<n;a++) for(let b=a+1;b<n;b++)
    cols.push((f,i,j)=>m((i===a?A[f][b][j]:0)-(i===b?A[f][a][j]:0)
                       -(j===b?A[f][i][a]:0)+(j===a?A[f][i][b]:0)));
  for(let l=0;l<n;l++){
    cols.push((f,i,j)=>i===j?0:m(-(Number(i===l)-Number(j===l))*A[f][i][j]*inv(t[i]-t[j])));
    cols.push((f,i,j)=>i===j?0:m(A[f][i][j]*(i===l?inv(u[i]):j===l?inv(u[j]):0)));
    for(const h of [0,1]){
      cols.push((f,i,j)=>f!==h||i===j?0:m((Number(i===l)-Number(j===l))*W(i,j)));
      cols.push((f,i,j)=>f===h&&i===l&&j===l?1:0);
    }
  }
  const rows=[];
  for(const f of [0,1]) for(let i=0;i<n;i++) for(let j=i;j<n;j++)
    rows.push(cols.map(F=>F(f,i,j)));
  const r=rank(rows);
  if(r!==n*(n+1)) throw Error("rank failure at n="+n+", got "+r);
  console.log(n,r);
}
