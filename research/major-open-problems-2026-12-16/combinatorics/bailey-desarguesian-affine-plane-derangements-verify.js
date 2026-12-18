// Exact finite-field replay for the Bailey derangements, no dependencies.
"use strict";
const range = (n) => Array.from({length:n}, (_,i)=>i);
function check(b, message) {if (!b) throw Error(message);}
function field(p, m, mul, add, neg) {
  const q=p**m, F=range(q);
  const inv=F.map(x=>x ? F.find(y=>mul(x,y)===1) : undefined);
  check(F.slice(1).every(x=>inv[x]!==undefined),"nonfield modulus");
  return {p,q,F,add,mul,sub:(a,b)=>add(a,neg(b)),div:(a,b)=>mul(a,inv[b])};
}
function prime(p) {
  return field(p,1,(a,b)=>a*b%p,(a,b)=>(a+b)%p,(a)=>(p-a)%p);
}
function binary(m, polynomial) {
  const q=1<<m;
  function mul(a,b) {
    let r=0; while (b) {
      if (b&1) r^=a;
      b>>=1; a<<=1; if (a&q) a^=polynomial;
    } return r;
  }
  return field(2,m,mul,(a,b)=>a^b,(a)=>a);
}
function ternary9() { // F_3[X]/(X^2+1).
  return field(3,2,
    (a,b)=>((a%3)*(b%3)+6-Math.floor(a/3)*Math.floor(b/3))%3
        +3*(((a%3)*Math.floor(b/3)+(b%3)*Math.floor(a/3))%3),
    (a,b)=>(a%3+b%3)%3+3*((Math.floor(a/3)+Math.floor(b/3))%3),
    (a)=>(3-a%3)%3+3*((3-Math.floor(a/3))%3));
}
function construction(G) {
  const {p,q,F,add,mul,sub,div}=G, I=q, X=range(q+1);
  const sq=x=>mul(x,x), twice=x=>add(x,x);
  const a=p===2 ? F.find(x=>x!==0&&x!==1&&mul(x,add(x,1))!==1) : null;
  const d=p===2 ? mul(a,add(a,1)) : null;
  const rows=[];
  for (const t of F) {
    const base=X.map(c=>{
      if(c===I)return t;
      if(c===t)return I;
      if(p!==2)return sub(twice(c),t);
      if(c===0)return mul(t,div(a,add(a,1)));
      if(t===0)return mul(a,c);
      if(t===mul(add(a,1),c))return 0;
      return add(t,c);
    });
    let mark=F.map(()=>-1);
    for (const c of F) if (c!==t) {
      const y=p!==2 ? add(div(sq(t),twice(1)),twice(c))
        : c===0 ? 0 : t===0 ? mul(add(1,d),sq(c)) : add(sq(t),sq(c));
      check(mark[y]===-1,"mark collision");
      mark[y]=c;
    }
    for (const y of F) {
      const row=base.slice(), c=mark[y];
      if (c!==-1) [row[I],row[c]]=[row[c],row[I]];
      rows.push(row);
    }
  }
  return rows;
}
const four="10342 10423 12340 20341 32410 32401 34102 14023 20143 43102 43120 43021 42310 23401 24013 34012"
  .split(" ").map(s=>[...s].map(Number));
function validate(G, rows) {
  const {q,F,add,mul}=G, X=range(q+1);
  for(const R of rows) check(R.length===q+1 && new Set(R).size===q+1 &&
    R.every((u,c)=>u>=0&&u<=q&&u!==c),"not a derangement");
  check(rows.length===q*q,"point count");
  for (const c of X) for (const b of F) {
    const S=new Set(F.map(t=>c===q ? rows[b*q+t][c] : rows[t*q+add(mul(c,t),b)][c]));
    check(S.size===q&&!S.has(c),"line check");
  }
  return q*(q+1);
}
let total=0;
for (const G of [prime(3),binary(2,7),prime(5),prime(7),binary(3,11),ternary9(),prime(11),binary(4,19),binary(5,37),binary(6,67)]) {
  const count=validate(G,G.q===4?four:construction(G));
  total+=count;
  console.log("PASS",G.q,count);
}
console.log("total",total);
