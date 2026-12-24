const I = Array.from({length: 6}, (_, i) =>
  Array.from({length: 6}, (_, j) => +(i === j)));
const A = [[2,0,-1,0,0,0],[0,2,0,-1,0,0],[-1,0,2,-1,0,0],
           [0,-1,-1,2,-1,0],[0,0,0,-1,2,-1],[0,0,0,0,-1,2]];
const add = (a,b) => a.map((r,i) => r.map((x,j) => x+b[i][j]));
const mul = (a,b) => a.map(r => I.map((_,j) =>
  r.reduce((s,x,k) => s+x*b[k][j], 0)));
const same = (a,b) => a.every((r,i) => r.every((x,j) => x===b[i][j]));
const s = I.map((_,i) => I.map((r,k) => r.map((x,j) => x-(k===i ? A[i][j]:0))));
const word = w => [...w].reduce((m,i) => mul(m,s[Number(i)-1]), I);
const det = a => a.length===0 ? 1 : a[0].reduce((z,x,j) => z+
  (-1)**j*x*det(a.slice(1).map(r => r.filter((_,i) => i!==j))), 0);
const a='123142314542314565423456', b='123431542314565423143546',
      c='123142354231435465423456';
const rows = [['',1,6,64,a],['13',3,3,16,b],['1356',3,0,4,b],
  [a,3,-3,1,a],['234254',4,2,16,c],['1345',5,1,4,null],
  ['123142345465',6,1,9,a],['12342546',9,0,1,c],['123456',12,-1,1,a]];
const Z=I.map(r => r.map(() => 0));
for(const [w,o,tr,d,u] of rows){
  const v=word(w); let p=I,k=0;
  do {p=mul(p,v); if(++k>o) throw Error(w+' order');} while(!same(p,I));
  if(k!==o || v.reduce((t,r,i)=>t+r[i],0)!==tr || det(add(v,I))!==d)
    throw Error(w+' class');
  if(u) {const z=word(u); if(!same(mul(v,z),mul(z,v)) ||
    !same(add(add(mul(z,z),z),I),Z)) throw Error(w+' witness');}
}
console.log('PASS (nine Weyl rows, eight order-three witnesses)');
