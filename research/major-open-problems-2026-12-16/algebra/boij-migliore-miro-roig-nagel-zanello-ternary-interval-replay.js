// Standalone Node.js. Exact census of the degree-nine, type-four ternary fiber.
function triples(d) {
  const R=[];
  for(let a=0;a<=d;++a) for(let b=0;b<=d-a;++b) R.push([a,b,d-a-b]);
  return R;
}
const F=triples(9), L=Array.from({length:10},(_,i)=>triples(i));
const masks=F.map(a=>L.map(row=>row.reduce((bits,b,i)=>
  b.every((v,j)=>v<=a[j]) ? bits|(1n<<BigInt(i)) : bits,0n)));
function popcount(bits) {
  let n=0;
  while(bits) {bits&=bits-1n; ++n;}
  return n;
}
const hist={}, meets=[0,0,0,0], reps={};
for(let a=0;a<55;++a) for(let b=a+1;b<55;++b)
for(let c=b+1;c<55;++c) for(let d=c+1;d<55;++d) {
  const h=i=>popcount(masks[a][i]|masks[b][i]|masks[c][i]|masks[d][i]);
  ++meets[0];
  if(h(8)!==10) continue;
  ++meets[1];
  if(h(6)!==23) continue;
  ++meets[2];
  const k=[h(5),h(7)].join(",");
  hist[k]=(hist[k]||0)+1;
  if(!reps[k]) reps[k]=[F[a],F[b],F[c],F[d]];
  if(h(5)===21) ++meets[3];
}
const expected={"21,17":3,"20,18":6,"21,19":3};
if(String(meets)!=="341055,103545,12,6" ||
   Object.keys(hist).length!==3 ||
   Object.keys(expected).some(k=>hist[k]!==expected[k])) throw Error("bad census");
function profile(facets) {
  return L.map(row=>row.filter(b=>facets.some(a=>b.every((v,j)=>v<=a[j]))).length);
}
const low=[[0,3,6],[2,5,2],[4,1,4],[6,3,0]];
const high=[[0,0,9],[2,2,5],[2,5,2],[5,2,2]];
if(String(profile(low))!=="1,3,6,10,15,21,23,17,10,4" ||
   String(profile(high))!=="1,3,6,10,15,21,23,19,10,4") throw Error("bad endpoints");
console.log({meets,hist,reps,low:profile(low),high:profile(high)});
