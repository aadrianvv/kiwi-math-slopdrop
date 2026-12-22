{
const blocks = [
  ["- r01 r00","- c01","+ r02 c02","- c00","+ r10 c10","- r11","- r12","- c12 c11"],
  ["- r11 r10","+ r00 c10 c00","+ r01","+ c11","+ r12 r02 c12","- c02","+ c01"],
  ["- r02 r12","+ r00 r01 r10 r11 c01 c02 c11 c12","- c10","+ c00"]
];
const V = ["r","c"].flatMap(s => [0,1].flatMap(i =>
  [0,1,2].flatMap(j => [0,1].map(z => s+i+j+z))));
const orders = blocks.map(B => B.flatMap(b => {
  const [sign,...types] = b.split(" ");
  return (sign==="+" ? [0,1] : [1,0]).flatMap(z => types.map(t => t+z));
}));
for (const L of orders)
  if (L.length!==24 || new Set(L).size!==24 || V.some(v=>!L.includes(v)))
    throw Error("not a permutation");
let comparable = 0;
for (const a of V) for (const b of V) if (a!==b) {
  const target = a[0]==="r" && b[0]==="c" && [1,2,3].every(i=>a[i]<=b[i]);
  if (target !== orders.every(L=>L.indexOf(a)<L.indexOf(b))) throw Error(a+" "+b);
  if (target) comparable++;
}
if (comparable!==54) throw Error("bad count");

}

{
const anchors = [
  ["033+","100-",0],
  ["103+","010-",1],["113+","020-",1],["123+","030-",1],
  ["130+","001-",2],["131+","002-",2],["132+","003-",2]
];
const rows = [
  "111- 000-","003- 001-","012- 001-","012+ 003-","102+ 003-","021- 010-",
  "030- 010-","102+ 010-","021+ 012-","103+ 012-","120+ 012-","123+ 012+",
  "131+ 012-","012+ 021-","112+ 021-","130+ 021-","132+ 021+","021+ 030-",
  "120+ 030-","113+ 102+","012+ 111-","021+ 111-","022+ 111-","102+ 111-",
  "120+ 111-","132+ 120+"
].map(w=>w.split(" "));
const le = (a,b) => a===b || (a[3]==="-" && b[3]==="+" && [0,1,2].every(i=>a[i]<=b[i]));
for (const [a,b] of [...anchors,...rows])
  if (le(a,b)||le(b,a)) throw Error("not incomparable");
const conflict = ([a,b],[c,d]) => le(b,c) && le(d,a);
let visits = 0, dead = 0;
function search(pending, assigned) {
  visits++;
  if (!pending.length) return true;
  let best = -1, choices;
  for (let i=0;i<pending.length;i++) {
    const free = [0,1,2].filter(k=>assigned.every(A=>A[2]!==k || !conflict(pending[i],A)));
    if (!free.length) { dead++; return false; }
    if (best<0 || free.length<choices.length) { best=i; choices=free; }
  }
  const rest = pending.filter((_,i)=>i!==best);
  return choices.some(k=>search(rest,[...assigned,[...pending[best],k]]));
}
if (search(rows,anchors) || visits!==26 || dead!==2) throw Error("bad obstruction");

}

