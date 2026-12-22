// Source data only: Kenta Kitamura's ordered Gaussian-integer rows, supplied
// with the bapat-lal-q-permanent-lean certificate. Apache-2.0.
// Pinned upstream commit: 4200da4fc1a132d69c23fb877795b5b72089544b.
// Upstream license: https://github.com/KitaKen1/bapat-lal-q-permanent-lean/blob/4200da4fc1a132d69c23fb877795b5b72089544b/LICENSE
// The BigInt inequalities and this independent replay are the new computation.
const R = [
  [-60,72,-35],[-55,80,-21],[52,-85,-1],[49,-84,21],
  [63,-61,48],[52,-68,52],[68,-51,53],[39,-83,40],
  [-41,91,5],[45,-58,68],[59,-46,66],[30,-95,7],
  [32,-60,73],[48,-83,-27],[49,-32,81],[-21,79,-57],
  [-44,80,41],[63,-29,72],[36,-19,91],[21,-23,95],
  [14,-99,-4],[-33,80,51],[-73,36,-59],[-48,1,-88],
  [-19,75,64],[31,21,93],[59,-6,80],[2,93,-37],
  [5,84,-55],[16,70,70],[45,28,85],[-24,-75,-61],
  [27,-43,-86],[34,65,68],[70,-7,72],[-61,-18,-77],
  [45,60,67],[54,42,73],[20,47,-86],[28,96,6],
  [76,-20,62],[25,86,-44],[28,10,-96],[41,-51,-76],
  [44,82,37],[71,16,68],[66,39,64],[42,91,6],
  [61,58,54],[57,72,40],[42,88,-22],[-53,-83,-15],
  [38,59,-71],[42,76,-50],[40,-7,-91],[41,34,-84],
  [79,5,61],[77,29,57],[74,46,49],[68,65,33],
  [-55,-79,27],[65,75,12],[61,79,-11],[52,-56,-64],
  [50,-29,-82],[-55,-65,53],[77,54,33],[-51,-4,86],
  [75,65,15],[-54,-38,75],[84,-11,54],[71,69,-10],
  [61,49,-62],[66,63,-41],[84,37,40],[86,18,48],
  [-72,-62,31],[60,14,-79],[81,59,-3],[84,53,13],
  [79,57,-20],[88,41,25],[90,26,36],[73,45,-51],
  [69,30,-66],[89,4,46],[91,39,13],[89,45,-2],
  [61,-22,-76],[82,42,-39],[86,43,-27],[90,41,-15],
  [71,9,-70],[80,29,-53],[95,24,20],[94,12,31],
  [69,-10,-71],[95,30,-1],[78,7,-62],[84,17,-51],
  [90,26,-36],[95,27,-18],[92,-7,38],[98,19,6],
  [66,-37,-65],[94,16,-29],[98,17,-12],[90,8,-42],
  [99,7,14],[97,-1,25],[-77,20,61],[100,6,-1],
  [-85,6,52],[87,-27,41],[66,-54,-53],[92,-19,33],
  [99,1,-15],[96,-2,-28],[92,-9,-39],[84,-22,-49],
  [-98,12,-14],[76,-39,-52],[99,-12,3],[99,-13,-9],
  [96,-17,-24],[95,-23,20],[91,-27,-33],[85,-36,-39],
  [95,-27,-16],[69,-61,-39],[96,-28,-2],[86,-40,32],
  [78,-51,-36],[94,-34,8],[90,-39,22],[89,-42,-17],
  [83,-52,-22],[88,-47,-7],[-73,64,24],[87,-49,7],
  [84,-50,22],[76,-63,-12],[82,-57,10],[79,-62,-1]
];

const N=144n,D=65536n,Q=1n<<50n,QL=1n<<40n;
const A=R.map(([a,u,v])=>[BigInt(a),0n,BigInt(u),BigInt(v)]);
const B=R.map(([a,u,v])=>[BigInt(u),BigInt(v),BigInt(a),0n]);
const ulo=[57344n,67584n,8192n,18432n];
function floor(a,b){ if(b<=0n)throw Error("bad denominator");return a<0n?-((-a+b-1n)/b):a/b}
function ceil(a,b){return -floor(-a,b)}
function max(...vals){return vals.reduce((x,y)=>x>=y?x:y)}
function min(...vals){return vals.reduce((x,y)=>x<=y?x:y)}
function abs(x){return x<0n?-x:x}
function ivsq(a,b){return a<=0n&&b>=0n?0n:min(a*a,b*b)}
function ops(r,s,t){let [a,b,u,v]=r;return [a*D+u*s-v*t,b*D+v*s+u*t]}
function ell(r,s,t){let [x,y]=ops(r,s,t);return x*x+y*y}
function den(s,t){return D*D+s*s+t*t}
function dsq(a,b,c,d){return D*D+ivsq(a,b)+ivsq(c,d)}
const sx=62325n,sy=13380n,P0=A.reduce((p,r)=>p*ell(r,sx,sy),1n),D0=den(sx,sy)**N;
function ubJ(a,b,c,d,L){
 const H=(b-a)/2n,J=(d-c)/2n,s=a+H,t=c+J,dc=den(s,t),de=dsq(a,b,c,d);
 let allP=1n,gXl=-ceil(2n*N*Q*s,dc),gXh=-floor(2n*N*Q*s,dc),gYl=-ceil(2n*N*Q*t,dc),gYh=-floor(2n*N*Q*t,dc),C=-floor(N*Q,dc);
 for(let r of L){
   let [,,u,v]=r,[x,y]=ops(r,s,t),L0=x*x+y*y;if(!L0)return false;
   let gx=2n*Q*(x*u+y*v),gy=2n*Q*(-x*v+y*u);
   allP*=L0;gXl+=floor(gx,L0);gXh+=ceil(gx,L0);gYl+=floor(gy,L0);gYh+=ceil(gy,L0);C+=ceil(Q*(u*u+v*v),L0);
 }
 let E=H*max(abs(gXl),abs(gXh))+J*max(abs(gYl),abs(gYh))+ (H*H+J*J)*max(C,0n),K=de*N*Q;
 return allP*D0*(K+E*dc)**N < P0*(dc*K)**N;
}
function corner(a,b,c,d){return [[a,c],[a,d],[b,c],[b,d]]}
function ubb(a,b,c,d,L){let E=dsq(a,b,c,d),p=1n,z=corner(a,b,c,d);for(let r of L)p*=max(...z.map(([s,t])=>ell(r,s,t)));return p*D0<P0*E**N}
function cover(a,b,c,d,L,main){let counts=[0,0,0],depth=0,q=[[a,b,c,d,0]],steps=0;
 while(q.length){let [a,b,c,d,k]=q.pop();steps++;depth=Math.max(depth,k);
  if(main&&a>=ulo[0]&&b<=ulo[1]&&c>=ulo[2]&&d<=ulo[3]){counts[0]++;continue}
  if(ubJ(a,b,c,d,L)){counts[1]++;continue}
  if(ubb(a,b,c,d,L)){counts[2]++;continue}
  if(k>=13)throw Error("depth "+[a,b,c,d,k]);let x=(a+b)/2n,y=(c+d)/2n;
  q.push([a,x,c,y,k+1],[x,b,c,y,k+1],[a,x,y,d,k+1],[x,b,y,d,k+1]);
 }
 return {counts,depth,steps};
}
function local(a,b,c,d){let e=dsq(a,b,c,d),S=0n,z=corner(a,b,c,d);
 for(let i=0;i<A.length;i++){
  let r=A[i],[,,u,v]=r,w=2n*BigInt(i)-N+1n,xy=z.map(([s,t])=>ops(r,s,t)),
    X=xy.map(z=>z[0]),Y=xy.map(z=>z[1]);
  let l=ivsq(min(...X),max(...X))+ivsq(min(...Y),max(...Y)); if(!l)return false;
  let h=max(...xy.map(([x,y])=>x*x+y*y)),j=min(...xy.map(([x,y])=>w*(-4n*(x*u+y*v)-(x*v-y*u))));
  S+=floor(QL*j,j>=0n?h:l);
 }
 return 25n*e*S>73n*QL*D*N*N;
}
function loc(){let q=[[...ulo,0]],depth=0,count=0;while(q.length){let [a,b,c,d,k]=q.pop();depth=Math.max(depth,k);
 if(local(a,b,c,d)){count++;continue}
 if(k>=10)throw Error("local depth "+[a,b,c,d,k]);let x=(a+b)/2n,y=(c+d)/2n;
 q.push([a,x,c,y,k+1],[x,b,c,y,k+1],[a,x,y,d,k+1],[x,b,y,d,k+1]);
 }return {count,depth}};

function assertJSON(got,expected,label) {
  if(JSON.stringify(got)!==JSON.stringify(expected))
    throw Error(label+" count mismatch: "+JSON.stringify(got));
  console.log("PASS "+label+" "+JSON.stringify(got));
}
if(R.length!==144)throw Error("row count");
for(let i=0;i<3;i++)for(let j=i+1;j<3;j++){
 const [a,u,v]=R[i],[b,s,t]=R[j];
 if(a*s-b*u===0 && a*t-b*v===0)throw Error("projective roots");
}
if(2n*73n*73n<=17n*25n*25n)throw Error("projection constant");
assertJSON(cover(-2n*D,2n*D,-2n*D,2n*D,A,true),{counts:[10,745,2],depth:8,steps:1009},"direct");
assertJSON(cover(-D/2n,D/2n,-D/2n,D/2n,B,false),{counts:[0,134,2],depth:6,steps:181},"inverse");
assertJSON(loc(),{count:3610,depth:6},"local");

