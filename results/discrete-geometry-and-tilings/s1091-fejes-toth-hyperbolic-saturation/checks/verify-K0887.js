function gcd(a,b) {
  while (b !== 0n) [a,b] = [b,a%b];
  return a;
}
function isqrt(n) {
  if (n === 0n) return 0n;
  let x = 1n << BigInt(Math.ceil(n.toString(2).length/2));
  for (;;) {
    const y = (x+n/x)/2n;
    if (y >= x) return x;
    x = y;
  }
}
const M = 1000000000n, limit = 8943n*M/10000n;
const phi = Array.from({length:320}, (_,q) => {
  let s=0n;
  for(let a=1;a<=q;a++) if(gcd(BigInt(a),BigInt(q))===1n) s++;
  return s;
});
let smallest=null, argmin=null, tests=0;
for (let m=2n;m<320n;m++) if(m!==3n) {
  let sum=0n;
  for(let c=1n;c<m;c++) {
    sum += 2n*phi[Number(c)]*isqrt(M*M*(m*m-c*c)/(c*c*(m**4n-1n)));
  }
  if(sum<=limit) throw Error('lower bound failed at m='+m);
  if(smallest===null||sum<smallest) {smallest=sum;argmin=m;}
  tests++;
}
function add([a,b],[c,d]) {
  const x=a*d+b*c,y=b*d,k=gcd(x<0n?-x:x,y);
  return [x/k,y/k];
}
let upper=[0n,1n];
for(let k=0n;k<=12n;k++) {
  upper=add(upper,[(k%2n===0n?1n:-1n)*3n**(2n*k+1n),4n**(2n*k+1n)*(2n*k+1n)]);
}
for(const term of [[1n,4n],[1n,1536n],[3n,655360n],[1n,1032192n]])
  upper=add(upper,term);
if(upper[0]*10000n>=8943n*upper[1]) throw Error('upper bound failed');
console.log(tests, String(smallest), String(argmin), upper.map(String));
// 317, 894427190, 2, [1684479992264357431219823, 1883851811626902198681600]
