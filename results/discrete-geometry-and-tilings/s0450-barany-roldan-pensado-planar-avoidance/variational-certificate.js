function isqrt(n) {
  if (n < 2n) return n;
  let x = 1n << BigInt(Math.ceil(n.toString(2).length / 2));
  for (;;) {
    const y = (x + n / x) / 2n;
    if (y >= x) return x;
    x = y;
  }
}
function gcd(a, b) { while (b) [a, b] = [b, a % b]; return a; }
const N = 41, Q = 10n ** 20n, D = BigInt(N), counts = new Map();
for (let i = 0; i < N; ++i) for (let j = 1-N; j < N; ++j) {
  const b = i*i + j*j;
  if ((i > 0 || j > 0) && b < N*N && gcd(i, Math.abs(j)) === 1)
    counts.set(b, (counts.get(b) || 0) + 1);
}
if (2n*Q*49n**2001n > 10000n*2001n*(50n**2n-49n**2n)*50n**1999n)
  throw Error("log remainder");
const up = (n,d) => (n+d-1n)/d;
let sum = 0n;
for (const [b,num] of counts) {
  const B = isqrt(BigInt(b)*Q*Q), W = isqrt(BigInt(N*N-b)*Q*Q);
  const xlo = Q*W/(B+1n);
  const lamhi = up((D*Q+W+1n)*Q,B);
  const zhi = up((lamhi-Q)*Q,lamhi+Q);
  if (zhi*50n > 49n*Q) throw Error("log argument");
  const z2 = up(zhi*zhi,Q);
  let pow = zhi, total = 0n;
  for (let j=0; j<1000; ++j) {
    total += up(2n*pow,BigInt(2*j+1));
    pow = up(pow*z2,Q);
  }
  total += 10000n;
  const yhi = up((B+1n)*total,D*Q);
  sum += BigInt(num)*(xlo-yhi);
}
if (sum <= 0n) throw Error("rounding direction");
const lower = sum/(4n*D*D);
if (lower <= Q/4n) throw Error("comparison");
console.log([...counts.values()].reduce((a,b)=>a+b), counts.size, lower.toString());
