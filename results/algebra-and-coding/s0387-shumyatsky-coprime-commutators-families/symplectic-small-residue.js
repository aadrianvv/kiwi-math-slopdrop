for (const Q of [5,9,13,17,25,29,37,41,49,53]) {
  const p = Number.isInteger(Math.sqrt(Q)) ? Math.sqrt(Q) : Q;
  const mod = x => ((x % p) + p) % p;
  const range = n => Array.from({length:n}, (_, x) => x);
  const primeSq = new Set(range(p).map(x => mod(x*x)));
  const d = range(p).find(x => !primeSq.has(x));
  const lo = a => a%p, hi = a => Math.floor(a/p);
  const add = (a,b) => mod(lo(a)+lo(b)) + p*mod(hi(a)+hi(b));
  const neg = a => mod(-lo(a)) + p*mod(-hi(a));
  const mul = (a,b) => mod(lo(a)*lo(b)+d*hi(a)*hi(b)) +
                     p*mod(lo(a)*hi(b)+hi(a)*lo(b));
  const sq = new Set(range(Q).map(a => mul(a,a)));
  const B = [mod(2), ...range(Q).filter(b => b!==mod(2) && b!==mod(-2) &&
      sq.has(add(b,mod(2))) && !sq.has(add(b,mod(-2))))];
  const failed = range(Q).filter(k => !B.some(b =>
      sq.has(add(mul(b,b),neg(mul(mod(4),k))))));
  if (failed.length) throw new Error(JSON.stringify({Q,failed}));
  console.log(Q, B.length, failed.length);
}
