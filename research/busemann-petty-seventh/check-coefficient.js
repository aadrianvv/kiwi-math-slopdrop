// Node.js; exact arithmetic check of the degree-six coefficient.
// f = P_6 times 16; polynomials are in ascending monomial order.
const f = [-5n, 0n, 105n, 0n, -315n, 0n, 231n];
const deriv = a => a.slice(1).map((v, i) => v * BigInt(i + 1));
const mul = (a, b) => {
  const c = Array(a.length + b.length - 1).fill(0n);
  for (let i = 0; i < a.length; i++)
    for (let j = 0; j < b.length; j++) c[i + j] += a[i] * b[j];
  return c;
};
const sum = (...a) => Array.from({length: Math.max(...a.map(v => v.length))},
  (_, j) => a.reduce((s, v) => s + (v[j] ?? 0n), 0n));
const scale = (a, r) => a.map(v => v * r);
const p = deriv(f), oneMinusZ2 = [1n, 0n, -1n];
const b1 = sum(f, scale(mul([0n, 1n], p), -1n));
const b2 = sum(b1, mul(oneMinusZ2, deriv(p)));
const trace = sum(b1, b2);
// Expand (1) directly before averaging in z. Funk eigenvalue = -5/16.
// Multiply by 16^4 to keep all terms integral.
const q = sum(scale(mul(b1, b2), 256n),
  scale(mul(f, f), 100n - 256n),
  scale(mul(oneMinusZ2, mul(p, p)), 256n),
  scale(mul(f, trace), 160n));
const common = [1n, 3n, 5n, 7n, 9n, 11n, 13n].reduce((x, y) => x * y);
const N = q.reduce((s, v, i) => i % 2 ? s : s + v * common / BigInt(i + 1), 0n);
const D = 65536n * common;
if (N * 832n !== -231n * D) throw new Error("Coefficient mismatch");
console.log("Normalized second-order coefficient: -231/832");
