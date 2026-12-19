// Node.js, no dependencies. Rows/columns are actual monomials of T_{7,2,4}.
function basis(n, degree, k) {
  const out = [];
  function visit(exponents, remaining, floorBudget) {
    if (exponents.length === n) {
      if (remaining === 0) out.push(exponents);
      return;
    }
    for (let a = 0; a <= remaining && Math.floor(a / 2) < floorBudget; a++)
      visit([...exponents, a], remaining - a, floorBudget - Math.floor(a / 2));
  }
  visit([], degree, k);
  return out;
}
const source = basis(7, 8, 4), target = basis(7, 9, 4);
const rowId = new Map(target.map((b, j) => [b.join(), j]));
const p = 101, inverse = [0, 1];
for (let j = 2; j < p; j++) inverse[j] = p - (Math.floor(p / j) * inverse[p % j]) % p;
function column(a) {
  const v = new Uint8Array(target.length);
  for (let i = 0; i < a.length; i++) {
    const b = a.slice();
    b[i]++;
    const j = rowId.get(b.join());
    if (j !== undefined) v[j] = 1;
  }
  return v;
}
const pivots = new Map();
for (const a of source) {
  const u = column(a);
  for (let j = 0; j < u.length; j++) {
    if (!u[j]) continue;
    const pivot = pivots.get(j);
    const m = u[j];
    if (!pivot) {
      const col = [], values = [];
      for (let l = j + 1; l < u.length; l++) if (u[l]) {
        col.push(l);
        values.push(u[l] * inverse[m] % p);
      }
      pivots.set(j, [col, values]); // leading entry normalized to 1
      break;
    }
    const [col, values] = pivot;
    u[j] = 0;
    for (let l = 0; l < col.length; l++) {
      const w = u[col[l]] - m * values[l];
      u[col[l]] = w >= 0 ? w : (w % p + p) % p;
    }
  }
}
function orbitCount(n, degree, k, previous = degree) {
  if (!n) return +(degree === 0);
  let count = 0;
  for (let a = Math.min(degree, previous); a >= 0; a--) {
    const j = Math.floor(a / 2);
    if (j < k) count += orbitCount(n - 1, degree - a, k - j, a);
  }
  return count;
}
const k5SourceInvariant = orbitCount(7, 10, 5);
const k5TargetInvariant = orbitCount(7, 11, 5);
if (source.length !== 2793 || target.length !== 3535 || pivots.size !== source.length ||
    k5SourceInvariant !== 31 || k5TargetInvariant !== 30)
  throw new Error("Unexpected exact rank or orbit count");
console.log({ k4Rows: target.length, k4Columns: source.length, k4RankModulo101: pivots.size,
              k5SourceInvariant, k5TargetInvariant });
