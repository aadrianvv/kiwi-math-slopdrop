import assert from "node:assert/strict";

const choose2 = n => n * (n - 1) / 2;

function joinSecondCoefficient(n, s) {
  const width = 2 * n - 3 + 3 * s;
  return choose2(n + 1) * choose2(width)
    + n * n * choose2(width - 1) + 3 * n * choose2(n - 1 + s)
    - choose2(n) * (choose2(width - 3) + (width + 1) * (width - 3))
    - 3 * n * (choose2(n - 2 + s) + (width + 1) * (n - 2 + s));
}

for (let n = 3; n <= 120; n++) {
  for (const join of [0, 1]) assert.equal(joinSecondCoefficient(n, join), n * (3 - n) / 2);
}

// The parity proof simplifies a Laurent polynomial in p=exp(z), with z an
// independent formal symbol. All coefficients are small exactly representable dyadic rationals.
function term(coefficient, zDegree = 0, pDegree = 0) {
  return new Map(coefficient ? [[zDegree + "," + pDegree, coefficient]] : []);
}

function sum(...polynomials) {
  const result = new Map();
  for (const polynomial of polynomials) {
    for (const [key, coefficient] of polynomial) {
      result.set(key, (result.get(key) ?? 0) + coefficient);
    }
  }
  return new Map([...result].filter(([, value]) => value !== 0));
}

function multiply(...polynomials) {
  let result = term(1);
  for (const polynomial of polynomials) {
    const next = new Map();
    for (const [key, value] of result) {
      const [zDegree, pDegree] = key.split(",").map(Number);
      for (const [otherKey, otherValue] of polynomial) {
        const [otherZDegree, otherPDegree] = otherKey.split(",").map(Number);
        const productKey = (zDegree + otherZDegree) + "," + (pDegree + otherPDegree);
        next.set(productKey, (next.get(productKey) ?? 0) + value * otherValue);
      }
    }
    result = new Map([...next].filter(([, value]) => value !== 0));
  }
  return result;
}

const scale = (coefficient, polynomial) => multiply(term(coefficient), polynomial);

function euler(polynomial) {
  const derivativeTerms = [];
  for (const [key, value] of polynomial) {
    const [zDegree, pDegree] = key.split(",").map(Number);
    derivativeTerms.push(term(zDegree * value, zDegree, pDegree));
    derivativeTerms.push(term(pDegree * value, zDegree + 1, pDegree));
  }
  return sum(...derivativeTerms);
}

const totalWidth = polynomial => scale(1 / 2, sum(euler(euler(polynomial)), scale(-3, euler(polynomial))));
const p = term(1, 0, 1);
const inverseP = term(1, 0, -1);
const inverseP2 = term(1, 0, -2);
const z = term(1, 1);
const one = term(1);
const z2 = term(1, 2);
const z4 = term(1, 4);
const y = sum(p, term(-1), scale(-1, z), scale(-1 / 2, z2));
const atomEulerPhi = sum(p, term(-1), scale(1 / 2, z2));
const marks1 = sum(multiply(p, sum(one, scale(-1, z), scale(1 / 2, z2))), term(-1));
const marks2 = sum(marks1, scale(1 / 4, multiply(p, z4)));

const f1y = scale(-1, z);
const f1yy = scale(-1, inverseP);
const kf1y = sum(scale(-1, z), scale(-1, multiply(atomEulerPhi, inverseP)));
const kf1yy = sum(scale(-2, inverseP), multiply(atomEulerPhi, inverseP2));
const bf1y = sum(scale(-1, z), scale(-1, multiply(y, inverseP)));
const f2y = sum(z2, z, scale(-2, multiply(atomEulerPhi, inverseP)));
const f2yy = sum(multiply(sum(scale(2, z), term(-1)), inverseP),
  scale(2, multiply(atomEulerPhi, inverseP2)));

const mark1 = derivative => multiply(marks1, derivative);
const mark2 = (derivative, secondDerivative) => sum(
  multiply(marks2, derivative), multiply(marks1, marks1, secondDerivative)
);

const firstMoment1 = mark1(f1y);
const firstMoment2 = mark2(f1y, f1yy);
const secondMoment1 = mark1(f2y);
const secondMoment2 = mark2(f2y, f2yy);
const adjustedFirstMoment1 = mark1(kf1y);
const adjustedFirstMoment2 = mark2(kf1y, kf1yy);
const blockFirstMoment1 = mark1(bf1y);

const alphaSum = scale(1 / 4, sum(secondMoment2, scale(2, totalWidth(secondMoment1)), secondMoment1));
const gammaSum = sum(
  scale(1 / 2, euler(firstMoment2)), scale(-3 / 4, firstMoment2),
  scale(-1 / 2, adjustedFirstMoment2), blockFirstMoment1,
  scale(-1 / 2, euler(firstMoment1)), scale(-3 / 4, firstMoment1),
  scale(1 / 2, adjustedFirstMoment1),
  totalWidth(sum(scale(3 / 2, firstMoment1), scale(-1, adjustedFirstMoment1)))
);
const widthChoose2 = scale(1 / 2, sum(totalWidth(totalWidth(p)), scale(-1, totalWidth(p))));
const constant = scale(1 / 2, sum(euler(euler(widthChoose2)),
  scale(-5, euler(widthChoose2)), scale(6, widthChoose2)));
const secondCoefficientEgf = sum(constant, scale(-1, alphaSum), scale(-1, gammaSum));
const expectedEgf = sum(scale(1 / 2, p), scale(1 / 2, inverseP), term(-1), z, scale(-1 / 2, z2));
assert.deepEqual([...secondCoefficientEgf].sort(), [...expectedEgf].sort());

console.log("Verified the join coefficient calculations and the formal complete-graph parity EGF.");
