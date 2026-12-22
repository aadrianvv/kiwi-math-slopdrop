// Exact verifier (integers only) for the six-element certificate.  See PROOF.md.
//   g++ -O2 -o verify verify.cpp && xz -dc certificate.txt.xz | ./verify
// 1. Enumerates all convex geometries on {0,...,5} up to isomorphism.
// 2. For the k-th geometry (canonical masks in increasing order) reads line k: 25 integers,
//    the coefficients (1,cos,sin,cos2,sin2) of f_1,...,f_5; f_0 = 0.
// 3. Checks conditions (a) and (b) of PROOF.md exactly.
// A family of subsets is a 64-bit mask: bit A is set iff the subset A (itself a 6-bit mask) is closed.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <set>
#include <vector>
using namespace std;
typedef uint64_t u; typedef __int128 I;
const int n = 6;
static inline bool has(u F, int A) { return F >> A & 1; }

bool isGeometry(u F) {
  if (!has(F, 0) || !has(F, 63)) return false;
  for (int A = 0; A < 64; A++) if (has(F, A)) {
    if (A != 63) { bool ok = false; for (int i = 0; i < n; i++) if (!(A >> i & 1) && has(F, A | 1 << i)) ok = true; if (!ok) return false; }
    for (int B = A + 1; B < 64; B++) if (has(F, B) && !has(F, A & B)) return false;
  }
  return true;
}
vector<array<uint8_t, 64>> perms;            // action of the 720 permutations on subsets
u canon(u F) {
  int m[64], c = 0; for (int A = 0; A < 64; A++) if (has(F, A)) m[c++] = A;
  u best = ~0ull;
  for (auto& p : perms) { u G = 0; for (int k = 0; k < c; k++) G |= 1ull << p[m[k]]; best = min(best, G); }
  return best;
}
struct Bz { I b[5]; };
// f = c0 + c1 cos + c2 sin + c3 cos2 + c4 sin2 on the half circle cos = s(1-t^2)/(1+t^2), sin = 2st/(1+t^2),
// t in [-1,1], s = 1 or -1.  Returns 12 * (Bernstein coefficients on [-1,1] of (1+t^2)^2 f).
Bz bernstein(const long* c, int s) {
  long a = s * c[1], b = s * c[2];
  long p[5] = {c[0] + a + c[3], 2 * b + 4 * c[4], 2 * c[0] - 6 * c[3], 2 * b - 4 * c[4], c[0] - a + c[3]};
  static const long C[5][5] = {{1}, {1, 1}, {1, 2, 1}, {1, 3, 3, 1}, {1, 4, 6, 4, 1}};
  long q[5] = {0};                            // substitute t = 2w - 1
  for (int k = 0; k < 5; k++) for (int j = 0; j <= k; j++) q[j] += p[k] * C[k][j] * (1L << j) * ((k - j) % 2 ? -1 : 1);
  static const long inv[5] = {12, 3, 2, 3, 12};  // 12 / C(4,j)
  Bz z; for (int i = 0; i < 5; i++) { z.b[i] = 0; for (int j = 0; j <= i; j++) z.b[i] += (I)C[i][j] * inv[j] * q[j]; }
  return z;
}
// true implies: at every point of the interval at least one polynomial of the list is positive
bool covered(const vector<Bz>& z, int depth) {
  for (auto& q : z) if (all_of(q.b, q.b + 5, [](I x) { return x > 0; })) return true;
  if (!depth) return false;
  vector<Bz> L(z.size()), R(z.size());
  for (size_t i = 0; i < z.size(); i++) {     // de Casteljau at the midpoint, both halves times 16
    I a[5]; copy(z[i].b, z[i].b + 5, a);
    for (int k = 0; k < 5; k++) { L[i].b[k] = a[0] * (1 << (4 - k)); R[i].b[4 - k] = a[4 - k] * (1 << (4 - k)); for (int j = 0; j + k < 4; j++) a[j] += a[j + 1]; }
  }
  return covered(L, depth - 1) && covered(R, depth - 1);
}
// f at t = a/64 (same parametrisation) times (64^2+a^2)^2
long value(const long* c, int s, long a) {
  long d = 4096 + a * a, x = s * (4096 - a * a), y = s * 128 * a;
  return c[0] * d * d + c[1] * x * d + c[2] * y * d + c[3] * (x * x - y * y) + 2 * c[4] * x * y;
}
bool check(u F, const long X[6][5]) {
  int cl[64]; for (int A = 0; A < 64; A++) { cl[A] = 63; for (int C = 0; C < 64; C++) if (has(F, C) && !(A & ~C)) cl[A] &= C; }
  static long v[258][6];
  for (int s = 0; s < 2; s++) for (int a = -64; a <= 64; a++) for (int i = 0; i < n; i++) v[s * 129 + a + 64][i] = value(X[i], s ? -1 : 1, a);
  // (b) every closed C with exactly one closed one-point extension is a strict lower set in some direction
  for (int C = 0; C < 63; C++) if (has(F, C)) {
    int up = 0; for (int i = 0; i < n; i++) up += !(C >> i & 1) && has(F, C | 1 << i);
    if (up != 1) continue;
    bool ok = false;
    for (int g = 0; g < 258 && !ok; g++) { ok = true; for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) if ((C >> i & 1) && !(C >> j & 1) && v[g][i] >= v[g][j]) ok = false; }
    if (!ok) return false;
  }
  // (a) for x in cl(A)\A, A inclusion-minimal: max_{i in A} f_i > f_x on the whole circle
  for (int x = 0; x < n; x++) for (int A = 0; A < 64; A++) if (!(A >> x & 1) && (cl[A] >> x & 1)) {
    bool minimal = true; for (int i = 0; i < n; i++) if ((A >> i & 1) && (cl[A ^ 1 << i] >> x & 1)) minimal = false;
    if (!minimal) continue;
    for (int s = -1; s <= 1; s += 2) {
      vector<Bz> z; for (int i = 0; i < n; i++) if (A >> i & 1) { long d[5]; for (int k = 0; k < 5; k++) d[k] = X[i][k] - X[x][k]; z.push_back(bernstein(d, s)); }
      if (!covered(z, 14)) return false;
    }
  }
  return true;
}
int main() {
  array<int, 6> p; iota(p.begin(), p.end(), 0);
  do { array<uint8_t, 64> q; for (int A = 0; A < 64; A++) { q[A] = 0; for (int i = 0; i < n; i++) if (A >> i & 1) q[A] |= 1 << p[i]; } perms.push_back(q); } while (next_permutation(p.begin(), p.end()));
  set<u> all, level{~0ull};
  while (!level.empty()) {
    all.insert(level.begin(), level.end()); set<u> next;
    for (u F : level) for (int A = 1; A < 63; A++) if (has(F, A) && isGeometry(F & ~(1ull << A))) next.insert(canon(F & ~(1ull << A)));
    level.swap(next);
  }
  printf("convex geometries on 6 points up to isomorphism: %zu\n", all.size());
  long good = 0, bad = 0, big = 0;
  for (u F : all) {
    long X[6][5] = {{0}}; bool read = true;
    for (int i = 1; i < 6; i++) for (int k = 0; k < 5; k++) { read = read && scanf("%ld", &X[i][k]) == 1; if (labs(X[i][k]) > 32767) read = false; big = max(big, labs(X[i][k])); }
    if (!read) { printf("certificate missing or out of range\n"); return 1; }
    if (check(F, X)) good++; else { bad++; if (bad < 10) printf("FAILED %llu\n", (unsigned long long)F); }
  }
  long extra; if (scanf("%ld", &extra) == 1) { printf("trailing data\n"); return 1; }
  printf("largest coefficient %ld\nverified %ld, failed %ld\n%s\n", big, good, bad, bad ? "NOT VERIFIED" : "ALL VERIFIED");
  return bad != 0;
}
