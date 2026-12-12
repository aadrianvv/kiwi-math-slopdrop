// Verification-campaign replay for Wave 12.2 (independent of the Lean files).
// Counts f_n = #{pi in S_n : theta^2(pi) = pi} and lists the direct-sum
// indecomposable ones, where theta writes each cycle starting at its largest
// entry, orders cycles by increasing largest entry, and erases parentheses
// (Archer-Laudone). Exhaustive DFS over one-line words a_1..a_n, pruned by the
// necessary condition  a_i = n, i < n  =>  a_{i+1} = i  (last letter of theta(a)
// is a^{-1}(n); in a = theta(b) the letter after n is b(n)). Every surviving word
// is tested for theta^2(a) = a directly, so the pruning only skips non-solutions.
// Usage: ./count_theta2_fixed N   (prints indecomposable solutions for N >= 10)
#include <cstdio>
#include <cstdlib>
static int n, a[32]; static bool used[32]; static long long tot = 0, irr = 0;
static void theta(const int* p, int* q) {          // 0-based one-line p -> q
  int k = 0;
  for (int i = 0; i < n; i++) {                     // i is a cycle maximum?
    int x = p[i]; bool ok = true;
    while (x != i) { if (x > i) { ok = false; break; } x = p[x]; }
    if (!ok) continue;
    q[k++] = i; x = p[i]; while (x != i) { q[k++] = x; x = p[x]; }
  }
}
static void check() {
  int p[32], q[32], r[32];
  for (int i = 0; i < n; i++) p[i] = a[i + 1] - 1;
  theta(p, q); theta(q, r);
  for (int i = 0; i < n; i++) if (r[i] != p[i]) return;
  tot++;
  int mx = 0;                                       // proper prefix on {1..i}?
  for (int i = 1; i < n; i++) { if (a[i] > mx) mx = a[i]; if (mx == i) return; }
  irr++;
  if (n >= 10) { for (int i = 1; i <= n; i++) printf("%d ", a[i]); printf("\n"); }
}
static void dfs(int pos) {
  if (pos > n) { check(); return; }
  if (pos > 1 && a[pos - 1] == n) {
    int v = pos - 1; if (used[v]) return;
    used[v] = true; a[pos] = v; dfs(pos + 1); used[v] = false; return;
  }
  for (int v = 1; v <= n; v++) if (!used[v]) {
    used[v] = true; a[pos] = v; dfs(pos + 1); used[v] = false;
  }
}
int main(int argc, char** argv) {
  n = atoi(argv[1]); dfs(1);
  printf("n=%d f=%lld indecomposable=%lld\n", n, tot, irr);
}
