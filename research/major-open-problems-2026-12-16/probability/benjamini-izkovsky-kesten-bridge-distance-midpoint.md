# A bipartite abelian Cayley graph where a random walk bridge is farther at its midpoint

Research draft, 17 December 2026. Independent proof and exact certificate checks passed; external review pending.

**Theorem.** On a fixed infinite connected locally finite simple bipartite Cayley graph of an abelian group, there is an even bridge length \(2k\) with \(k\) even at which the graph distance of the bridge midpoint is not stochastically dominated by that of the unrestricted walk. In fact the graph below with \(m=10{,}000\) and \(k=32\) has
\[
 \mathbb P(d(S_k,e)\le2\mid S_{2k}=e)
       <\mathbb P(d(S_k,e)\le2).
 \tag{1}
\]
This is a parity-safe counterexample to the stochastic-domination question in Open problem 4 of [Benjamini–Izkovsky–Kesten, *On the range of the simple random walk bridge on groups*, EJP 12 (2007), 591–612](https://www.kurims.kyoto-u.ac.jp/EMIS/journals/EJP-ECP/article/download/408/408-1291-1-PB.pdf#page=7). It does not answer their separate conjecture on the asymptotic order of maximal bridge displacement.

## 1. Graph and ball

Take
\[
 G_m=\mathbb Z_{14}\times\mathbb Z_m\times\mathbb Z\times\mathbb Z_2 ,
\]
with coordinates \((x,y,z,\eta)\). Every generator has last coordinate \(1\). The first three coordinates of the generators are
\[
 \begin{array}{ll}
 (j,h,0), &j\in\{-1,0,1\},\ h\in\mathbb Z_m,\ (j,h)\ne(0,0),\\
 (j,0,0), &j\in\{5,6,7,8,9\}=J,\\
 (0,0,\pm1).&
 \end{array}
 \tag{2}
\]
This is inverse-closed and gives a simple degree-\((3m+6)\) graph. The first three projections generate, and the three generators with those coordinates \((0,1,0),(0,1,0),(0,-2,0)\) sum to \((0,0,0,1)\) in \(G_m\) for \(m\ge3\). Thus the graph is connected, and its parity coordinate makes it bipartite. The walk at even times lies in layer \(\eta=0\).

Write \(D=\mathbb Z_{14}\setminus\{3,11\}\). The points in the radius-two ball in layer \(\eta=0\) are exactly the following, all obtainable by a walk of zero or two steps:
- \(z=0\): every \(y\) if \(x\in D\), and only \(y=0\) at \(x=3,11\).
- \(|z|=1\): every \(y\) at \(x=\pm1\); nonzero \(y\) at \(x=0\); only \(y=0\) at \(x\in J\).
- \(|z|=2\): only \(x=y=0\).
Indeed two generators from the first line give the base residues \([-2,2]\) with all fibers (for \(x=\pm1\) take a nonzero fiber increment on the base-zero generator). One from the first and one from the second give \([4,10]\) with all fibers, by choosing a base increment \(\pm1\) for each such residue. Two from the second give \([-4,4]\) with fiber zero, filling \(x=3,11\) only there. With vertical steps the lists follow immediately from (2).

## 2. A direct explanation of reversal, independent of the certificate

Call the first line of (2) frequent. For a fixed time \(n=2k\ge4\), the probability of any nonfrequent choice is \(O_n(1/m)\). Moreover the probability of a return at \(n\) using any nonfrequent choice is \(O_n(m^{-2})\). To see this, in the presence of at least one frequent step, choose its first occurrence using the step types alone; conditional on the other increments and its base residue, its fiber is uniform either on \(\mathbb Z_m\) or on \(\mathbb Z_m\setminus\{0\}\). The chance it closes the fiber is therefore at most \(1/(m-1)\). The paths with no frequent step have probability \(O_n(m^{-n})\).

Given all steps frequent, their base projections converge as \(m\to\infty\) at these fixed times to the uniform \(-1,0,1\) walk on \(\mathbb Z_{14}\). Conditional on the full base increment list, the probability the fiber returns is \(1/m\) if any base increment is nonzero. If they are all zero, the probability is
\(m^{-1}(1+(m-1)(-1/(m-1))^n)\), by the nontrivial characters of \(\mathbb Z_m\). Thus the probability to return in the full graph is asymptotic to \(p_n(0)/m\), where \(p_j(x)\) is the \(j\)-step probability of the limiting base walk. Conditionally on returning, the base walk converges to that same walk conditioned to return. The unrestricted walk's midpoint fiber-zero exceptions at \(x=3,11\) contribute \(O_k(1/m)\). For the bridge their unconditional probability jointly with return is \(O_n(m^{-2})\): condition on the frequent base sequence, then both independent halves need fiber sum zero, each with probability at most \(1/(m-1)\). The nonfrequent paths are already negligible. We have therefore proved, for fixed even \(k\),
\[
 \lim_{m\to\infty}\mathbb P(d(S_k,e)\le2)=\sum_{x\in D}p_k(x),\qquad
 \lim_{m\to\infty}\mathbb P(d(S_k,e)\le2\mid S_{2k}=e)
    =\frac{\sum_{x\in D}p_k(x)^2}{p_{2k}(0)} .
 \tag{3}
\]

The eigenvalues of the base transition are \(\lambda_i=(1+2\cos(\pi i/7))/3\). The largest modulus strictly below one is \(\lambda_1=\lambda_{13}>0\), and \(\cos(3\pi/7)>0\). Therefore for large \(k\),
\[
 p_k(3)=\tfrac1{14}+\tfrac17\cos(3\pi/7)\lambda_1^k+o(\lambda_1^k),\qquad
 p_{2k}(0)=\tfrac1{14}+O(\lambda_1^{2k}).
\]
Thus \(p_k(3)^2/p_{2k}(0)>p_k(3)\); the same holds at \(11=-3\). The limiting bridge puts *more* mass on the midpoint's two bad base residues than the unrestricted base walk, which is (1) for every sufficiently large fixed even \(k\) and then sufficiently large \(m\). The mechanism is not parity at the observation time, but unequal access to a graph ball along a slow spectral mode.

## 3. Exact finite witness and replay

Let \(a_\ell(x,z)\) count \(\ell\)-step paths with base \(x\), vertical coordinate \(z\), and fiber 0, and \(b_\ell(x,z)\) count those at any fixed nonzero fiber. All nonzero fibers have equal counts by the recursion: put \(T_\ell=a_\ell+(m-1)b_\ell\), and for \(f=a,b\) use
\[
 f_{\ell+1}(x,z)=T_\ell(x-1,z)+T_\ell(x,z)+T_\ell(x+1,z)-f_\ell(x,z)
       +\sum_{j\in J}f_\ell(x-j,z)+f_\ell(x,z-1)+f_\ell(x,z+1).
 \tag{4}
\]
The initialization is \(a_0(0,0)=1\), everything else zero. The \(-f_\ell(x,z)\) removes the forbidden identity in the first line of (2). At the midpoint, symmetry implies that a vertex with walk count \(c\) contributes \(c^2\) to the total number of bridges. Hence the exact probabilities are obtained by summing the counts and their squares, respectively, over the ball at time \(k\). The following certificate uses only integer arithmetic, exploiting the equality of all nonzero fiber counts:

~~~python
from collections import defaultdict

m, k = 10_000, 32
J = range(5, 10)
a, b = {(0, 0): 1}, {}
for ell in range(k):
    T = defaultdict(int)
    for loc, value in a.items():
        T[loc] += value
    for loc, value in b.items():
        T[loc] += (m - 1) * value

    def step(f):
        out = {}
        for x in range(14):
            for z in range(-ell - 1, ell + 2):
                out[x, z] = (
                    T[(x - 1) % 14, z] + T[x, z] + T[(x + 1) % 14, z]
                    - f.get((x, z), 0)
                    + sum(f.get(((x - j) % 14, z), 0) for j in J)
                    + f.get((x, z - 1), 0) + f.get((x, z + 1), 0)
                )
        return out
    a, b = step(a), step(b)

def in_ball(x, z, fiber_zero):
    if z == 0:
        return fiber_zero or x not in (3, 11)
    if abs(z) == 1:
        return x in (1, 13) or ((x in J) if fiber_zero else x == 0)
    return abs(z) == 2 and x == 0 and fiber_zero

walk_ball = walk_all = bridge_ball = bridge_all = 0
for fiber_zero, f, mult in ((True, a, 1), (False, b, m - 1)):
    for (x, z), value in f.items():
        walk_all += mult * value
        bridge_all += mult * value**2
        if in_ball(x, z, fiber_zero):
            walk_ball += mult * value
            bridge_ball += mult * value**2

assert walk_all == (3*m + 6)**k
assert 10**6 * walk_ball // walk_all == 848854
assert 10**6 * bridge_ball // bridge_all == 846510
assert bridge_ball * walk_all < walk_ball * bridge_all
~~~

Thus the unrestricted probability is at least \(0.848854\), while the bridge probability is strictly less than \(0.846511\). The literal question without parity restrictions already fails on an odd cycle at an odd bridge length; that observation does not address the original paper's ambient countably infinite setup or the bipartite, even-midpoint witness here. [Benjamini's later Ramanujan-graph bridge paper](https://arxiv.org/abs/2609.35213) studies changes of maximal displacement on growing finite graphs, not the single-time stochastic order asserted in the 2007 question.