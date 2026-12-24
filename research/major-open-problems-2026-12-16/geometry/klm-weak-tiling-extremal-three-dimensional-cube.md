# An explicit nonproper extreme weak tiling of the three-dimensional cube

**Theorem.** For the unit cube \(K=[0,1]^3\), there is an extreme point of
\[
             W(K)=\{\nu\ge0\text{ locally finite}:1_K*\nu=1_{K^c}\text{ a.e.}\}
\]
which is not a proper tiling measure. Its atoms all have mass \(1\) or \(1/2\). Once the origin atom is restored, the full measure is \(2\mathbf Z^3\)-periodic. The same construction extends to every higher dimension.

This answers [Kolountzakis–Lev–Matolcsi, *Spectral sets and weak tiling*, Problem 7.3](https://arxiv.org/pdf/2209.04540v3#page=18) ([published copy, §7.3](https://eigen-space.org/ps/klm-phone.pdf#page=23)) negatively for a convex body. This is their 2022 preprint/2023 paper's extremality question, distinct from [the 2025 question about unions of intervals](https://arxiv.org/pdf/2506.23631#page=15), for which [Kitamura](https://github.com/KitaKen1/weak-tiling-counterexample/tree/5bf93234cc51f02fd7681407d77dcebde592f3ac) has a different construction. The old multiple-cube-tiling results of [Szabó (1982)](https://doi.org/10.1007/BF02189600) and [Gordon (2000)](https://doi.org/10.1016/S0898-1221(00)00107-3) concern the absence of face-sharing for multiple tilings, not extreme complement measures. Here a directly verified anchored pattern has a lifted odd cycle that pins the weights. The support restriction of the [weak Keller theorem (2026), Theorem 1.2](https://arxiv.org/pdf/2609.34852#page=3) is satisfied and does not settle extremality.

We restore the origin atom and use full positive measures \(\mu=\delta_0+\nu\) with \(1_K*\mu=1\) a.e. Conversely a positive full measure with atom one at zero corresponds to a member of \(W(K)\) by subtracting that atom. Open and closed versions of the cube give the same equations a.e.

## The anchored pattern
On the integer lattice, assign doubled weights modulo four:
\[
\begin{array}{c|l}
 \text{doubled weight} & \text{residues in }(\mathbf Z/4)^3\\ \hline
 2 & 000\\
 1 & 002,021,023,032,112,120,201,203,210,222,231,233,312,320\\
 0 & \text{all others}.
\end{array}                                                    \tag{1}
\]
Let \(w(v)\) be the displayed doubled weight of \(v\bmod4\) and place mass \(w(v)/2\) at \(v/2\) in \(\mathbf R^3\). Call the full measure \(\mu_*\). For the unit cube \(K=[0,1]^3\), on the interior of the elementary cell with lower corner \(h/2\), \(h\in\mathbf Z^3\), the doubled total covering weight is
\[
       \sum_{\epsilon\in\{0,1\}^3} w(h-\epsilon)=2.             \tag{2}
\]
The verifier below checks all 64 cases. The half-grid boundary is null, so \(1_K*\mu_*=1\) a.e. and \(\nu_*=\mu_*-\delta_0\in W(K)\).

A doubled-weight-two location is the only supported cube on each elementary cell it covers, by (2). Thus every full weak tiling supported on the locations in (1) must put mass one there. For the half-mass sites, join two lifted integer locations when they differ and their coordinate differences are all at most one in absolute value. They then correspond to unit cubes with positive-volume overlap. By (2) exactly these two supported candidates cover almost every point of the overlap, so their weights \(a_u,a_v\) in any full measure on the same support obey \(a_u+a_v=1\), including the possibility of zero weights. There is a genuine odd cycle in the **lift**:
\[
  (2,1,0),\, (2,0,-1),\, (1,1,-2),\, (0,2,-1),\,
               (1,2,0),\, (2,1,0).
 \tag{3}
\]
Its residues are \(210,203,112,023,120,210\). The quotient overlap graph on all fourteen half-site residues is connected; we check it below. Any lifted half-site location can lift a quotient path to residue \(210\), ending at a \(4\mathbf Z^3\)-translate of the first vertex in (3). The translated odd cycle forces weight \(1/2\) there, and the same edge equations propagate it back along the path. This shows that the **only** full weak tiling on the displayed support is \(\mu_*\).

Now if \(\nu_*=\lambda\nu_1+(1-\lambda)\nu_2\) with \(0<\lambda<1\) and \(\nu_i\in W(K)\), positivity makes each \(\nu_i\) supported on the closed discrete support of \(\nu_*\). Restoring the origin atom and using the uniqueness just proved gives \(\nu_i=\nu_*\). Thus \(\nu_*\) is extreme in the full convex set, not just among periodic or half-grid measures. It is not proper, since it has half atoms. In dimension \(3+r\), use \(\mu_*\otimes\delta_{\mathbf Z^r}\) and remove its origin atom. Each integer slab in the last \(r\) coordinates has an independent copy of the same three-dimensional identities and pins all weights, so the very same support/uniqueness argument proves extremality there.

### Exact finite verifier

~~~python
from itertools import product

as_point = lambda w: tuple(map(int, w))
R = set(map(as_point, (
    "002 021 023 032 112 120 201 203 210 222 231 233 312 320"
).split()))
origin = (0, 0, 0)
res = lambda a: tuple(x % 4 for x in a)
def weight(a):
    s = res(a)
    return 2 if s == origin else int(s in R)

assert len(R) == 14 and origin not in R
for h in product(range(4), repeat=3):
    assert sum(weight(tuple(x-y for x, y in zip(h, e)))
               for e in product(range(2), repeat=3)) == 2

cycle = [(2,1,0), (2,0,-1), (1,1,-2), (0,2,-1), (1,2,0)]
assert len(set(cycle)) == len(cycle) and len(cycle) % 2 == 1
assert all(res(v) in R for v in cycle)
assert all(max(abs(x-y) for x, y in zip(u, v)) == 1
           for u, v in zip(cycle, cycle[1:] + cycle[:1]))
reach = {res(cycle[0])}
while True:
    adjacent = {res(tuple(x+y for x, y in zip(u, v)))
                for u in reach for v in product(range(-1,2), repeat=3)}
    nxt = reach | (adjacent & R)
    if reach == nxt:
        break
    reach = nxt
assert reach == R
~~~


