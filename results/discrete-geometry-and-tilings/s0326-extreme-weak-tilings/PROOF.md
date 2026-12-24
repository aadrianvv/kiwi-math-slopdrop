# Fractional extreme weak tilings start in dimension three

**Theorem.** For convex bodies, the least dimension in which an extreme weak tiling of the complement can fail to be a proper tiling is **three**. In dimension three the unit cube has an explicit nonproper extreme measure with atom weights \(1\) and \(1/2\), periodic after the origin atom is restored. The same holds for a cube in every higher dimension. In dimensions one and two every extreme weak tiling measure of a convex body is proper.

This answers [Kolountzakis–Lev–Matolcsi, *Spectral sets and weak tiling*, Problem 7.3](https://arxiv.org/pdf/2209.04540v3#page=18) ([published copy, §7.3](https://eigen-space.org/ps/klm-phone.pdf#page=23)) negatively and determines the first possible dimension. Their exact question concerns the extreme points of
\[
             W(K)=\{\nu\ge0\text{ locally finite}:1_K*\nu=1_{K^c}\text{ a.e.}\}
\]
for a convex body \(K\). We distinguish it from [the 2025 question about unions of intervals](https://arxiv.org/pdf/2506.23631#page=15), for which [Kitamura](https://github.com/KitaKen1/weak-tiling-counterexample/tree/5bf93234cc51f02fd7681407d77dcebde592f3ac) has a different construction. The old multiple-cube-tiling results of [Szabó (1982)](https://doi.org/10.1007/BF02189600) and [Gordon (2000)](https://doi.org/10.1016/S0898-1221(00)00107-3) concern the absence of face-sharing for multiple tilings, not extreme complement measures. The planar proof below credits the 2026 weak Keller support theorem and the earlier Lev–Matolcsi six-belt lemma explicitly. The square decomposition and the anchored odd-cycle example are the new arguments.

Throughout we restore the unit origin atom and use full measures \(\mu=\delta_0+\nu\) with \(1_K*\mu=1\) almost everywhere. Positivity implies \(\mu(\{v\})\le1\) everywhere, since a larger atom covers a positive-volume translate of \(K\) with weight greater than one. In particular \(\nu(\{0\})=0\). Conversely a positive full measure with atom of mass one at zero corresponds to a member of \(W(K)\), by subtracting that atom; this is an affine bijection. Open and closed versions of the polytopes below give the same equations a.e.

## 1. A three-dimensional anchored pattern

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

## 2. Intervals and the planar hexagon

For an interval, the restored weak tiling measure is the standard lattice by [KLM (2025), Theorem 3.9](https://arxiv.org/pdf/2506.23631#page=13). Directly, the distributional derivative of \(1_{(0,\ell)}*\mu=1\) gives \(\mu=\tau_\ell\mu\) (translation of measures), and the anchored atoms at \(\ell\mathbf Z\) already saturate the tiling identity.

For a planar convex body, [KLM (2023), Theorem 1.4](https://arxiv.org/pdf/2209.04540v3#page=3) makes it a proper translative tile as soon as its weak tiling set is nonempty. By the classical planar parallelohedron classification it is a parallelogram or centrally symmetric hexagon. We can work up to any invertible affine change of the body: the measure is pushed along the linear part on translation vectors, and translation of the body does not change the full convolution equation.

For a centrally symmetric hexagon centered at zero, \(\tau_F\) denotes twice the midpoint of edge \(F\), the translation carrying the opposite edge to \(F\). Apply [Lev–Matolcsi, Lemma 6.4 and its definitions (6.2)](https://arxiv.org/pdf/1904.12262#page=24) to the weak measure \(\nu\) at any vertex subfacet \(J\). Its belt consists of the six edges. Since \(J-J=\{0\}\), the two restricted measures in that lemma are the atoms at the two \(\tau_F\)'s for the incident edges, shifted back to zero. The inequality for the indicator convolution on \(J\) is exactly \(\nu(\{\tau_F\})\ge1\) for each of those two edges (the zero-dimensional volume measure counts this point). Hence all six translations have unit mass. This is a direct consequence of that earlier lemma, not a new local hexagon rigidity lemma.

If the restored measure \(\mu\) has any unit atom at \(t\), translating \(t\) to zero gives another full measure to which the same argument applies, so all \(t+\tau_F\) have unit mass. The \(\tau_F\)'s generate the canonical face-to-face tiling lattice \(\Lambda\): in the classical lattice tiling they are precisely the facet-neighbor steps, and the facet adjacency graph connects every tile to the initial one (use a generic segment avoiding vertices). By induction all of \(\Lambda\) has unit mass in \(\mu\). This lattice already tiles; the positive difference \(\mu-\delta_\Lambda\) cannot convolve with \(1_K\) to zero unless it vanishes, by Tonelli. So the hexagon has just this one weak measure after anchoring.

## 3. Every square weak tiling is a barycenter of proper tilings

It remains to consider \(K=[0,1]^2\), sufficient by affine invariance for all parallelograms. Let \(\mu=\nu+\delta_0\). The weak Keller theorem [Chen–Fan–Kolountzakis–Lai, Theorem 1.2](https://arxiv.org/pdf/2609.34852#page=3) says that the support of \(\nu\) is contained in the union of the horizontal and vertical lines with a **nonzero integer** height or abscissa. Decompose \(\mu\) into the masses \(w_{ij}=\mu\{(i,j)\}\) on the integer grid, the measures \(\alpha_i\) on the noninteger part of line \(x=i\) (use \(y\) as coordinate), and the measures \(\beta_j\) on the noninteger part of \(y=j\) (use \(x\)). These three types are disjoint, and the support restriction gives \(\alpha_0=\beta_0=0\).

For almost every \((x,y)\in(i,i+1)\times(j,j+1)\), the convolution equation becomes
\[
   \alpha_i((y-1,y))+\beta_j((x-1,x))+w_{ij}=1.               \tag{4}
\]
No other integer column or row can contribute in this cell. A sum of a function of \(y\) and a function of \(x\) constant a.e. on an open rectangle makes each summand constant a.e. on its corresponding interval by Fubini. Thus for each \(i\), \(1_{(0,1)}*\alpha_i\) is constant a.e. on every unit interval with integer endpoints. Its distributional derivative \(\alpha_i-\tau_1\alpha_i\) is then supported on the integers, and has no integer atoms since neither term does. It is zero. Hence \(\alpha_i\) is 1-periodic; likewise \(\beta_j\) is 1-periodic. With
\[
                    a_i=\alpha_i([0,1)),\quad b_j=\beta_j([0,1)),
\]
equation (4) gives \(w_{ij}=1-a_i-b_j\), \(a_0=b_0=0\). The nonnegative numbers
\(a=\sup_i a_i\), \(b=\sup_j b_j\) satisfy \(a+b\le1\).

Write \(\mu\) as the expectation of the following random **proper** full tiling measure, always including the origin:
* With probability \(a>0\), choose a vertical-column grid. For each integer \(i\), put one copy at every lower corner \((i,k+r_i)\), \(k\in\mathbf Z\), where \(r_i\in[0,1)\) has distribution
  \(\alpha_i|_{[0,1)}/a+(1-a_i/a)\delta_0\). The shifts can be chosen independently; \(r_0=0\) a.s.
* With probability \(b>0\), use the horizontal analogue with law \(\beta_j|_{[0,1)}/b+(1-b_j/b)\delta_0\).
* With probability \(1-a-b\), take the ordinary lattice.

Periodicity of the off-grid line measures gives exactly those expectations, and the grid expectation is \((a-a_i)+(b-b_j)+(1-a-b)=w_{ij}\), omitting zero-probability cases. In particular this represents every weak tiling as a barycenter of proper ones. If the random measure is not almost surely constant, a compactly supported continuous test function from a countable separating family has nonconstant integral, and conditioning below and above a suitable threshold gives two distinct expectations of full weak tilings. Positivity and local finiteness of both averages follow from the locally uniform mass bound for proper cube tilings, and the convolution identity follows from Tonelli. The origin remains anchored in both. Such a measure cannot be extreme. If the random measure is almost surely constant, its expectation is proper. This proves the claimed dimension threshold. \(\square\)
