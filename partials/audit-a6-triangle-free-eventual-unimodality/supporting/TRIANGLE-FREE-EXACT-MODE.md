# The eventual exact mode for labelled triangle-free graphs

**Substantial partial to [MO435881 (2022)](https://mathoverflow.net/questions/435881/number-of-triangle-free-graphs-with-prescribed-number-of-edges).**
Write f(n,m) for the labelled count by edges. For all sufficiently
large n, the unique global maximizer is floor(n²/8). Moreover, within
distance n log n of this index the coefficients strictly increase
before it and strictly decrease after it. This locates the global
mode exactly, but does not establish unimodality far from it.

Let M=floor(n²/4), c_m=binom(M,m), and define the ordered bicolored count
U_m=Σ_a binom(n,a) binom(a(n−a),m). An unordered bipartition
has two orientations (including the empty/nonempty partition,
as n>0). Let H=2^{M+n}. We first justify the uniform absolute estimate

```math
f(n,m) = U_m/2 + O(H \exp(-c n^{5/8})) \qquad (1)
```

for some fixed c>0.

### 1. Quantitative comparison with bicolored graphs

For nonbipartite triangle-free graphs, use the actual bounds in
[Erdős–Kleitman–Rothschild, 1976, Lemmas 1–8 and the proof of Theorem 2](https://www.renyi.hu/~p_erdos/1976-03.pdf),
rather than just the qualitative statement of Theorem 2.
In their notation, T_j=O(S_j) by that theorem, and Lemma 7 gives
S_j≤2^(j²/4+j), so T_j=O(2^(j²/4+j)). Lemma 8 covers the nonbipartite
class by the six exceptional families. For A and B the removal of one
vertex costs at most 2^(m/4) and 2^(m/2−m^(5/8)/4), respectively,
relative to T_m on m remaining vertices, for n=m+1.
For C the loss relative to T_(m−floor(sqrt(m))) is at most
2^(m^(3/2)/2−m^(9/8)/4): the difference of the quadratic exponents
between sizes m+1 and m−floor(sqrt(m)) is m^(3/2)/2+O(m).
For D and F the bounds relative to T_(m−1) are 2^((1−c_1)m)
for an absolute c_1>0, and for E the bound relative to T_(m−3)
is 2^((2−c_2)m) for absolute c_2>0 (the proof uses log₂(3)<2 to
save a linear term). Substitution into the bound on T_j yields the
claimed O(H exp(−c n^(5/8))) bound on the total nonbipartite count,
and therefore on each individual coefficient. The use of a
total-count estimate rather than a fixed-edge relative error is
deliberate; the total-count bound suffices near the peak.

The difference between U_m/2 and the bipartite graph count is
bounded by the total bicolored count of disconnected graphs: a
connected bipartite graph has a unique unordered bipartition.
For unbalanced cuts a<n/3 or n−a<n/3, the capacity a(n−a)
is at most 2n²/9; their total overcount is at most
2^n 2^(2n²/9). For any remaining cut with part sizes a,b, an
isolated union of components of size s≤n/2, with x and y vertices
on the two sides, forbids xb+ya−2xy ≥ ns/12 available edges.
Indeed xb+ya≥ns/3 and 2xy≤s²/2≤ns/4. The union bound over the
component vertex set costs Σ_(s=1)^floor(n/2) binom(n,s)2^(−ns/12),
which is exp(−Ω(n)). This proves (1).

### 2. First differences near the peak

Give each a weight proportional to binom(n,a) binom(a(n−a),m)
and write E_m d for the weighted mean of d=M−a(n−a). The exact
difference identity for U is

```math
U_{m+1}-U_m = (U_m/(m+1))(M-2m-1-E_m d). \qquad (2)
```

Terms whose capacity is below m have zero weight and zero first
difference; for the others this is the consecutive-binomial identity.

Throughout |m−M/2|≤2n log n, uniformly over m, E_m d tends to
one of two constants (depending on parity of n). For even n, a=n/2+j
gives d=j² and the limiting weights are 2^(−j²) for j∈Z. For odd n,
a=floor(n/2)−j and the opposite cut give d=j(j+1), j≥0
with the same multiplicity two, and limiting weights 2^(−j(j+1)).
To prove this, divide the weights by
binom(n,floor(n/2)) binom(M,m). For fixed j the first binomial ratio
tends to 1 and the second tends to 2^(−d) uniformly:
it is the product over 0≤i<d of (M−m−i)/(M−i), or zero
if M−d<m. For all j the first ratio is at most one and the
second at most (1−m/M)^d ≤(3/5)^d for large n. This domination
applies both to total weight and to the first moment with factor d.
Thus the uniform convergence follows by truncating the j sum.

Both limiting means lie strictly between zero and one. For even n,
subtracting the denominator from the numerator gives
−1+2Σ_(j≥2) (j²−1)2^(−j²), which is negative: the first term
of the positive sum after the factor two is 3/8, and successive
terms have ratio ≤1/12 (indeed (j²+2j)/(j²−1)≤8/3 and 2^(2j+1)≥32).
For odd n, the difference is
−1+Σ_(j≥1)(j(j+1)−1)2^(−j(j+1)); the first term is 1/4
and the successive ratio is ≤5/16 (at j=1 equality; for j≥2
the fraction of successive quadratic factors is at most 11/5 and
the geometric factor at most 1/64). Consequently there is an
absolute η>0 such that η≤E_m d≤1−η uniformly in the window.

If M is even, the smallest value of M−2m−1 before m=M/2 is 1;
at and above m=M/2 it is negative. If M is odd, at m=floor(M/2)
it is zero; below it is at least 2, above it negative. Hence (2)
gives the claimed strict increase/decrease for U, with absolute
first difference at least ηU_m/(m+1). The balanced-cut term and
the central binomial estimates give U_m ≥ H exp(−O(log² n))
uniformly in this window. For instance, start with
binom(M,floor(M/2)) ≥ 2^M/(M+1) and multiply consecutive ratios
over O(n log n) terms; the log of the ratio is
−O((|m−M/2|+1)²/M). The second factor from the number of cuts
is at least 2^n/(n+1). Thus the first differences are far greater
than the uniform error in (1). The signs transfer to f.

### 3. No competing maximum outside this window

For |m−M/2|>n log n, split the cut sizes according to d.
If d>n log n/2, their entire capacity counts contribute at most
H 2^(−n log n/2). Otherwise |m−(M−d)/2|≥(3/4)n log n.
For a binomial of M−d independent fair trials the corresponding
coefficient is at most 2^(M−d) exp(−Ω(log² n)) by the
binomial tail bound. Sum over cuts and use (1). The resulting
f(n,m) is o(H/n²), uniformly over all m outside the window.
The balanced-cut term at floor(M/2), using the central binomial
estimate for the two factors, is Ω(H/n^(3/2)); (1) transfers
this lower bound. Thus the global maximizer is the unique central
one. Finally floor(M/2)=floor(n²/8).

## Prior work and limitations

EKR and fixed-edge bipartiteness are not new. The theta-weighted
imbalance already occurs in total graph enumeration, e.g.
[MO118686](https://mathoverflow.net/questions/118686/counting-triangle-free-graphs).
The new scoped conclusion is the exact integer global maximizer
for all large n, and strict first differences across its full
central window. The [Left to Solve catalogue entry](https://lefttosolve.com/p/mo-435881)
leaves full unimodality open and its public reduction removes
extremal sparse and dense tails, not this central analysis. Targeted
searches did not locate the exact mode theorem; no priority
certification. Low or intermediate-density local reversals away
from the central maximum are not ruled out.
