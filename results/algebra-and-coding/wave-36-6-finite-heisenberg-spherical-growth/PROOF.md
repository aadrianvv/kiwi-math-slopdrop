> **ID:** `Wave 36.6` · **Category:** Result on Externally Posed Problem
> **Field:** Algebra and coding · **Source Year:** 2024
> **Target / Source:** [MathOverflow 466094](https://mathoverflow.net/q/466094)
> **Verification Status:** ⚙️ Computational checks bundled ([`checks/finite_heisenberg_growth.py`](checks/finite_heisenberg_growth.py)) · Lean 4 not started
> **Scope & Prior-Work Credit:** Prior open-math-agents Lean proof handles mod 2 finite polynomial; retained scope is the all-modulus/rank theorem.
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.

---

# Finite Heisenberg growth polynomials in every dimension

**Target.** [Evseev, MathOverflow 466094 (2024)](https://mathoverflow.net/questions/466094)
asks for a general expression for the growth polynomials of finite
Heisenberg groups and their higher-dimensional analogues. We give all
coefficients as finite arithmetic sums, both for the symmetric standard
generators and for positive generators only, since the example at
modulus two does not distinguish those conventions. We also obtain the
exact first degree at which the symmetric polynomial differs from its
infinite counterpart. No claim is made about zero locations.

Let H be the set of triples (x,y,z) over Z/m, with x,y vectors of length d,
and multiplication (x,y,z)(u,v,w)=(x+u,y+v,z+w+x·v).
Use the 2d coordinate generators and their inverses in the symmetric
case. For k≥0 define

```math
F(a,b,k) = (a+j)(b+k-j), \\
j = \mathrm{clamp}(\lfloor (b+k-a)/2 \rfloor,0,k).
```

Here a,b≥0; rounding the half integer upward gives the same maximum
when both arguments lie in the allowed range. F is the maximum of
(a+j)(b+k-j) over integers 0≤j≤k.

## Symmetric coefficient formula

For each horizontal residue (u,v), enumerate the horizontal lifts (x,y)
with ||x||₁+||y||₁≤r, and put K=floor((r−||x||₁−||y||₁)/2).
For each lift compute

```math
P = \sum_i |x_i y_i|, \quad S = \sum_i x_i y_i, \\
E = max_i [ F(|x_i|,|y_i|,K) - |x_i y_i| ], \\
W = P + 2E.
```

Its central interval is the inclusive integer interval

```math
J = [(S-W)/2, (S+W)/2].
```

For the residue (u,v), take S₀=u·v with u,v represented in [0,m−1].
Divide the lifts into the two classes (S−S₀)/m modulo 2. In each class
keep only the interval of largest W. Thus the fiber contribution B_r(u,v)
is the cardinality modulo m of the union of **at most two** intervals
(the missing class contributes nothing). It is explicitly arithmetic:
an interval of length at least m contributes all residues; any shorter
interval is represented inside [0,m−1] by an interval or a wrapping
pair. Sort the resulting at most four intervals and take the length of
their union. Write B_r=Σ_{u,v}B_r(u,v) and B_{−1}=0. The polynomial is

```math
\sum_{r=0}^{2d \lfloor m/2 \rfloor+2 \lceil 2 \sqrt{m} \rceil} (B_r-B_{r-1}) t^r.
```

There is no graph exploration or recursion on spheres in the formula.
The r bound follows by first going to a shortest horizontal lift.
Reordering the steps of a closed rectangle of length 2 ceil(2√m)
attains every central displacement from 0 to m by the lemma below,
so this remaining budget suffices for an arbitrary central residue.

### Proof of the central interval

In one coordinate pair, reflect axes if necessary to take endpoint
x,y≥0. Suppose there are x+a right, a left, y+b up, b down steps.
The final center is the sum of horizontal positions at upward steps
minus the sum at downward steps. If the extreme horizontal positions
are min=−u and max=v, total horizontal variation implies
u+v≤x+a: visiting min then max needs at least 2(u+v)−x steps, and
visiting them in reverse needs at least 2(u+v)+x. Consequently the
center is at most (y+b)v+bu≤(x+a)(y+b). Put all down steps at 0,
all right steps next, then all up steps at x+a, then all left steps.
This attains the upper endpoint. Reversing the order of the word
replaces its center z by xy−z, giving the lower endpoint. An adjacent
swap changes z by 0 or ±1. The graph of orderings of the multiset
connected by adjacent swaps is connected; hence every integer between
the two endpoints occurs. Reflections multiply z and xy by the same
sign; the centered interval width is unchanged.

In d pairs, project the word to each coordinate pair. Pair
contributions are independent because steps in different pairs
commute, and their centers add. For each allocation k_i with Σk_i≤K
the per-pair optimum is F, and the intervals are centered at the same
S/2. Their widest total half-width is obtained by spending all K in
one pair: the marginal gains of F(a,b,k) in k are nondecreasing. To see
this, take a≥b by symmetry. While k≤a−b the product is a(b+k); thereafter
it is floor((a+b+k)²/4). The successive gains at and after the
transition are a,a,a+1,a+1,… (with the first a also attained in the
linear region when nonempty). Thus for K>0,
F(a,b,k)−ab≤(k/K)(F(a,b,K)−ab); sum and take the largest gain. For K=0
the claim is immediate. The resulting width is W as stated.
Two lifts with the same parity class have S values differing by a
multiple of 2m. Therefore their interval centers coincide after a
shift by a multiple of m, so a shorter interval is contained modulo m
in the longest within the class. This proves the formula.

### Exact first departure from infinite growth

The first unequal coefficient is at degree

```math
\min( \lceil m/2 \rceil, \lceil 2 \sqrt{m} \rceil ).
```

Indeed quotienting the integral Heisenberg group is injective on the
r-ball precisely when the integral kernel has no nonidentity element
of word length at most 2r. One direction is triangle inequality; the
other splits a shortest word into two parts each of length at most r.
In the kernel a nonzero horizontal lift has length at least m,
attained by a coordinate generator to the m-th power. If the\rhorizontal vector is zero, the largest central displacement possible
with length 2K is F(0,0,K)=floor(K²/4), in every rank. The shortest
nonzero central kernel element accordingly has length
2 ceil(2√m). The first failure of ball injectivity is the first
coefficient difference. This gives the onset suggested in the
MathOverflow discussion (and its correct cutoff for small moduli).

## Directed / positive generator polynomial

Represent the horizontal residue by u,v in [0,m−1]. If r<Σ(u_i+v_i)
the fiber contribution is zero. Otherwise set
L=floor((r−Σ(u_i+v_i))/m). Write

```math
T = \max_{\substack{a_i,b_i\in\mathbb{Z}_{\ge 0}\\ \sum_i(a_i+b_i)\le L}} \sum_i (u_i + m a_i)(v_i + m b_i).
```

The fiber has size min(m,1+T). For a horizontal lift all steps are
positive; the possible central coordinates run from 0 (all vertical
steps first) to its total coordinatewise product (all horizontal
steps first). Adjacent swaps fill the interval. All intervals start at
0, and the longest therefore suffices. Sum over residues, then take
ball differences as above; a valid upper radius is
2d(m−1)+2m, by using two positive generators with counts m,m in one
pair for a central correction. At m=2 both conventions yield
1+2t+2t²+2t³+t⁴ at d=1.

## Scope / priority

S. Blachère, [Word distance on the discrete Heisenberg group (2003)](
https://www.impan.pl/shop/en/publication/transaction/download/product/87092),
gives an exact infinite group distance at d=1; this is related, not the
finite sphere-counting expression. [Duchin–Shapiro](
https://arxiv.org/abs/1411.4201) address rational series of the infinite
group. The [Left to Solve formalization](https://lefttosolve.com/p/mo-466094)
proves precisely the quoted m=2,d=1 example, not the general question.
No matching finite formula was located in the scoped searches; this
is not a priority certification.
