# Three congruent ellipsoids obstruct simultaneous lattice translation

> **Research draft.** Not independently reviewed. No claim of priority or formal verification.

The negative result concerns a proposed route to the discrete second theorem, not the lattice-point bound itself.

## The two formulations

Malikiosis asks the following in [*A discrete analogue for Minkowski's second theorem on successive minima*, §4.1, Problem, p. 16](https://arxiv.org/pdf/1001.3729#page=16). For convex bodies $K_i\subset\mathbb R^d$, a lattice $\Lambda$, and positive integers $r<t$, assume
$$
(K_i-K_j)\cap r\Lambda=\varnothing\qquad (i\ne j).
$$
Must there be $v_i\in\Lambda$ for which
$$
((K_i+v_i)-(K_j+v_j))\cap t\Lambda=\varnothing\qquad (i\ne j)?
\tag{1}
$$
In [*Lattice-point enumerators of ellipsoids*, Problem 1.2, p. 3](https://arxiv.org/pdf/1202.3876#page=3), he asks the analogous question with initial lattice $\Lambda$, target $s\Lambda$ for each real $s>1$, and shifts in $\Lambda$ allowed to depend on $s$.

**Theorem.** Both answers are no. Three congruent full-dimensional ellipsoids in $\mathbb R^3$ suffice, with $(r,t)=(4,5)$ in the first problem and $s=5/4$ in the second. In the first example, even $(K_i-K_i)\cap 5\Lambda=\{0\}$ for every $i$.

## Construction

Index the coordinates, in order, by the directed edges $12,23,31$ of a triangle. Take the full-rank lattice
$$
\Lambda=\{z\in\mathbb Z^3:z_{12}\equiv z_{23}\equiv z_{31}\pmod 5\}.
$$
Thus $5\Lambda$ consists of triples of multiples of $5$ with all entries congruent modulo $25$.

For vertex $i$, denote the two incident coordinates by $u,v$ in either order and the remaining coordinate by $w$. Put
$$
E_i=\left\{(u,v,w):
\left(\frac{20u}{19}\right)^2+
\left(\frac{20v}{19}\right)^2+
\left(\frac{w-2u-2v}{12}\right)^2\le 1
\right\},
$$
where this formula uses the indicated ordering for each $i$. These are centrally symmetric ellipsoids related by coordinate permutations. Use $K_i=c_i+E_i$, with the centers in the original coordinate order:
$$
c_1=(6,1,-4),\qquad c_2=(0,0,0),\qquad c_3=(-2,-2,-2).
$$
All three centers belong to $\Lambda$. On each directed edge $ij$, the common incident coordinate of $c_i-c_j$ is respectively $6,2,2$. Each number is at distance $2$ from $4\mathbb Z$, and the corresponding coordinate in $E_i-E_j$ has absolute value at most $19/10$. This proves the initial pairwise disjointness. Also, a point of $2E_i\cap 5\Lambda$ must have $u=v=0$, so $w$ is a multiple of $25$ and $|w|\le 24$. This proves the stated self-packing property.

## Why no shifts work

Let $v_i\in\Lambda$ be arbitrary, $a_i=c_i+v_i$, and let $h_i\in\mathbb Z/5$ be the common residue of the three coordinates of $a_i$.

**Collision criterion.** For a directed edge $ij$ the translated difference meets $5\Lambda$ exactly when
$$
h_i-h_j\in\{0,1,-1\}\pmod 5.
\tag{2}
$$
Necessity follows because the shared coordinate has displacement at most $19/10<2$ and both the center difference and the target lattice point are integral.

For sufficiency let $b=a_i-a_j$, let $e=ij$, and choose $\delta\in\{-1,0,1\}$ with $b_e+\delta\in5\mathbb Z$. Set $z_e=b_e+\delta$. For each of the other two coordinates $\ell$, independently choose $z_\ell\equiv z_e\bmod 25$ such that
$$
\eta_\ell=z_\ell-(b_\ell+\delta)\in\{-10,-5,0,5,10\}.
$$
This is possible since $b_\ell+\delta$ is a multiple of $5$, and these five corrections exhaust the multiples of $5$ modulo $25$. In particular $z\in5\Lambda$.

Write $z-b=x_i+x_j$ as follows. In each summand put $\delta/2$ on the shared incident coordinate and $0$ on its other incident coordinate. On its unique opposite coordinate $\ell$ put $\delta+\eta_\ell$. The two opposite coordinates are distinct, so the sum is exactly $z-b$. Each summand belongs to its ellipsoid: the tilted term has numerator $\eta_\ell$ and the whole quadratic form is bounded by
$$
\left(\frac{10}{19}\right)^2+\left(\frac{10}{12}\right)^2
=\frac{12625}{12996}<1.
$$
Since $-E_j=E_j$, this proves $z\in b+E_i-E_j$ and establishes (2).

Now avoiding collisions would force the three cyclic differences $h_1-h_2,h_2-h_3,h_3-h_1$ to be $\pm2$ modulo $5$. They sum to zero, whereas a sum of three signs times $2$ is one of $\pm2,\pm6$, never $0$ modulo $5$. This contradicts (1).

For Problem 1.2, use the bodies $K_i/4$ with the same lattice. They meet the initial hypothesis. Shifts in $\Lambda$ avoiding $(5/4)\Lambda$ would give, on multiplying by $4$, shifts in $4\Lambda\subset\Lambda$ avoiding $5\Lambda$ in the original example. This too is impossible.

## Finite orientation check and scope

As a redundant check, all $5^3$ residue triples of the *shifts* give the following histogram by number of colliding pairs, in the order $0,1,2,3$: $(0,60,30,35)$. Each triple occurs because diagonal triples lie in $\Lambda$, and (2) makes all other data irrelevant. The following Python code replays this check.

```python
from itertools import product
hist = [0]*4
for a, b, c in product(range(5), repeat=3):
    shared = (6+a-b, 2+b-c, 2+c-a)
    hits = sum(x % 5 in (0, 1, 4) for x in shared)
    hist[hits] += 1
assert hist == [0, 60, 30, 35]
```

The ellipsoids are congruent but not homothetic: the coordinate with the large range differs from body to body. There is no conflict with the positive result for spheres and homothetic ellipsoids in [Malikiosis, Theorem 3.1 and §1](https://arxiv.org/pdf/1202.3876). The example disproves simultaneous translation, not Conjecture 2.1 of that paper, the Betke–Henk–Wills inequality, or the separate discrete monotonicity property.
