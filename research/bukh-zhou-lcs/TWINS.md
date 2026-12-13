# A polynomial improvement for twins over large alphabets

**Update:** The [stronger common construction](APPLICATIONS.md) improves the exponent here; this version is retained for comparison.

Companion application of the Bukh–Zhou counterexample. Research draft,
13 December 2026; proposed proof, pending independent review.

## 1. Statement

Twins in a word are two disjoint identical subsequences, not necessarily
contiguous. Let $\mathrm{LT}(k,n)$ be the minimum, over words of length
$n$ on $k$ letters, of the maximum length of either member of a twin pair.
We prove that an absolute constant $C$ satisfies
$$
 \boxed{\mathrm{LT}(k,n)\le C n k^{-(5-2\sqrt5)}
       \qquad(k,n\ge1).} \tag{T}
$$
The exponent is $0.527864\ldots$. This improves on the $k^{-1/2}$
order in [Bukh–Zhou, Theorem 4, p. 2](https://arxiv.org/pdf/1307.0088#page=2)
for the twin problem of Axenovich, Person and Puzynina. It does **not**
match the $k^{-2/3}$ lower order in Bukh–Zhou's Theorem 3 and does
not resolve the exact asymptotics. Unlike a result about typical
uniform words, (T) is an extremal upper bound obtained using a
nonuniform block construction.

We use the [companion refinement](REFINEMENT.md)'s estimate
$F(m)\le C_0 m^\alpha$ for the least expected longest common subsequence
length of two iid permutations of $m$ letters, where
$\alpha=(3-\sqrt5)/2$. The new step is to bound the number of costly
block comparisons in **every** monotone alignment at once. Section 5
gives a short version with an extra $\log k$; §6 removes this factor.

## 2. A monotone alignment estimate

Let $Z_1,\dots,Z_N$ be iid random labels in a finite set and let $R$ be
a symmetric relation on labels. Assume for any fixed label $z$ in
the support that $\Pr(R(z,Z_1))\le\rho$. A list of distinct ordered
pairs $(a,b)\in[N]^2$ is monotone if both coordinates are nondecreasing
along it. Let $M_R$ be the maximum size of a monotone list with
$a\ne b$ and $R(Z_a,Z_b)$ for every pair. Then
$$
 \mathbb E M_R\le C_1 N\sqrt\rho . \tag{1}
$$

To see this, compress all the distinct indices in a list to their ranks
in the union of the two coordinates; call their number $v$. There are
at most $\binom Nv16^v$ such lists: after choosing the indices, a
compressed list lies on a unit-step northeast path from $(1,1)$ to
$(v,v)$ with some vertices omitted. There are fewer than $4^v$ paths
and fewer than $4^v$ subsets of a path. The list has at most $2v-1$
pairs. This allows repeated first or second coordinates.

The undirected graph on the $v$ indices joining the two entries of
every pair has no loops or isolated vertices, hence a spanning forest
with at least $v/2$ edges. Revealing the labels in each tree from a
root outwards, each new vertex must satisfy at least its parent-edge
constraint, of conditional probability at most $\rho$. The probability
for this list is therefore at most $\rho^{v/2}$. If $V$ is the maximum
number of indices in any admissible list, taking zero for the empty list,
$$
 \Pr(V=v)\le (16eN\sqrt\rho/v)^v \quad (v\ge2).
$$
Writing $A=16eN\sqrt\rho$, the contribution to $\mathbb E V$ from
$v\le 2A$ is at most $2A$, and that from $v>2A$ is bounded by
$\sum_{v>2A,\ v\ge2} A 2^{1-v}\le A$. Since $M_R\le2V$, this proves (1).

## 3. Permutation blocks

Take a large odd prime $p$, set
$$
 \lambda=\tfrac12-\alpha,\qquad
 r=\lfloor p^{\lambda/2}\rfloor,\quad s=r^2,\quad
 t=\lfloor p/s\rfloor,\quad k_0=p^2s.
$$
For now let $X\subset\mathbb F_p$ be any set of size $s$. We construct
permutation blocks on the $k_0$ letters of
$X\times\mathbb F_p\times\mathbb F_p$. A random block chooses
$i\in\mathbb F_p$ uniformly, sorting its letters in increasing
lexicographic order of
$$
 ([A_i],\lfloor [B_i]/t\rfloor),\qquad
 A_i=i^2x+iy+z,\quad B_i=2ix+y,
$$
where $[\,\cdot\,]$ denotes the least nonnegative representative.
Break each tie of size $m$ independently by an optimal law for $F(m)$
using a deterministic relabelling of its letters. This is the coarsened
version of the [Bukh–Zhou finite-field construction, §7](https://arxiv.org/pdf/1307.0088#page=13).

### Same index

For any optimal probability vector $\mu$ on permutations of $m$ letters
and each $\sigma$ in its support,
$$
 \mathbb E_{\tau\sim\mu} L(\sigma,\tau)=F(m).
$$
Indeed, replacing $\mu$ by $(1-\epsilon)\mu+\epsilon\delta_\sigma$
has right derivative of the objective at zero equal to twice the
left side minus $2F(m)$. It is nonnegative by optimality, and the
average derivative over $\sigma\sim\mu$ is zero. This proves equality
on the support.

Fix one entire block in the support, with index $i$. Given a second
independent block with the same index, let $L$ be their longest common
subsequence length. The ordered tie classes coincide, so $L$ is the sum
of the within-class lengths. These random lengths are independent
conditional on the fixed block and the common index. There are
$p\lceil p/t\rceil\le 3ps$ classes for large $p$, since $t\ge p/(2s)$.
Each has size at most $st\le p$, as any values of $A_i,B_i$ leave just
$x\in X$ free. Thus
$$
 \mathbb E[L\mid\text{fixed block, same index}]
 \le 3ps C_0 p^\alpha\le 3 C_0 p^{3/2}.
$$
Each summand $U$ is between zero and $p$, so
$\mathbb E e^{U/p}\le \exp((e-1)\mathbb E U/p)$ by convexity. Multiplying
and using Markov's inequality, for $D=3(e-1)C_0+1$ we get the uniform
conditional estimate
$$
 \Pr(L>D p^{3/2}\mid\text{fixed block, same index})
 \le e^{-\sqrt p}. \tag{2}
$$

### Distinct indices

For $d\ne0$ define
$$
 H_X(d)=\max_{c\in\mathbb F_p}
  \#\{x\in X:[dx+c]<t\}.
$$
Then $H_X(-d)=H_X(d)$ since reflection sends any cyclic interval of
length $t$ to another one. If blocks have indices $i\ne j$ then
$$
 L\le 4p H_X(i-j). \tag{3}
$$
Indeed each common subsequence visits at most $2p-1$ primary cells
$(A_i,A_j)=(a,b)$ because both representatives are nondecreasing.
Writing $d=i-j$, inside a cell
$$
 B_i=(a-b)/d+dx,\qquad B_j=(a-b)/d-dx.
$$
The letter is determined by $x$. The sum $[B_i]+[B_j]$ has at most
two possible integer values. Among the selected letters having one
of these values, one coarse key is constant: comparing the first and
last letters shows that at least one of the two representatives did
not increase, while the corresponding coarse key cannot decrease.
Thus all these letters lie in one bin of width at most $t$ in one
of the two representatives, giving (3).

## 4. Converting the blocks to short twins

Let $W$ be the concatenation of $N$ independent blocks. Any pair of
twins induces a monotone list of distinct ordered block pairs, by
recording the blocks containing the matched letters and suppressing
repetitions. Equal block positions cannot occur, since a block lists
each letter only once and twins are disjoint. The number of matches
in any one pair of blocks is bounded by its common subsequence length.
Apply (1) with the full block (including its index) as the label.

* Pairs of the same index have $\rho=1/p$; charging $D p^{3/2}$ per
  pair costs $O(Np)$ in expectation. Same-index pairs violating this
  threshold have $\rho\le p^{-1}e^{-\sqrt p}$ by (2). Charging the
  full $k_0$ additionally for each exceptional pair costs
  $O(N k_0 p^{-1/2}e^{-\sqrt p/2})=O(Np)$.
* For different indices, let $d$ be uniform on $\mathbb F_p^\times$,
  and set $\rho_h=\Pr_d(H_X(d)\ge 2^h)$ for $h\ge0$. At each threshold
  the conditional probability of a different index and this event
  is at most $\rho_h$, uniformly over the fixed first label. The
  relation is symmetric. Charging at most $4p\,2^{h+1}$ to each pair
  with $2^h\le H_X(d)<2^{h+1}$ and using (1) and (3) gives
$$
 \mathbb E\mathrm{LT}(W)
 \le C_2 Np\left(1+\sum_{h\ge0}2^h\sqrt{\rho_h}\right). \tag{4}
$$
All the maximal-list bounds are simultaneous in the sense required:
the sublist at each threshold for an optimal pair of twins is itself
admissible, so we add expectations of separate maxima. There is no
independence claim about the costs at different pairs of blocks.

If $X$ can be chosen to keep the sum in (4) bounded, a realization of
$W$ exists with $\mathrm{LT}(W)\le C_3Np$. For any sufficiently large
desired alphabet size $k$, choose an odd prime $p$ between
$\lfloor k^{1/(2+\lambda)}/2\rfloor$ and twice that integer by Bertrand's
postulate. Then $k_0\le k$ and $k_0\asymp k$. For $n\ge k_0$ use
$N=\lceil n/k_0\rceil$ and take a prefix of length $n$; for $n<k_0$
use $n$ distinct letters. Enlarging the constant handles all bounded
$k$. Since
$$
 1-\frac1{2+\lambda}=1-\frac2{2+\sqrt5}=5-2\sqrt5,
$$
this gives (T).

## 5. Shorter variant with one logarithm

For a uniform $s$-subset $X$ and any given nonzero $d$ and $c$, the
number counted in $H_X$ exceeds or equals $m$ with probability at most
$\binom tm(s/p)^m\le1/m!$ since $st\le p$. Taking a union bound over
less than $p^2$ choices shows that there exists $X$ with
$\max_d H_X(d)=O(\log p)$. Therefore the sum in (4) is $O(\log p)$.
This already proves the polynomial improvement
$\mathrm{LT}(k,n)=O(n k^{-(5-2\sqrt5)}\log(2k))$ without any geometry
of numbers. We next remove the logarithm.


## 6. A sparse set with summable slope tails

Choose $a$ uniformly in $\mathbb F_p$ and consider the set
$$
 X_a=\{u+av:0\le u,v<r\}\subset\mathbb F_p .
$$
The parametrization is injective with probability at least
$1-O(r^2/p)$: any collision gives $u'+av'=0$ for some nonzero
difference pair with $|u'|,|v'|<r$, necessarily $v'\ne0$.
For any $d\ne0$, subtracting the parameters of one point counted
in a maximizing interval yields
$$
 H_{X_a}(d)\le T(d,da),\qquad
 T(d,b)=\#\big(\Lambda(d,b)\cap[-1,1]^3\big),
$$
where
$$
 \Lambda(d,b)=\{(u/r,v/r,w/t): u,v,w\in\mathbb Z,\
                              w\equiv du+bv\pmod p\}.
$$
Indeed, the representative differences within the interval have
absolute value less than $t$ and give the coordinates $w$. Distinct
field elements give distinct difference triples even if representatives
in the parametrization must first be chosen. This lattice has
determinant $\Delta=p/(r^2t)\in[1,2]$.

We prove the following tail estimate for independent uniform
$d\in\mathbb F_p^\times$ and $b\in\mathbb F_p$:
$$
 \Pr(T(d,b)\ge M)\le C_4 M^{-3}\qquad(M\ge1). \tag{5}
$$
In the random choice above $b=da$ has exactly this conditional law.

**Lattice fact.** For any lattice $\Lambda$ of determinant in $[1,2]$
in $\mathbb R^3$, if $T=\#(\Lambda\cap[-1,1]^3)$ exceeds an absolute
constant, either $\Lambda$ or its dual
$\Lambda^*=\{y:\langle y,x\rangle\in\mathbb Z\ \forall x\in\Lambda\}$
has a nonzero vector of Euclidean length at most $C_5/T$.

To prove this, let $E$ be the span of the points in the box and
$m=\dim E$. For $m\ge1$ let $\Delta_E$ be the covolume of
$\Lambda\cap E$ in $E$. Take $m$ independent points of the box and
let their integer span be $\Gamma$, of covolume $V$ in $E$. Within
each coset of $\Gamma$ the translates of its half-open basis
parallelepiped based at the counted points are disjoint, and lie
inside the radius-$(m+1)\sqrt3$ ball in $E$. Thus each coset contributes
at most $C/V$ points. There are $V/\Delta_E$ cosets in $\Lambda\cap E$,
so $T\le C/\Delta_E$. For $m=3$ this is bounded. For $m=1$ the
shortest generator has length $\Delta_E$. For $m=2$, if $u_1,u_2$
are a basis of $\Lambda\cap E$, the vector
$(u_1\times u_2)/\Delta$ has length $\Delta_E/\Delta$ and belongs
to $\Lambda^*$ since any three lattice vectors have determinant an
integer multiple of $\Delta$. The case $m=0$ has $T=1$.
This proves the fact.

**Short primal vectors.** For $0<\eta<1$, consider nonzero points in
$\Lambda(d,b)$ with all coordinates of absolute value at most $\eta$.
We need $|u|,|v|\le\eta r$ and $|w|\le\eta t$. Necessarily $(u,v)\ne0$,
as otherwise $p\mid w$ with $|w|<p$. Thus if any point exists we have
$\eta r\ge1$, and $\eta t\ge1$ as $t\ge r$ for all large $p$.
There are $O(\eta^3 r^2t)$ candidate triples. For any one the congruence
has probability at most $1/(p-1)$ by uniformity of $d,b$, since one of
$u,v$ is nonzero modulo $p$. As $r^2t\le p$, the probability of such a
vector is $O(\eta^3)$.

**Short dual vectors.** The dual consists of
$$
 (rU/p,rV/p,tW/p),\qquad
 U,V,W\in\mathbb Z,\quad U\equiv-dW,\quad V\equiv-bW\pmod p.
$$
This follows by pairing with the basis
$(1/r,0,d/t),(0,1/r,b/t),(0,0,p/t)$, using any integer representatives.
If all coordinates have absolute value at most $\eta<1$, a nonzero
vector requires $0<|W|\le\eta p/t<p$: otherwise $U,V$ would be multiples
of $p$ of absolute value less than $p$. The first congruence then forces
$U\ne0$, so $\eta p/r\ge1$ when a vector exists. The number of
candidate triples is at most $C(\eta p/t)(\eta p/r)^2$.
The two congruences for each triple have probability at most
$1/(p(p-1))$, since $W$ is invertible. This gives
$O(\eta^3 p/(r^2t))=O(\eta^3)$.

The lattice fact with $\eta=C_5/M$ now proves (5) for sufficiently
large $M$. Increase the absolute constant to cover the rest.

Finally, by concavity of the square root,
$$
 \mathbb E_a\sum_{h\ge0}2^h
       \sqrt{\Pr_d(H_{X_a}(d)\ge2^h)}
 \le \sum_{h\ge0}2^h\sqrt{\Pr_{d,b}(T(d,b)\ge2^h)}
 \le \sqrt{C_4}\sum_{h\ge0}2^{-h/2}<\infty .
$$
The bound is absolute, and the event of injectivity has probability
at least $1/2$ for all large $p$. Thus we can fix an injective $a$
with bounded sum. Substitution in (4) proves (T).

