# Hypergraph colorings with fixed additive slack

> **Research draft.** Not independently reviewed. No claim of priority or formal verification.

Fix a number of colors $p\ge2$ and an integer $r\ge0$. Let $F_{p,r}(k)$ be the minimum number of edges of a $(pk+r)$-uniform hypergraph admitting no vertex coloring in $p$ colors in which **every** edge contains at least $k$ vertices of **each** color. Edges are ordinary distinct sets; repeated incidence columns stand for distinct vertices and there is no restriction on pairwise edge intersections. Put
$$
s=\max_{k\le j\le k+\lfloor r/(p-1)\rfloor}\operatorname{snd}(j),
\qquad \operatorname{snd}(j)=\min\{d\ge1:d\nmid j\}.
$$
Use base-two logarithms, $H(x)=\tfrac12x\log x-x$ and $H(\rho(u))=\log u$ with $\rho(u)\ge4$.

**Theorem.** For every fixed $p,r$, as $s$ grows,
$$
\rho(s)-O_{p,r}(1)\ \le F_{p,r}(k)\ \le\
\rho(s)+O_{p,r}(\rho(s)^{0.69}\log \rho(s)).
\tag{1}
$$
When $s$ stays bounded so does $F_{p,r}(k)$. In particular the growing regime has
$$
\log s=\tfrac12 F_{p,r}(k)\log F_{p,r}(k)-F_{p,r}(k)+o(F_{p,r}(k)).
$$

For two colors this gives the asymptotic in the fixed-slack regime of Raigorodskii's property $B_k$ problem, $m_k(2k+r)$, with the arithmetic parameter $\max_{0\le i\le r}\operatorname{snd}(k+i)$. Equivalently, it is the problem of forcing discrepancy at least $r+2$ on $(2k+r)$-uniform hypergraphs. Cherkashin and Petrov [1, §4] give an $O_r((\log\log k)^{r+1})$ upper bound and discuss earlier work; see also [2]. The zero-slack two-color case was treated in [3]. Neither the regime of growing slack nor that of a growing number of colors is asserted here.

The issue in transferring [3] is that even a small allowed error on each edge destroys a bare divisibility obstruction. We calibrate a sublinear number of grouped variables with repeated tests, leaving almost all rows tested only once. Exact constraints on a few Walsh modes then keep the errors on these rows from changing a distinguished count by even one.

## 1. The lower bound

Let $n=pk+r$ and choose $j$ attaining the maximum defining $s$. Thus $(p-1)j\le n-k$ and $j=k+O_{p,r}(1)$. Also $n$ is at least exponential in $s$ for large $s$: $\operatorname{lcm}(1,\ldots,s-1)\mid j$ and this lcm is at least $2^{s-1}/s$, as every binomial coefficient in row $s-1$ divides it by prime valuations.

Suppose an $n$-uniform hypergraph has $t\ge1$ edges and
$$
\Delta(t)=2^{-t}(t+1)^{(t+1)/2}<s.
$$
The decomposition of [3, §4] yields disjoint vertex groups meeting each edge in $d$ vertices for some $1\le d<s$ depending on the group, with sum of degrees greater than $n-2^t s$. To recall the argument, represent the edge sizes by the nonnegative multiplicities of the distinct nonzero incidence columns. On the current support take a minimal-support nonnegative real solution of the system with all edge sizes one; normalization shows existence. Its support is independent, by perturbation. Clearing the least denominator gives an integer group profile of uniform degree $d\le\Delta(t)$ by a square minor and Hadamard's inequality. Subtract the largest possible real multiple of that profile. This removes a support column at each step, using fewer than $2^t$ profiles. Rounding the multipliers down yields actual disjoint groups since the rounded sum is integral and coordinatewise dominated by the original counts.

Here $t=O(\log s)$. Reserve all groups of the most abundant degree $a$ by total degree. Their combined degree exceeds $p s^2$ for large $s$. Pack the other groups by degree into packages of $a$ groups each, discarding fewer than $s^3$ units of degree. Each package has degree divisible by $a$, below $s^2$. Available degree including the reserve exceeds $(p-1)j$. Since $a\mid j$, fill $p-1$ successive bins of degree $j$ with these packages, taking a prefix until the next package would overfill the bin and then making up the gap from the reserve. Each such gap is below $s^2$ unless packages run out, in which case the remaining reserve covers all outstanding demand. Give each bin its own color, and all other vertices the last color. This is a valid coloring. Thus $\Delta(F_{p,r}(k))\ge s$, which gives the lower bound in (1).

## 2. Calibration with few extra rows

Choose a constant $b$ divisible by four with $b>1000p(r+1)^2$, and write $B=3b/2$. Suppose a base system consists of a list of vertex types with nonnegative integer sizes $m_i$, with total size at most $5n_0$. Each base row selects whole types of total size $n_0$. Partition the types into $g$ groups, each of size at most $n_0$. A row is called grouped if it selects only whole groups. Designate any collection of such rows as **exact**, and the other rows as **ordinary**, numbering them $t_e,t_o$. Assume
$$
n_0=n/b+O_p(1),\qquad \delta=n-bn_0,\qquad
p\left\lceil\frac{k-\max(\delta,0)}{b}\right\rceil\ge n_0 .
\tag{2}
$$

Construct a hypergraph on $B$ disjoint copies of the types, with some auxiliary vertices. For each ordinary row use the first $b$ copies of the row together; for each exact row do this for every $b$-subset of the $B$ copies. Adjust each resulting edge to size $n$ by adding $\delta$ fresh vertices if $\delta\ge0$, or omitting any $-\delta$ vertices if $\delta<0$. These changes are made separately for each edge.

The additional calibration edges are as follows. Partition the groups into at most $11$ bins of total size at most $n_0$ each, by next fit: two successive bin sizes sum to more than $n_0$. For each bin and each of the $B-1$ perfect matchings of a round-robin decomposition of the complete graph on the $B$ copies, take one slot for each pair in the matching for each group in the bin. Such matchings exist by rotating $B-1$ positions around one fixed position, pairing the fixed position with the center of rotation and opposite offsets with one another. Use a Sylvester sign matrix of order the smallest power of two at least the number of slots, assigning distinct columns to the slots. For each sign row, form a pair of edges, the first selecting one endpoint group copy in each slot by the sign, the second selecting the other endpoint. Both edges have the same size, at most $(B/2)n_0\le n$ for large $k$; complete both with **the same** set of new vertices. Empty bins may be omitted. This uses $O_{p,r}(g)$ edges. Overall the number of edges is at most
$$
t_o+O_{p,r}(g+t_e).
\tag{3}
$$
Repeated edges, if any, can simply be identified.

Consider any coloring meeting the thresholds. For each group $G$ and copy $u$, let $V_{Gu}$ be its vector of $p$ color counts. In any calibration pair the difference of each color count is at most $r$ in absolute value, since each count lies in $[k,k+r]$. For a fixed bin and matching, square and sum these differences over the Hadamard rows and colors. Orthogonality gives
$$
\sum_{G,\{u,v\}}\|V_{Gu}-V_{Gv}\|_2^2\le p r^2.
$$
Thus there are at most $pr^2$ unequal slots for this bin and matching. If the largest multiplicity of a vector for group $G$ is $l_G$, at least $B(B-l_G)/2$ unordered pairs for it are unequal (sum the squares of all multiplicities). Summing over matchings and bins gives
$$
\sum_G(B-l_G)\le22p r^2.
$$
In particular at least $b$ copy indices are simultaneously modal for every group. For every exact row, testing these same $b$ copies proves that the modal counts in this row sum, in each color, to at least $\lceil(k-\max(\delta,0))/b\rceil$. By (2) this is impossible unless the modal color totals are all exactly $n_0/p$.

For ordinary rows take the first $b$ copies. In each nonmodal group-copy, formally change the count vector at one type in that group so that the group becomes modal. This is a real-variable argument, not a recoloring: the changed counts need not be nonnegative. They still sum over colors to the original type size. The total change in absolute value per color over all copies and types is $O_{p,r}(1)$ by the preceding estimates, since each pair of copies occurs in a matching. Average these adjusted counts over the first $b$ copies. If $\delta=O_{p,r}(1)$, the resulting real counts $v_{i,c}$ satisfy the following properties:
* For each type $i$, $\sum_c v_{i,c}=m_i$. The total of $v_{i,c}$ over each group is the integer modal count. At a singleton group it lies in $[0,m_i]$.
* For each color, the centered quantities $d_i=pv_{i,c}-m_i$ have zero sum on each exact row and sum $O_{p,r}(1)$ on each ordinary row.

Indeed, unadjusting the size of any ordinary edge changes its counts by at most $|\delta|$, and averaging divides its count by $b$.

## 3. Choosing sizes

Let $j$ attain $s$ as in §1. First assume $s$ sufficiently large. Then $b\mid j$, so set
$$
u=j/b,\qquad n_0=p u,\qquad \delta=r-p(j-k).
$$
Since $|\delta|\le r$ and $0\le j-k\le r/(p-1)$, (2) holds: $\lceil(k-\max(\delta,0))/b\rceil=u$. Write $s_0=\operatorname{snd}(u)$. Then $s/b\le s_0\le s$, since any positive integer $d<s/b$ has $bd<s$.

We need a small margin in the choice of denominator. Let $e$ be the signed distance from $u$ to a nearest multiple of $s_0$, so $0<|e|\le s_0/2$. Put
$$
a=\operatorname{snd}(|e|),\qquad M=a s_0.
$$
The lcm estimate gives $a=O(\log s_0)$, so $a<s_0$ and $a\mid u$ for large $s_0$. But $a\nmid e$. It follows that
$$
\operatorname{dist}(u,M\mathbb Z)\ge s_0/2:
\tag{4}
$$
the selected closest multiple of $s_0$ is not a multiple of $M$, and every other one has distance at least $s_0/2$.

Write $q=\lfloor n_0/M\rfloor$. Among the members $q'$ of $\{q,q+1\}$ with $p\nmid q'$, choose one minimizing $l=|n_0-q'M|$. Then
$$
p\nmid q',\qquad 0\le l\le M-s_0/2.
\tag{5}
$$
Indeed, if both are eligible the distance is at most $M/2$; if only one is eligible, the distance to the ineligible multiple is at least $p s_0/2$ by (4).

## 4. A system with protected Walsh equations

We use the exact denominator construction from [3, §§1–2] for $M$, with a few redundant equations. The power system is that of [4, §§1–2, 4]. We give the changes explicitly. In particular every added equality will be a binary row after using the specified helper variables.

### 4.1. Notation and grouping

Put $h=\lfloor\rho(M)\rfloor$. The power system has $T\asymp h^{2/3}$ blocks of size $S\asymp h^{1/3}$, $S$ a power of four, with
$$
h-O(h^{0.69})\le ST\le h-h^{0.69}.
$$
Write $D=\sqrt S/2$, $L=S-1$, and $C$ for the conference matrix of order $T$, so $C^\top C=(T-1)I$ and $C^2=\pm(T-1)I$. For the main variables $x_{jv}$ write $Y_i$ for the vector of their Walsh sums in the $i$th nonconstant mode (in the fixed cycle order of [4]); use $\epsilon_i$ for the corresponding signs. Use input $w$, power variables $u_1,\ldots,u_T$, and lower shift $J$ with $(Ju)_1=0$. On the unit solution with $w=1$ the following equations hold:
$$
\begin{gathered}
\sum_v x_{jv}=0,\qquad
Y_1=S(e_1w+Ju),\\
Y_i=D\epsilon_{i-1} C Y_{i-1}\quad (2\le i\le L),
\qquad Y_L=2\sqrt S\,u,\qquad u_j=z^j .
\tag{6}
\end{gathered}
$$
In particular the product of the $L-1$ transition matrices in (6) is the scalar matrix $(z/D)I$. All main variables are nonzero on this solution by [3, §2.1]. All the coordinates of the $Y_i$ are nonzero too: odd-indexed modes are nonzero multiples of $(1,z,\ldots,z^{T-1})^\top$; even-indexed ones are multiples of its image under $C$, with each coordinate a nonempty signed sum of distinct powers of $z$, $|z|\ge2$.

Within each block group the main variables by their sign on the unit solution and by the signs of the Walsh coefficients in modes
$$
1,\ldots,8,\quad L-2,L-1,L.
$$
This gives $O(T)$ groups. Use singleton groups for input, helpers, private coordinates, and later the filler. We will require the block sum equations, **all** helper definitions, and the following checks, to be exact:
$$
Y_1=S(e_1w+Ju),\qquad
Y_i=D\epsilon_{i-1} C Y_{i-1}\quad(i=2,\ldots,8,L-1,L),
\qquad Y_L=2\sqrt S\,u.
\tag{7}
$$
Only the indicated modes are used. For the other rows use the ordinary binary main equations of [4, (3)], including now the redundant zero-position equation, in every block. Explicitly they are
$$
(\mathcal M x)_{jv}-Q_{1v}\,(e_1w+Ju-\epsilon_L C u)_j=0
\tag{8}
$$
where $Q_{1v}$ is the first nonconstant Walsh row in cycle order, and $\mathcal M$ has diagonal blocks $I_S$, off-diagonal blocks $(\mathbf1\mathbf1^\top-C_{jk}\mathcal H)/2$, with $\mathcal H$ the signed Walsh-mode shift of [4, (1)]. The extra zero-position equation holds on the unit solution by the block sums. It reduces the need to estimate any missing individual row. Each ordinary equation uses the signed copies of $w,u_j$ in [4]. There are $ST$ ordinary rows.

### 4.2. Exact binary checks and the normalization

For clarity, a helper definition appends a row setting a new variable plus a sum of distinct old variables to zero, with the new variable a unit pivot. This gives a negative sum; further negations provide either sign and additional copies. The original power helpers [4, (2)] take sums on the positive half of mode $L-2$ followed by scalar multiplication, so their defining rows respect the grouping.

First create helpers of both signs of each main group sum, which is nonzero on the unit solution by the sign grouping. Define the required $Y_{i,j}$ by negative sums of the appropriately signed group-sum copies. Create both signs of each needed $D Y_{i,j}$, $S u_j$, $S w$, $2\sqrt S\,u_j$, and of the $Y_{i,j}$ by doubling and negation. These helpers are nonzero on the unit solution. Each equality in (7) can now be checked by one binary row per coordinate, summing the appropriate signed copies to zero. This uses $O(T\log h)$ additional helper definitions and $O(T)$ check rows; in particular each signed dense product by $C$ is checked **after** scaling its inputs, not with separate multipliers for each matrix entry. No extra definition or check uses either of the two private variables $\alpha,\beta$ of [3, (3)], both defined as $-w$.

At first keep the original square system with input row $w=1$, all the new helper definitions, but omit the redundant checks and additional zero-position equations. Its determinant is one by [4] and unit triangular extension. All these extras still leave its order at most $h-\tfrac12 h^{0.69}$ for large $h$. By (2) of [3] the sum of absolute solution coordinates here is $o(M)$ by Cramer's rule. Now use the exact negative-mass readout of [3, §2.2] with target $M$: it uses $O(h^{0.69}\log h)$ additional helper rows, only singleton variables, and adds one negative and two equally large positive coordinates at each level. The extra helpers used for (7) were included **before** choosing the digits. Thus the resulting integral solution $c$ satisfies
$$
c_w=1,\quad c_\alpha=c_\beta=-1,\quad
\sum_{c_i<0}|c_i|=M,\qquad \sum_i |c_i|\le 3M+o(M).
\tag{9}
$$
All its coordinates are nonzero.

Append the omitted checks and zero-position equations. Replace the input row by zero and complement every column on which $c_i<0$, yielding a rectangular binary matrix $A$. Its first row is $\eta_i=\mathbf1_{c_i<0}$ and every other row differs from it by the corresponding original row with columns multiplied by $\operatorname{sign}(c_i)$. Thus $A|c|=M\mathbf1$. All exact rows (including the normalization row) select whole groups, since the sign of $c_i$ is constant within a group.

### 4.3. Vertex multiplicities

If $n_0\ge q'M$, take type sizes $m_i=q'|c_i|$ for the columns of $A$ and add $l$ vertices of the all-ones filler type. Otherwise take
$$
m_i=q'|c_i|-l(\mathbf1_{i=\alpha}+\mathbf1_{i=\beta}),
\qquad \text{filler type } A_\alpha+A_\beta-\mathbf1
\quad\text{of size } l .
$$
This type has ones except at the two private definition rows, where it is zero, since the private columns occur in no other homogeneous equation. All sizes are nonnegative, as $n_0$ grows at least exponentially in $s_0$ whereas $M=O(s_0\log s_0)$. Both choices give edge size $n_0$ and total vertex count at most $5n_0$ by (9). In particular $m_w=q'$.

There are now $g+t_e=O(h^{0.69}\log h)$ groups and exact rows altogether. The calibration of §2 gives the required edge count by (3), since $\rho(M)=\rho(s)+O_{p,r}(1)$ by $s/b\le s_0\le s$ and $1\le M/s_0=O(\log s_0)$. It remains to rule out the proposed coloring.

## 5. Error contraction

Suppose such a coloring exists and apply §2. Fix one color. Write $f$ for its centered quantity on the filler and put $X_i=\operatorname{sign}(c_i)d_i$ on the other types. In the following equations variable names mean **these signed values**, not their unit-solution values. Subtract the normalization row from each other row. This gives the original homogeneous equations on $X$ exactly on the grouped checks and definitions, with errors bounded by $O_{p,r}(1)$ on (8). The only exceptions are the private rows: writing $\lambda=0$ in the all-ones filler case and $\lambda=1$ in the other, we get
$$
X_\alpha=X_\beta=-w+\lambda f,\qquad
-\sum_{i:c_i<0}X_i+f=0,
\qquad -l\le f\le(p-1)l.
\tag{10}
$$
Here $w=X_w$ is an integer congruent to $-q'\bmod p$ by its singleton group. In particular it is nonzero, and the sum of these integers over the $p$ colors is zero.

Write $P_i=D\epsilon_{i-1} C$. The block sums vanish exactly. Walsh transforming (8) at modes $2,\ldots,L$ gives
$$
Y_i=P_i Y_{i-1}+E_i,\qquad \|E_i\|_\infty\le C_{p,r} S,
$$
by the shift identity [4, (1)], since the forcing in (8) is confined to the first nonconstant mode. By (7), $E_i=0$ for $2\le i\le8$. The inverse satisfies $\|P_i^{-1}\|_{\infty\to\infty}=1/D$ since each absolute row sum of $C^\top$ is $T-1$. Propagating backwards, the norm of the error at mode one is bounded by
$$
C_{p,r} S\sum_{i=9}^{L}D^{-(i-1)}=O_{p,r}(S D^{-8}).
$$
The unperturbed backward product is $(D/z)I$. Since (7) gives $Y_1=S(e_1w+Ju)$ and $Y_L=2\sqrt S\,u$, this yields
$$
|u_{j-1}-u_j/z|=O_{p,r}(D^{-8})\qquad(1\le j\le T),\quad u_0=w .
\tag{11}
$$
Put $\gamma=u_T/z^T$. Iterating (11) backwards gives uniformly $|u_j-\gamma z^j|=O_{p,r}(D^{-8})$ for $0\le j\le T$; the error sums geometrically.

We need the normalization estimate in (10), not a bound on the absolute size of $\gamma$. Subtract $\gamma$ times the unit solution. At mode $L$ the difference is $O_{p,r}(\sqrt S D^{-8})$ by (7). At all preceding modes the backward recurrence bounds the difference by $O_{p,r}(S)$, by the same geometric sum without deleting the first seven terms. Walsh inversion and the zero block sums give an $O_{p,r}(S)$ bound on each main coordinate difference. By (11) the input difference is bounded as well. Except at the two private variables, all other coordinates are given by a sequence of
$$
O(h^{0.69}\log h)
$$
exact binary helper definitions in terms of these main coordinates and the input. Each step multiplies a maximum error by at most the total order $O(h)$; neither private variable is used. Thus the **sum** of differences in absolute value away from $\alpha,\beta$ is at most $2^{O_{p,r}(h^{0.69}\log^2 h)}=o(s_0)$, since $\log s_0\sim H(h)$. At the private variables the difference is $\lambda f+O_{p,r}(D^{-8})$ each.

Consequently (9) and (10) imply
$$
M\gamma+(1-2\lambda)f=o(s_0).
$$
As $D\asymp h^{1/6}$ and $M/s_0=O(\log s_0)=O(h\log h)$, (11) gives $M|w-\gamma|=o(s_0)$. We conclude that
$$
M w+(1-2\lambda)f=o(s_0).
$$
If $\lambda=0$, then $M w\le l+o(s_0)<M$ by (5), so each color has $w\le0$. If $\lambda=1$, then $M w\ge-l-o(s_0)>-M$, so each color has $w\ge0$. Both contradict that all these integers are nonzero and sum to zero. This proves (1).

## 6. Bounded parameters

For completeness suppose $s$ is bounded, $k$ large and $k=bv+d$ with $0\le d<b$. We choose $n_0$ to satisfy (2) and apply only the exact-row part of §2.

* If $d=0$, take $n_0=pv$. Then $\delta=r$ and the ceiling in (2) is $v$.
* If $d>0$ and $(p-1)(b-d)>r$, take $n_0=pv+p-1$. Here $\delta=pd+r-(p-1)b<d$, so the ceiling is $v+1$. The strict inequality in (2) makes even one exact row impossible to color; use a single type.
* Otherwise take $n_0=p(v+1)$. Now $d\ge b-r$, $\delta=r-p(b-d)<d$, so again the ceiling is $v+1$.

When $n_0=pv'$ in these cases, $bv'$ lies in the interval defining $s$, and $\operatorname{snd}(v')\le\operatorname{snd}(bv')\le s$. Put $t=\operatorname{snd}(v')$. A bounded-size obstruction to equal $p$-color counts at edge size $n_0$ follows from the construction of [5, Proposition 1.1]. Write $n_0=tA+R$, $0\le R<t$. Take $t+1$ disjoint groups, the first $R$ of size $A+1$, the rest of size $A$, and one extra vertex $z$. For row $i$ take all vertices except group $i$, also excluding $z$ if $i>R$. If all rows had $v'$ vertices of every color, a color different from that of $z$ would have equal counts in all groups, hence $t\mid v'$, a contradiction. Use these groups and the singleton $z$ as the calibration groups, and all rows as exact. Their total size is at most $5n_0$. Thus the number of edges stays bounded. Finitely many small $k$ require no asymptotic argument (take all $n$-sets on $p(n-1)+1$ vertices). $\square$

## Ancillary checks

Run `python3 -I -B verify-fixed-slack-colorings.py` to test finite instances. These diagnostics are not used in the proof.

## References

1. D. Cherkashin and F. Petrov, [*On small $n$-uniform hypergraphs with positive discrepancy*](https://doi.org/10.1016/j.jctb.2019.04.001), Journal of Combinatorial Theory, Series B **139** (2019), 353–359. [Preprint, §4](https://arxiv.org/pdf/1706.05539#page=5).
2. Yu. A. Demidovich, [*On some generalizations of the property B problem of an $n$-uniform hypergraph*](https://doi.org/10.1007/s10958-022-05828-6), Journal of Mathematical Sciences **262** (2022), 457–475.
3. [*Exact binary denominators and the smallest uniform hypergraphs of positive discrepancy*](../../results/graphs-and-algorithms/r282-uniform-hypergraph-discrepancy/PROOF.md), companion manuscript, §§1–4.
4. [*Anti-Hadamard matrices and consecutive binary determinants at every order*](../../results/algebra-and-coding/r210-anti-hadamard-all-orders/PROOF.md), companion manuscript, §§1, 2 and 4.
5. N. Alon, D. J. Kleitman, C. Pomerance, M. Saks and P. Seymour, [*The smallest $n$-uniform hypergraph with positive discrepancy*](https://doi.org/10.1007/BF02579446), Combinatorica **7** (1987), 151–160. [Author copy, Proposition 1.1](https://math.dartmouth.edu/~carlp/alonetal.pdf#page=2).
