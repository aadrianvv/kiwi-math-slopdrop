# Counting hardness of binary hypergraph degree-sequence recognition

*Research draft; proposed proof pending external review.*

Write $\mathsf{DSP}$ for **decision** membership in the set of degree vectors of simple hypergraphs on a specified vertex set, without a uniformity constraint. The vector is supplied in binary. Equivalently we ask if it is a sum of distinct nonzero binary columns. The empty column is immaterial.

**Theorem.**
$$
 \#\mathrm P\ \subseteq\ \mathrm{FP}^{\mathsf{DSP}}.
$$
In particular, if $\mathsf{DSP}$ is in $\mathrm{NP}$ **or** in $\mathrm{coNP}$, then $\mathrm{PH}=\mathrm P^{\mathrm{NP}}$. The reduction is a deterministic polynomial-time **Turing** reduction. Neither unconditional nonmembership nor a many-one reduction of a counting class is asserted.

[Bach–Eisenbrand–Pinchasi (BEP)](https://arxiv.org/pdf/2305.06732#page=3) note in footnote 1 the uncertainty about these memberships. Their Theorem 7 proves NP-hardness for recognition; the proof of their [Proposition 1](https://arxiv.org/pdf/2305.06732#page=12) already recovers a knapsack count from two linear optimization values. Even without our reduction, NP membership would put those optimization values in $\mathrm{FP}^{\mathrm{NP}}$: guess a degree vector, certify membership, compare the linear objective to a threshold, and use binary search. Every coordinate on $D$ vertices is at most $2^{D-1}$. Our contribution is to obtain the counts with a deterministic **recognition oracle itself**, without guessing optimizing vectors. It matters that not every lattice point of the degree zonotope is realizable.

## 1. An exact membership oracle for a lifted cube zonotope

For $d\ge1$ put $n=d+1$, $N=2^d$, and define
$$
 g_v=(1,v),\qquad
 K=\sum_{v\in\{0,1\}^d}[0,g_v]\ \subseteq [0,N]^n,\qquad
 c=\tfrac12\sum_v g_v=(N/2,N/4,\ldots,N/4).
$$
We reduce **exact rational membership** in $K$ to a single $\mathsf{DSP}$ query, with polynomial bit cost. The reduction has two steps.

### 1.1. Shrinking and quantizing

Let $x\in\mathbb Q^n$. Reject immediately if $x\notin[0,N]^n$; any early rejection can use the fixed no-instance $(2)$ on one vertex. Let $B$ be the product of the input denominators. Every facet of $K$ has a defining inequality $w\cdot x\le b$ with integer $b,w$ and $\|w\|_\infty\le H:=d!$. Indeed $K$ is full dimensional by $g_0,g_{e_1},\ldots,g_{e_d}$. A maximizing face fixes the endpoints on nonorthogonal generators and keeps the orthogonal segments free. For a facet choose $d$ independent orthogonal generators and take their vector of signed maximal minors as the oriented normal. The support value is the sum of the positive scalar products, an integer. Thus an exterior rational input violates some such inequality by at least $1/B$.

Choose
$$
 \lambda=\frac{1}{8BnHN},\qquad y=(1-\lambda)x+\lambda c .
$$
Take $M=2^k$ to be the first power of two with
$$
 M\ge 8BnH,\qquad M\lambda/2\ge n(N+1)+2.
$$
Round each coordinate of $My$ to a nearest even integer, obtaining $Y=(T,Y_1,\ldots,Y_d)$. If $x\notin K$, then $Y/M\notin K$: the change in any displayed facet functional is at most
$$
 nH(\lambda N+1/M)\le 1/(4B).
$$

If $x\in K$, write $y=\sum_v t_vg_v$ with $\lambda/2\le t_v\le1-\lambda/2$, using the representation of $c$. There exist even integers $m_v\in[0,M]$ such that
$$
 Y=\sum_v m_v g_v . \tag{1}
$$
Indeed round each $Mt_v$ to a nearest even integer. The residual vector $\Delta=Y-\sum_v m_vg_v$ is even and bounded in each coordinate by $N+1$. Add $\Delta_i$ to the multiplicity for $v=e_i$ for $1\le i\le d$, and $\Delta_0-\sum_{i=1}^d\Delta_i$ to that for $v=0$ (coordinate zero is the first). These corrections give (1), have magnitude at most $n(N+1)$ and fit by the margin even after rounding. The coefficients are used **only to prove existence**; the reduction computes $Y$ directly from $x$.

### 1.2. Realizing the multiplicities by distinct hyperedges

Set $s=d+k$. Use one anchor vertex and $s$ pairs of vertices indexed by $i=1,\ldots,s$, with the two positions in each pair labeled $0,1$. Assign both positions of pair $i$ weight $3^{i-1}$ and give the anchor weight $-\sum_{i=1}^s3^{i-1}$. Let $P$ be the sum of all positive-weight binary columns. The nonempty zero-weight columns have exactly the anchor and one position from each pair, since a signed sum of distinct powers of three with coefficients in $\{-1,0,1\}$ vanishes only trivially.

$P$ is computable in polynomial time. The nonempty columns omitting the anchor contribute $2^{2s-1}$ at each paired vertex. For columns containing the anchor, partition positive columns according to the largest $i$ with occupancy other than one. That pair must be full, all higher pairs have one position each and lower pairs are arbitrary. This class of $2^{s-i}4^{i-1}$ columns contributes its full size at the anchor and pair $i$, and half at every other paired vertex (when present).

Add to $P$ the following target residual:
* $T$ at the anchor;
* $(T-Y_i,Y_i)$ in pair $1\le i\le d$;
* $(T/2,T/2)$ in the last $k$ pairs.

These entries have total weighted scalar product zero, so a realization must contain every positive column and no negative one. The remaining columns record a set of distinct strings $(v,u)\in\{0,1\}^d\times\{0,1\}^k$. Counting them by $v$ gives multiplicities in $[0,M]$ satisfying (1), not necessarily even. In particular $Y/M\in K$ is necessary; by §1.1 a no-input cannot be accepted.

Conversely for a yes-input take the even multiplicities from (1). For each $v$ choose $m_v/2$ different complementary pairs $\{u,\mathbf1-u\}$ of dummy strings. There are $M/2$ pairs available and $k\ge1$. This realizes the two balanced dummy counts and gives the original marginals by (1). The corresponding edges together with the forced positive edges realize the requested vector. If any residual coordinate is negative or any target degree exceeds $2^{2s}$ one may reject immediately, since the construction proves this cannot happen on a yes-input.

Here $k=O(d\log(d+1)+\log B)$; all target degrees have $O(s)$ bits. The calculations of $\lambda,M,Y$ and $P$ use only polynomial-bit arithmetic and polynomially many operations, never enumerating the binary columns.

## 2. Recovering the optimization values

The oracle of §1 also supplies weak membership at **any** requested tolerance: exact answers are allowed in the boundary band, as well as satisfying the required answers inside and outside. Center at $c$. An inner radius $1/(2n)$ follows by varying just the $n$ coefficients of $g_0,g_{e_i}$ in the half-sum: a displacement $\eta$ is obtained by the changes $\eta_i$ and $\eta_0-\sum_i\eta_i$, all of absolute value at most $1/2$ for $\|\eta\|_2\le1/(2n)$. An outer radius $nN$ suffices.

Use the classical centered weak-membership to weak-optimization theorem (Yudin–Nemirovski and Grötschel–Lovász–Schrijver), e.g. [Dadush–Peikert–Vempala, Appendix B, Definition B.1 and Theorem B.4](https://web.eecs.umich.edu/~cpeikert/pubs/svp-anynorm.pdf#page=38). Applied to one linear form with reversed sign, this gives the support value at an integral objective to additive error $1/4$ in deterministic oracle-polynomial time. Translating back by $c$ is exact. The logarithm of the radius ratio is $O(d+\log n)$; the center and objective have polynomial bit length. The algorithm therefore makes polynomially many rational queries of polynomial bit size, covered by §1. The support value is integral, so rounding recovers it exactly.

For completeness, use BEP's two-value knapsack argument with twice the half-integer objective. For positive integer weights $a_i$ and integer threshold $\beta>0$, the support function of $K$ satisfies
$$
 h_K((2\beta,-2a))-h_K((2\beta-1,-2a))
 =\#\{v\in\{0,1\}^d:a\cdot v<\beta\}.
$$
Indeed each generator contributes the positive part of its scalar product, and the difference is exactly the indicated predicate. This proves the claimed reduction by the counting hardness of knapsack (or take consecutive thresholds to count exact subset sums).

Finally, if $\mathsf{DSP}$ is in $\mathrm{NP}$ or $\mathrm{coNP}$, a deterministic algorithm can simulate its queries using an NP oracle, complementing answers if necessary. Thus $\#\mathrm P\subseteq\mathrm{FP}^{\mathrm{NP}}$. Toda's theorem gives $\mathrm{PH}\subseteq\mathrm P^{\#\mathrm P}\subseteq\mathrm P^{\mathrm{NP}}$, hence equality. $\square$
