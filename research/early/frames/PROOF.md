# Balanced repetitions minimize frame energies

We address the [2017 MathOverflow question 272692](https://mathoverflow.net/q/272692) and [Glazyrin and Park, Conjectures 5.1 and 5.2](https://arxiv.org/abs/1901.06096v3). We prove Conjecture 5.2, including a positive range uniform in the number of vectors for each equiangular tight frame. For Conjecture 5.1 we establish that the transition tends uniformly to 2 with matching order of the gap. Independence of its exact location from dimension and excess remains open here.

## A row bound

Let $A$ be an $N\times N$ real or complex matrix of rank at most $D$, with diagonal ones and all entries of modulus at most one. For $N=kD+m$, $k\ge1$, $0\le m<D$, and
$$
                  0<p\le\frac{2k}{k+1},
$$
we have
$$
 \sum_{i\ne j}|A_{ij}|^p\ \ge\ D k(k-1)+2km.
$$
Equality requires all entry moduli in $\{0,1\}$ and each row to contain $k$ or $k+1$ nonzero entries including its diagonal.

Indeed let $t_i=\sum_j|A_{ij}|^2$. If $P$ projects orthogonally onto the row span then $1\le t_i P_{ii}$ by projecting the $i$th coordinate vector and applying Cauchy–Schwarz. Thus $\sum_i1/t_i\le D$.

For a row with $t=t_i$ its full $p$-sum is at least
$$
 \lfloor t\rfloor+(t-\lfloor t\rfloor)^{p/2}\ \ge\ 2k+1-\frac{k(k+1)}t.
$$
The first bound minimizes a strictly concave sum over the cube of squared moduli with fixed total, whose vertices have at most one fractional entry. Outside $(k,k+1)$ the second bound follows from $t\ge2k+1-k(k+1)/t$, strict except at the endpoints. For $t=k+u$, $0<u<1$, weighted arithmetic-geometric means give $(k+u)/(k+1)>u^{1/(k+1)}$, so $u^{p/2}\ge u^{k/(k+1)}>(k+1)u/(k+u)$. Summing and subtracting the diagonal proves both assertions.

## Consequences

* **Orthonormal bases.** Apply the result to the Gram matrix of $N$ unit vectors in real or complex dimension $d=D$. Balanced repetitions of an orthonormal basis attain the bound. Equality forces all pairs parallel or orthogonal, hence the minimizing system consists of at most $d$ distinct lines. The sum of reciprocal row square sums counts these lines exactly, and equality requires $d$. Their multiplicities are $k$ or $k+1$. This gives the full $p=1$ assertion in every dimension.
* **Regular simplices.** In real dimension $d\ge2$ use $D=d+1$ and $A_{ij}=(\langle x_i,x_j\rangle+1/d)/(1+1/d)$. This proves Conjecture 5.2(i) in the displayed range. Equality forces exact duplicates or inner product $-1/d$, since modulus one can only correspond to duplicates. The same counting gives precisely $D$ classes.
* **Maximal equiangular tight frames.** For real dimension $d\ge2$, take $D=d(d+1)/2$, or $D=d^2$ in complex dimension $d\ge2$. If a system of $D$ equiangular tight lines exists with squared coherence $a$, use $A_{ij}=(|\langle x_i,x_j\rangle|^2-a)/(1-a)$. This matrix has rank at most $D$ because $|\langle x_i,x_j\rangle|^2=\operatorname{tr}(P_iP_j)$ for the rank-one unit projectors $P_i=x_ix_i^*$, which span a space of dimension at most $D$, and $1=\operatorname{tr}P_i$. Equivalently $A$ is the Gram matrix for the bilinear form $(\operatorname{tr}(PQ)-a\operatorname{tr}(P)\operatorname{tr}(Q))/(1-a)$. Since $a<1/d$, the entries have modulus at most one, with equality only on duplicates of lines. This gives balanced repetitions in the same range of $p$ for the energy $\sum_{i\ne j}||\langle x_i,x_j\rangle|^2-a|^p$. Equality forces precisely $D$ classes forming such a frame by the trace identity below.

For $N<D$ take any $N$ distinct representatives in the indicated construction to attain zero.

## Order of the orthonormal transition

For $1\le m<d$ let $p_*(k,d,m)$ be the largest exponent in $(0,2]$ for which the repeated basis minimizes. This set is an initial interval closed at its upper end by monotonicity of each energy and continuity. In a plane supporting one class of size $k$ and one of size $k+1$, replace those vectors by $k$ copies each of two unit vectors with inner product $-1/(2k)$ and one copy of their normalized sum. Their squared inner products with the sum direction equal $(1-1/(2k))/2$. Relative to the repeated basis, the change in ordered energy is
$$
 2k^2(2k)^{-p}+4k\left((1-1/(2k))/2\right)^{p/2}-2k .
$$
At $p=2-c/k$ this tends to $-1/2+c\log 2$ for every fixed $c$. Hence uniformly in $d,m$,
$$
 (1/(2\log 2)-o(1))/k\le 2-p_*(k,d,m)\le 2/(k+1).
$$
The planar competitor generalizes the two repeated directions plus one vector considered by [Park, §IV](https://arxiv.org/abs/1902.09443v1). The minimum for $N=kd+m$ is $d k(k-1)+2km$ in our range, with the factor $m$ in the second term required by counting ordered pairs.

## Arbitrary equiangular tight frames

Suppose an equiangular tight frame of $l\ge d\ge2$ lines in real or complex dimension $d$ exists. Write $a=(l-d)/(d(l-1))$ for its squared coherence. We prove that for some $p_0(d,l)>0$, for all $N\ge l$ and $0<p<p_0$ the only minimizers of
$$
 \sum_{i<j} b_{ij}^p,\qquad b_{ij}=\frac{|\operatorname{tr}(P_iP_j)-a|}{1-a},
$$
are balanced repetitions of such frames. This proves Conjecture 5.2(ii). All constants below may depend on $d,l$.

For any $s$ projectors of rank one the identity
$$
 0\le \left\|\sum_{i=1}^s P_i-\frac{s}{d}I\right\|_F^2
   =s+s(s-1)a-s^2/d+2\sum_{i<j}(\operatorname{tr}(P_iP_j)-a)
$$
gives the claimed formula for $a$ by tightness at $s=l$. The constant part vanishes at $l$ and is strictly negative at $l+1$. Thus for a fixed sufficiently small $0<\eta<1$, the graph $G$ with edges $b_{ij}<\eta$ contains no $(l+1)$-clique. If $x,y$ have a common adjacent clique $Q$ of size $l-1$ disjoint from them, compare the two sums on $Q\cup\{x\}$ and $Q\cup\{y\}$. By the identity and the triangle inequality,
$$
 1-\operatorname{tr}(P_xP_y)=\tfrac12\|P_x-P_y\|_F^2
 \le C\sum_{e\in E(Q\cup\{x\})\cup E(Q\cup\{y\})} b_e .
$$
Decreasing $\eta$ once ensures $b_{xy}\ge1/2$ in this situation. Hence for $0<p\le1$,
$$
 1-b_{xy}^p\le C p\sum_e b_e
$$
over the same edges, by the mean value theorem.

Write $t_l(N)$ for the number of edges in the balanced complete $l$-partite graph and $T=t_l(N)-e(G)\ge0$ by Turán's theorem. We need the following counting observation. All but $O_l(T)$ nonedges $xy$ have at least $c_l N^{l-1}$ choices for $Q$ as above.

Indeed for $T=0$ this follows from equality in Turán's theorem. For $T\ge cN^2$ with any fixed $c>0$ the exception bound is automatic. Otherwise choose a small $\gamma>0$ depending only on $l$ and repeatedly delete a vertex of degree less than $(1-1/l-\gamma)s$ in the current graph of order $s$. Each deletion reduces the current Turán deficit by at least $\gamma s-1$, since $t_l(s)-t_l(s-1)=s-\lceil s/l\rceil$. For $N$ sufficiently large and $c$ small this removes $O_l(T/N)$ vertices, leaving $s\ge N/2$. Smaller $N$ with $T\ge1$ are automatic by enlarging constants. By the Andrásfai–Erdős–Sós minimum-degree theorem for $K_{l+1}$-free graphs the remainder is $l$-partite, provided $1-1/l-\gamma>1-3/(3l-1)$. Every class has size at most $(1/l+\gamma)s$ and at least $(1/l-(l-1)\gamma)s$, and each vertex misses at most $l\gamma s$ vertices outside its class. At most $T$ cross edges are missing because the current deficit is at most $T$. For any pair in a single class choose a common adjacent clique greedily from the other classes. At each step at most $l$ previously specified vertices forbid at most $l^2\gamma s$ choices, leaving at least $s/(2l)$ if $\gamma$ was chosen small enough. Pairs touching deleted vertices and missing cross edges contribute just $O_l(T)$ exceptions.

Average the bound for $1-b_{xy}^p$ over the available cliques of each nonexceptional nonedge and sum. Each edge occurs in at most $O_l(N^{l-1})$ such tuples since two labels among $l+1$ are fixed. The resulting total loss is at most $Cp\sum_{e\in E(G)}b_e$. On exceptional nonedges the loss is at most $1-\eta^p\le p\log(1/\eta)$ per pair. Thus
$$
 \sum_{i<j} b_{ij}^p\ge \binom N2-t_l(N)+(1-Cp)T
                +(1-Cp)\sum_{e\in E(G)} b_e^p,
$$
using $b_e\le b_e^p$. For sufficiently small $p$ equality with the repeated frame value forces $T=0$ and all edges to have zero error. Then the graph is balanced complete $l$-partite. The projector comparison forces every pair in the same class to be duplicates and the trace identity gives tightness. Conversely the balanced construction attains the bound.

See the [source notes](SOURCES.md) for precise comparisons.
