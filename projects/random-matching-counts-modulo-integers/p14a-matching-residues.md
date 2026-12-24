# The residue law of perfect matchings in random hypergraphs

**Research draft, 12 December 2026.** Proposed proof, AI-assisted, without external peer review or formal verification. The problem is a generalization of the finite-field permanent question. I have not located the hypergraph statement as an explicit published conjecture.

## 1. Statement

Let $b=(b_1,\ldots,b_h)$ have positive integer entries summing to $r\ge 2$.
Take disjoint parts $V_j$ of sizes $nb_j$. An edge chooses exactly $b_j$ vertices from each $V_j$. Give **all** such edges independent weights $X_e$ in a fixed nonzero finite commutative ring $R$ with identity. Put

$$
Z_n=\sum_{M\text{ perfect matching}}\prod_{e\in M}X_e.
$$

Each matching is counted once, with its edges unordered.

**Theorem.** Suppose that $r\ge 3$ or that $|R|$ is odd. Assume a constant $\rho<1$ bounds $|\mathbb E\chi(X_e)|$ for every edge and every nontrivial additive character of $R$. Then for some $c=c(b,R,\rho)>0$,

$$
d_{\rm TV}(\mathcal L(Z_n),\operatorname{Unif}(R))=O_{b,R,\rho}(n^{-c}).
$$

The laws may differ between edges and vary with $n$. In particular, take each possible edge independently with probability in $[\epsilon,1-\epsilon]$, for a fixed $0<\epsilon\le1/2$. Then the number of perfect matchings is asymptotically uniform

* modulo **every fixed integer** $m\ge 2$ for $r\ge3$, including its parity,
* modulo every fixed **odd** integer $m\ge3$ for graphs.

Indeed, the two weights $0,1$ are separated by every nontrivial character of $\mathbb Z/m\mathbb Z$. The one-part cases include the ordinary random graph on $2n$ vertices (the hafnian) and the random $r$-uniform hypergraph on $rn$ vertices. With $r$ parts of size $n$ one obtains the tensor permanent
$\sum_{\sigma_2,\ldots,\sigma_r\in S_n}\prod_i X_{i,\sigma_2(i),\ldots,\sigma_r(i)}$.

For $r\ge3$, the [supplement](p14e-growing-moduli.md) gives a rate $O_{b,R,\rho}(\log n/\sqrt n)$ for fixed character gap, allows probabilities tending to zero, and establishes uniformity over arbitrarily large finite fields with uniform input. For edge probabilities bounded away from zero and one it also treats growing powers of any fixed prime, including powers of two, of size $o(n^{(r-1)/2})$.

The graph restriction matters. Over $\mathbb F_2$ a uniform binary matrix has permanent equal to determinant and is invertible with probability $\prod_{i=1}^n(1-2^{-i})$. For an ordinary graph the square of the parity of the number of perfect matchings equals the determinant of its adjacency matrix modulo two. In the determinant expansion all permutations with a cycle of length at least three cancel by reversing the first such cycle. For a uniform random graph the adjacency matrix is a uniform alternating form, nonsingular with probability $\prod_{i=1}^n(1-2^{1-2i})$. To see the recursion, the first basis vector pairs nontrivially with probability $1-2^{1-2n}$. Given this first row, choose a partner and a basis for a complement inside the first vector's orthogonal space. In this basis expansion along the first row and column leaves a uniform alternating form on $2n-2$ coordinates. Both products have limits strictly below $1/2$.

### Method and credit

[Sun, Yang and Zeng, arXiv:2608.06391v2](https://arxiv.org/abs/2608.06391v2) prove the uniform-input matrix theorem for odd finite fields, with a bound uniform in field size. We use their square-zero algebra, two-coordinate collision identity, quadratic obstruction and deficiency recurrence. [Hunter, Kwan and Sauermann, arXiv:2603.15856](https://arxiv.org/abs/2603.15856) earlier obtained bounds for nonconstant i.i.d. prime-field inputs. The [Kiwi Wave 10.3 argument](../../results/algebra-and-coding/wave-10-3-random-bipartite-permanent-mod-3/PROOF.md) treats independent atom-capped input over odd prime fields by frequent-value mixing and a bilinear last step. Its original target is [Thomassé's Barbados 2017 problem 4](https://web.math.princeton.edu/~pds/barbados17/openproblems2017.html).

Here the product of linear forms is replaced by the sum of all partial matchings, and the recursion exposes edges incident to one vertex. For hypergraphs two distinct mechanisms give a strict gain even in characteristic two. If a part supplies several vertices of each edge, one more edge gives an independent constraint. For the tensor permanent, two simultaneous identifications of vertices in different parts allow a rank loss forced by symmetry of the cofactor array. Section 4 gives this second argument. The matrix case is included to make the scope and dependence on prior work clear.

## 2. A field estimate for partial matchings

For now work over a fixed finite field $K$ of order $q$, with the character hypothesis there. All atoms have mass at most
$\eta=(1+(q-1)\rho)/q<1$ by Fourier inversion. If $r=2$, assume $q$ odd.

Choose a target part $t$ and a part $d$ from which to expose a vertex as follows.

* If some $b_t\ge2$, take such a $t$. When $h>1$ take $d\ne t$, and when $h=1$ take $d=t$.
* Otherwise take distinct $d,t$.

Write $e_j$ for the unit profile at part $j$ and $a=b-e_d-e_t$. Thus $a\ge0$, and whenever $r\ge3$ and some part is repeated, $a_t\ge1$.

For $m,k\ge0$ use part sizes $mb+ke_t$. In the algebra
$K[x_i:i\in V]/(x_i^2:i\in V)$, write $x_D=\prod_{i\in D}x_i$ and put

$$
F_m(V)=\sum_{M:\,|M|=m}\bigg(\prod_{E\in M}X_E\bigg)x_{\bigcup_{E\in M}E},
\qquad F_0=1,
$$

where $M$ ranges over matchings. Define $\gamma(m,k)$ as the supremum of $\Pr(F_m(V)=0)$ over allowed input laws. We prove uniformly for $k\ge1$ that

$$
\gamma(m,k)=O(m^{-1/2}\log m). \tag{1}
$$

Two operations preserve the model. Setting a variable to zero deletes a vertex. Substituting $x_j=-x_i$ for distinct vertices of the same part fuses them. Edges using both disappear, and weights of corresponding edges through $i$ and $j$ become differences of the two weights. The new weights are independent across edges and retain the character bound, also after several such operations. This is valid for matching sums because terms using both vertices, even in different edges, vanish. For every polynomial $H$ in this algebra,

$$
(x_i-x_j)H=0\quad\Longleftrightarrow\quad H|_{x_j=-x_i}=0. \tag{2}
$$

Indeed writing $H=A+x_iB+x_jC+x_ix_jD$ with coefficients omitting both variables gives $A=0$, $B=C$ on each side.

Fix a vertex $v$ in part $d$ and let $G=F_{m-1}(V\setminus\{v\})$ for $m\ge1$. The terms of $F_m$ containing $x_v$ give the necessary condition

$$
\sum_{L\text{ of profile }b-e_d}\! X_{L\cup\{v\}} u_L=0,\qquad u_L=x_LG, \tag{3}
$$

where $L$ avoids $v$. Let $P$ denote the conditional probability of (3) given all edges avoiding $v$, and $U=\operatorname{span}\{u_L\}$, $s=\dim U$. On $G\ne0$ we have $s\ge k+1$. Choose a nonzero monomial $x_D$ of $G$. Its complement outside $v$ has profile $a+(k+1)e_t$. Fix a set $S$ of profile $a$ there. Taking $L=S\cup\{i\}$ for each of the $k+1$ remaining target vertices gives independent columns, by inspecting the coefficients at $x_{D\cup S\cup\{i\}}$. Conditioning on all weights except $s$ independent columns gives $P\le\eta^s$.

Deleting any fixed $S$ of profile $a$ outside $v$ from $G$ gives the model for $(m-1,k+1)$. Consequently $\Pr(G=0)\le\gamma(m-1,k+1)$ and

$$
\gamma(m,k)\le\gamma(m-1,k+1)+\eta^{k+1}
\le \eta^{k+1}/(1-\eta). \tag{4}
$$

The last inequality iterates to $\gamma(0,\cdot)=0$.

### A mixing observation

For independent allowed weights on $N\ge m$ fixed columns spanning dimension $s\le C\log m$, one may discard $O(\log^2 m)$ columns so that their retained sum is within $O(m^{-3})$ in total variation of uniform on the retained span $W$. Here and below a sum of columns means the sum with its random scalar weights. Indeed, while a hyperplane of the current span misses fewer than $A\log m$ columns, discard the missed columns and take the new span. The dimension decreases each time. In the remaining span each nontrivial additive character is nontrivial on the scalar multiples of at least $A\log m$ columns. In fact for a fixed nontrivial character $\psi$ of $K$ all characters are $\psi\circ\ell$ for $K$-linear functionals $\ell$, by injectivity and counting. Fourier inversion bounds the error by $q^s\rho^{A\log m}$, sufficient for fixed $A$ large enough. The zero space needs no estimate.

Writing $w=\dim W$, every specified value of the full sum therefore has probability at most $q^{-w}+O(m^{-3})$. If $W$ is a proper subspace of the full span, the bound improves to $\eta q^{-w}+O(m^{-3})$, by first requiring the discarded sum to have the specified projection modulo $W$ and pivoting on one column outside $W$.

## 3. Graphs and hypergraphs with a repeated part

Here $r=2$ or $a_t\ge1$. Fix $S$ of profile $a$ outside $v$. For the $N\ge m$ available vertices $i$ of part $t$ outside $S\cup\{v\}$ put $z_i=x_Sx_iG$ and let $D$ be the collision probability $\Pr_{i,j}(z_i=z_j)$ for two independent uniform indices with replacement. Equation (2), after deleting $S$, gives

$$
\mathbb E D\le 1/m+\gamma(m-1,k). \tag{5}
$$

Indeed multiplication by $x_S$ embeds the polynomial on the remaining variables, and the deletion and fusion leave profile $(m-1)b+ke_t$.

We claim that for some constant $a_0<1$, when $G\ne0$,

$$
P\le a_0 D+O(m^{-3}). \tag{6}
$$

If all $z_i=0$, then $D=1$ and $P\le\eta$. If their rank exceeds $C\log m$ for a sufficiently large constant $C$, the pivot bound gives $P\le m^{-3}$. Otherwise apply the mixing observation to these columns, conditioning as necessary on other weights in (3). The retained fraction is $1-O(\log^2 m/m)$, so Cauchy–Schwarz gives
$D\ge(1-O(\log^2 m/m))q^{-w}$.
If $W$ is proper in $U$, one column of (3) outside $W$ gives the factor $\eta$ as above.

For $a_t\ge1$, properness always holds when some $z_i\ne0$. Indeed $x_SG\ne0$, so choose a nonzero monomial of $G$ avoiding $S$ and two distinct unused target vertices $i,j$ outside $S$ (there are $k+1\ge2$). For $l\in S$ of part $t$, the column $x_{S\setminus\{l\}}x_ix_jG$ is nonzero after multiplication by $x_l$, whereas all $z_i$ are killed by $x_l$.

For graphs $S$ is empty. If $W=U$, the map $uG\mapsto u^2G$ for linear forms $u$ on the available target vertices is well-defined and quadratic. Every $z_i$ maps to zero but $z_i+z_j$ for the two unused vertices above maps to $2x_ix_jG\ne0$. Some coordinate gives a nonzero scalar quadratic on $W$. It has at most $2q^{w-1}$ zeros by the polynomial zero bound over a field. Thus the collision bound gains a factor $q/2$. Taking $\max(\eta,2/q)<a_0<1$ for graphs, or $\eta<a_0<1$ in the repeated-part case with $r\ge3$, proves (6) for sufficiently large $m$.

## 4. Tensor permanents in arbitrary characteristic

Now all $b_j=1$ and $r\ge3$. Choose a third part $f$ distinct from $d,t$. For each choice of a set $S$ consisting of one vertex from every part except $d,t,f$, and each vertex $l$ of part $f$, define the array

$$
A_l(i)=x_S x_l x_i G\in U,\qquad i\in V_t.
$$

Dependence on $S$ is implicit. Take $S$ uniformly, $l,l'$ a uniform ordered pair of distinct vertices of $V_f$, and $i,j$ independent uniform vertices of $V_t$. Given $G$ let

$$
D=\Pr_{S,l,l',i,j}\big(A_l(i)-A_{l'}(i)=A_l(j)-A_{l'}(j)\big).
$$

Again $\mathbb E D\le1/m+\gamma(m-1,k)$. For $i\ne j$ the event is exactly vanishing after deleting $S$, fusing $l,l'$ and fusing $i,j$, by (2) twice. Each part loses one vertex including the already removed $v$, as required.

We prove, uniformly for $G\ne0$ and $m$ sufficiently large,

$$
P\le (1-m^{-1/2})D+O(m^{-1}). \tag{7}
$$

For $s>C\log m$ pivot directly. Otherwise apply the mixing observation to **all** columns of (3). Each of $A_l(i)$ and $A_{l'}(i)$ is marginally a uniform column. Let $\theta=\theta(S,l,l')$ denote the fraction of $i$ for which both columns are retained. Averaging over $S,l,l'$ gives $\mathbb E\theta\ge1-O(\log^2 m/m)$. By Cauchy–Schwarz, $D\ge q^{-w}\mathbb E\theta^2$. If $W\ne U$ the factor $\eta$ proves (7). Suppose $W=U$, and write $u=q^{-s}$. We always have $D\ge u$, so for $u\le 4m^{-1/2}$ the bound $P\le u+O(m^{-3})$ already gives (7).

It remains to show a strict gain for $u>4m^{-1/2}$. Every column is a combination of monomials missing only a $k$-set of target vertices in $V\setminus\{v\}$. Write $[I]$ for the coordinate indexed by the missing set $I$. Fix a $k$-set $I$ for which $[I]$ is nonzero on $U$, and choose $i_0\in I$. This uses $k\ge1$. For fixed $S$, the vectors

$$
\big([I] A_l(i)\big)_{i\in V_t}\quad (l\in V_f)
$$

have at most $q^s$ distinct values. To verify this, entries with $i\in I$ vanish, and for $i\notin I$,

$$
[I] A_l(i)=[(I\setminus\{i_0\})\cup\{i\}] A_l(i_0).
$$

Both sides extract the same coefficient of $G$ by leaving $I\cup\{i\}$ unused in the target part before multiplying by the last variable. Thus each displayed vector is determined by the single column $A_l(i_0)\in U$.

For the distinct pair $l,l'$ the probability of equal vectors is at least $(m q^{-s}-1)/(m-1)\ge q^{-s}/2$ by Cauchy–Schwarz. On equality all differences $A_l(i)-A_{l'}(i)$ lie in the proper hyperplane $\ker[I]\cap U$. Their collision probability is at least $q^{1-s}$, and it is always at least $q^{-s}$. Hence

$$
D\ge q^{-s}\left(1+\tfrac12(q-1)q^{-s}\right).
$$

The factor in parentheses is at least $1+2m^{-1/2}$, so $(1-m^{-1/2})D\ge u$ for $m\ge4$. This proves (7). No odd-characteristic argument enters this case.

## 5. Iteration and the final two families of edges

For a fixed large $n$ let $\alpha=1-n^{-1/2}$. Both (6) and (7) yield for $n/2\le m\le n$, $k\ge1$,

$$
P\le \alpha D+(1-\alpha)\mathbf1_{G=0}+O(n^{-1}),
$$

since $D=1$ for $G=0$. Taking expectations in the necessary condition (3) gives

$$
\gamma(m,k)\le \alpha\gamma(m-1,k)+(1-\alpha)\gamma(m-1,k+1)+O(n^{-1}).
$$

Iterate $T=\lceil C_1\sqrt n\log n\rceil$ steps, fewer than $n/2$ for large $n$. The count of increments of $k$ under the resulting weights has the binomial distribution with parameters $T,1-\alpha$. Thus (4) gives

$$
\gamma(n,k)\le \frac{\eta^{k+1}}{1-\eta}
(\alpha+(1-\alpha)\eta)^T+O(T/n).
$$

Taking $C_1>1/(1-\eta)$ gives (1).

Finally return to $R$. Fix a nontrivial additive character $\chi$ of $R$. The set

$$
J=\{z:\chi(zy)=1\ \text{for all }y\in R\}
$$

is a proper ideal. Choose a maximal ideal $\mathfrak m\supseteq J$ and put $K=R/\mathfrak m$. The projected weights satisfy the same character bound by pullback. When $|R|$ is odd, $K$ has odd characteristic.

Choose two disjoint sets $C_1,C_2$ of profile $b-e_t$, and let $I$ be all target vertices outside them. Expose all edge weights except the two independent families $Y_i=X_{C_1\cup\{i\}}$ and $Y'_i=X_{C_2\cup\{i\}}$, $i\in I$. A matching uses at most one edge of each family. Thus

$$
Z_n=c_0+u^T Y+(u')^TY'+(Y')^TBY,
$$

where $B_{ii}=0$ and for $i\ne j$ the entry $B_{ij}$ is the matching sum on the complement of $C_1\cup C_2\cup\{i,j\}$. All coefficients are determined by the exposed weights.

Over $K$ let $H=F_{n-2}(V\setminus(C_1\cup C_2))$ with projected weights. Column $i$ of the reduction $\bar B$ is exactly $x_iH$ in missing-singleton coordinates. The collision probability $D_B$ of two independent uniform columns therefore satisfies

$$
q^{-\operatorname{rank}\bar B}\le D_B,\qquad
\mathbb E D_B\le 1/|I|+\gamma(n-2,1)=O(n^{-1/2}\log n),
$$

by (2) and (1). Except with probability $O(n^{-1/4}\log n)$ the rank $s$ is at least $(\log_q n)/4$.

On this event take $s$ independent rows of $\bar B$. On these coordinates the vector $\overline{u'+BY}$ has at least $\delta s$ nonzero entries except with probability $O(e^{-c_2s})$ for constants $\delta,c_2>0$. Indeed any $s-\lfloor\delta s\rfloor$ of the rows are independent, so the probability that they all vanish is at most $\eta^{s-\lfloor\delta s\rfloor}$ by pivoting. The union bound costs at most $\exp(s H(\delta))$ with $H$ the binary entropy in natural logs and $\delta<1/2$. Choose $\delta$ so that $H(\delta)+(1-\delta)\log\eta<0$.

Each such nonzero coordinate corresponds to a coefficient $z\notin\mathfrak m$, hence $z\notin J$. Averaging over $Y'$ now bounds the conditional character bias by $\rho^{\delta s}$. The exceptional probabilities and this bound are all $O(n^{-c})$ for some $c>0$. Fourier inversion on the fixed additive group of $R$ proves the theorem.

## Scope and checks

The proof requires a fixed edge profile and fixed ring. The [sparse supplement](p14e-growing-moduli.md) treats vanishing edge probabilities for $r\ge3$ whenever $\min_e\min(p_e,1-p_e)\sqrt n/\log n\to\infty$. Regular random hypergraphs remain outside the scope of the proof. It makes no claim to a sharp rate. The [finite check](supporting/algebra/check.py) exercises the identities at small sizes, including the two simultaneous fusions in characteristic two. The proof is independent of it. Run `python3 projects/random-matching-counts-modulo-integers/supporting/algebra/check.py` from the repository root. The expected counts are 2,325 double-fusion comparisons and 150 pairs of bilinear expansions, one for each of the two ways of exposing edges in the draft and supplement.

An arXiv search on 12 December 2026 for hafnians with finite fields or residues, tensor permanents with random hypergraphs or finite fields, and perfect-matching parity in random hypergraphs found no matching theorem. The Kiwi catalog and the comparison repository [solved-conjectures](https://github.com/1337isnot1337/solved-conjectures) contained no matching hypergraph result in the searched listings. These are limited negative searches, with no priority conclusion.
