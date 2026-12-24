# Intersections containing translates with a logarithmic separation

**Research draft.** The Chung–Frankl–Graham–Shearer conjecture, as stated in [Ellis, Conjecture 4.1](https://arxiv.org/abs/2107.06371) and discussed by [Fang and Huang, §7](https://arxiv.org/abs/2611.27793v1), asks for a sharp density bound when every pairwise intersection contains a translate of a prescribed set. We propose a sufficient condition involving only overlaps of that set with its translates. The ambient group can be arbitrarily large. This is a partial result. Earlier cases summarized in Fang and Huang, §7 include three-element patterns (Füredi, Griggs, Holzman and Kleitman) and a fixed pattern for infinitely many group sizes (Griggs and Walker).

**Theorem.** Let $E$ be finite and $\mathcal C$ a nonempty collection of distinct $m$-subsets (blocks). For all sufficiently large $m$ assume

* each coordinate is in at most $m^8$ blocks,
* $|C\setminus C'|\ge 400\log_2 m$ for all different blocks.

If $\mathcal A,\mathcal B\subseteq 2^E$ have the property that $A\cap B$ contains a block for every $A\in\mathcal A$, $B\in\mathcal B$, then
$$
|\mathcal A||\mathcal B|\le 2^{2(|E|-m)}.
$$
Equality requires both families to consist of all supersets of the same block.

In particular take all distinct translates of $B$ of size $m$ in a finite cyclic group. Each coordinate belongs to at most $m$ translates. Thus the original one-family bound $2^{-m}$ on density holds if every distinct translate differs from $B$ by at least $400\log_2 m$ **deletions**. No assumption on the number of translates is needed. This misses high-overlap patterns such as intervals, for which the source credits earlier proofs. The same argument applies to left translates in any finite group.

The proof develops the [linear-system argument](../../results/posets-and-topology/r075-clique-intersecting-hypergraphs/linear.md) by placing a Walsh parameter on every nonempty subset of a block. Only parameters on overlaps need to be large. A second-moment bound keeps products of perturbations small even though the number of parameters is exponential. We give explicit margins to avoid dependence on $|E|$.

## 1. A local family of probability measures

Put $p=2^{-m}$ and $\epsilon=m^{-100}$. Write $\chi_T(x)=(-1)^{\sum_{i\in T} x_i}$ for $x\in\{0,1\}^E$. Index real parameters $z_T$ by nonempty sets contained in some block, assigning each such set to just one containing block. Impose
$$
|z_T|\le\begin{cases}
p\epsilon& T\text{ lies in just one block},\\
2m^8 p & T\text{ lies in two or more}.
\end{cases}
$$
For each block $C$ put
$$
U_C=\sum_{T\text{ assigned to } C}z_T\chi_T,\qquad
I_C=\mathbf1_{x_C=0},\qquad F_C=(1-I_C)(1+U_C).
$$
Intersect the parameter box with the linear subspace
$$
\sum_{\varnothing\ne T\subseteq C}z_T=0\quad(C\in\mathcal C).
$$
This compact convex domain contains the origin. A block meets at most $m^9$ blocks counting itself. The number of subsets of $C$ shared with any other block is at most $m^9 2^m m^{-400}$. Consequently
$$
\|U_C\|_\infty\le2\epsilon,\qquad
\mathbb E_{\rm unif} U_C^2\le 2p\epsilon^2. \tag{1}
$$
The second bound follows by orthogonality. For any subcollection of blocks normalize the product of their $F_C$ against the uniform law. This weight is nonnegative and positive on the all-ones string. We refer to all such laws, including the full one, as product-weighted laws.

Here are three local estimates valid for every such law.

1. For $|R|\le 2m$, the chance of zeros on $R$ is at most $2\cdot2^{-|R|}$. Condition on the remaining bits. If zeros on $R$ are allowed, every setting on $R$ is allowed by monotonicity of the hard constraints. At most $2m^9$ soft factors vary, so ratios of their products are $1+O(m^9\epsilon)$.
2. On any $|R|\le 2m$ every point probability is at most $2\cdot2^{-|R|}$. Delete all factors meeting $R$, leaving the bits of $R$ uniform and independent of the outside. Under the resulting law, the probability of any deleted hard violation is $O(m^9 p)$ by estimate 1 and the union bound. The product of the deleted soft factors is uniformly $1+O(m^9\epsilon)$. Hence its product with the hard indicators has expectation $1+O(m^9\epsilon)$, and is bounded above by the same estimate pointwise. Reweighting proves the claim. In particular (1) gives $\mathbb E U_C^2\le 4p\epsilon^2$ for every block, retained or deleted.
3. Suppose no factor for $C$ is present. For any $R\subseteq C$ each point probability on $R$ is $2^{-|R|}(1+O(m^9\epsilon))$. Repeat the deletion in estimate 2. Given any setting on $R$, every deleted block has at least $400\log_2 m$ bits outside $R$, so the probability of its violation is at most $2m^{-400}$ by estimate 1 on that outside. The same reweighting now gives both inequalities. Thus any nonconstant Walsh character supported inside such $C$ has expectation $O(m^9\epsilon)$.

## 2. Matching all the moments

Let $\rho_S(z)$ be the expectation of $\chi_S$ in the full law. For any set $D_0$ of at most $m+1$ coordinates delete every block factor meeting $D_0$ and denote expectation in the remaining law by $\mathbb E_0$. Let $F$ be the product of the deleted factors. It satisfies
$$
\mathbb E_0 F=1+O(m^9\sqrt p),\qquad
\mathbb E_0\left|F-1-\sum_{D\text{ deleted}}(U_D-I_D)\right|
=O(m^{18}p\epsilon^2).\tag{2}
$$
For the first bound telescope the product. Partial products are bounded by two and $\mathbb E_0|F_D-1|=O(\sqrt p)$ by estimates 1 and 2. For the second, the within-factor error $I_D U_D$ is small because $U_D(0)$ is minus the sum of coefficients assigned elsewhere but contained in $D$. Only shared subsets contribute, so $|U_D(0)|\le 2m^{17}m^{-400}$. To control the remaining terms, telescope the product and then each prefix minus one. The absolute error beyond first order in $F_D-1$ is at most twice the sum over distinct pairs $D,D'$ of
$$
(I_D+|U_D|)(I_{D'}+|U_{D'}|).
$$
Two hard violations have joint probability at most $2p m^{-400}$ by separation and estimate 1. Two soft factors have expected absolute product at most $4p\epsilon^2$ by estimate 2 and Cauchy–Schwarz. For the mixed term, estimate 2 on $D\cup D'$ bounds its expectation by twice its uniform expectation. Under uniform bits, conditioning on $x_D=0$ inflates the second moment of $U_{D'}$ by at most $2^{|D\cap D'|}\le p^{-1}m^{-400}$. Thus the mixed expectation is at most $2p\sqrt{2m^{-400}\epsilon^2}$. These bounds prove (2), also when starting with any subcollection.

We first record that in **any** of the product-weighted laws, for nonempty $S$,
$$
|\mathbb E\chi_S|\le m^{21}p.\tag{3}
$$
Induct on the number of retained factors. Choose $i\in S$ and take $D_0=\{i\}$. If there are no incident factors the expectation vanishes. Otherwise in the deleted law it vanishes, and by (2) we need only estimate the linear terms. Each hard term costs at most $2p$. In $\mathbb E_0\chi_S U_D$ the term $T=S$ costs at most $2m^8p$, and all others together cost at most $2\epsilon m^{21}p$ by induction on the nonempty symmetric differences and the sum of absolute coefficients in (1). There are at most $m^8$ incident factors and the normalizing denominator tends uniformly to one. This proves (3).

Now let $\varnothing\ne S\subseteq C$ and take $D_0=C$. Write $a_S$ for the number of blocks containing $S$. Since $C$ is independent and uniform after deletion, a linear term from $D$ vanishes unless $S\subseteq D$. If $S\subseteq D$, then
$$
\mathbb E_0 \chi_S I_D=\mathbb E_0 I_D=p(1+O(m^9\epsilon))
$$
by estimate 3, with exact value $p$ when $D=C$. In the soft terms the contribution of $T=S$ over all deleted factors is exactly $z_S$. All other contributions are bounded by $2m^9\epsilon m^{21}p$ as in (3). When $a_S=1$ these other contributions vanish, since only $D=C$ can contribute and all its bits are uniform. Together with (2) this gives
$$
\rho_S(z)=z_S-a_S p+
\begin{cases}
O(m^{18}p\epsilon^2)&a_S=1,\\
O(m^{30}p\epsilon)&a_S>1 .
\end{cases}\tag{4}
$$
The effect of the denominator is absorbed since $m^{O(1)}\sqrt p=o(\epsilon^2)$.

Update every parameter by
$$
z'_S=z_S-p/(1-p)-\rho_S(z).
$$
By (4) this preserves the box. It also preserves every zero-sum equation since $\sum_{\varnothing\ne S\subseteq C}\rho_S=-1$ by the hard constraint on $C$, and $(2^m-1)p/(1-p)=1$. Brouwer's theorem supplies a fixed point since the map is continuous. Its law has $\rho_S=-p/(1-p)$ on every nonempty subset of a block, as required for uniform nonzero block marginals.

If $S$ is contained in no block, choose $D_0\subseteq S$ of size at most $m+1$ contained in no block, taking all of $S$ if it has size at most $m+1$. Every linear term in (2) misses at least one of the uniform independent bits of $D_0$. Consequently $|\rho_S|=O(m^{18}p\epsilon^2)<p$.

## 3. The intersection inequality

For completeness let $g(S)=(2^m-1)\rho_S$ at the fixed point. Its uniform Walsh transform at $D$ equals $(2^m-1)$ times the mass of the assignment with support $D$, hence vanishes whenever $D$ misses a block. The function takes value $2^m-1$ at the empty set, $-1$ at every nonempty subset of a block and values of absolute value strictly below one elsewhere.

Apply the [spectral calculation in Section 1](../../results/posets-and-topology/r075-clique-intersecting-hypergraphs/PROOF.md) to the indicators of the two families. Their symmetric differences miss blocks, so Parseval and Cauchy–Schwarz give the claimed bound. In equality, the only nonzero Fourier coefficients of each family are indexed by subsets of blocks. Every inclusion-minimal member must be contained in some such index by restricting its multilinear indicator to that member. It also contains a block by cross-intersection, so is itself a block. Every member of the other family contains this block and equality in density forces all its supersets to occur. The same then holds in the first family.

## 4. Almost all patterns, uniformly in the size of the cyclic group

Let $B$ be a uniformly random $m$-subset of $\mathbb Z/n\mathbb Z$. As $m\to\infty$, uniformly for every $n\ge m$, the one-family conjecture holds with probability $1-o(1)$. The probability is over the pattern only. On the good event the bound holds for every intersecting family of the prescribed type.

Write $d=n-m$. First suppose $d<10^4\log_2 m$. With probability $1-o(1)$ all nonzero ordered differences of distinct elements of $D=B^c$ are distinct. Indeed a coincidence on four distinct elements or three distinct elements has at most $O(n^3)$ or $O(n^2)$ choices respectively, by solving for a term with coefficient one. With two distinct elements only a difference of order two is possible, with at most $n$ choices. An indicated $j$-set lies in $D$ with probability at most $(d/n)^j$. The union bound therefore gives $O((d^4+d^3+d^2)/n)=o(1)$.

Take complements of all members of the family. Every pairwise union must lie inside a translate of $D$, and any two distinct translates overlap in at most one point. If one member has size at least two, its containing translate is unique, so all members lie in this translate. Otherwise fixing one singleton, if present, there are at most $d(d-1)$ possible other singletons by taking differences. Thus for $d\ge1$ the family has at most $2+d(d-1)\le 2^d$ members. For $d=0$ only the empty complement is possible.

Next let $d\ge10^4\log_2 m$ and $n\le m^3$. For each nonzero shift $h$ the deletion count is the same for $B$ and its complement. Use the smaller of the two, of size $s=\min(m,d)$. The count has expectation $s(n-s)/(n-1)\ge s/2$. Exchanging one selected and one unselected element changes the number of internal directed shift edges by at most two, and hence changes the deletion count by at most two. Exposing a sample without replacement gives a martingale with increments bounded by two, by coupling any two choices for the next element via a transposition of the remaining population. Since $400\log_2 m\le s/4$ for large $m$, Azuma's inequality bounds the probability of too few deletions by $e^{-s/128}$. Summing over shifts suffices.

Finally if $n>m^3$, failure for a shift gives more than $3m/4$ internal directed shift edges for large $m$. Their underlying multigraph has maximum degree two, so greedy selection gives $j=\lfloor m/4\rfloor$ disjoint edges. Summing over shifts and possible selections gives probability at most
$$
n\cdot n^j(m/n)^{2j}=n(m^2/n)^j=o(1).
$$
In the last two regimes apply the theorem. The small-complement argument only establishes the one-family inequality. We make no uniqueness assertion for that argument.
