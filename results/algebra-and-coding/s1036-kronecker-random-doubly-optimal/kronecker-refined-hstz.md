# A simultaneous optimal split square at every sufficiently large integer

For $n$ sufficiently large, put $N_i=i(i+1)/2$, let $m$ be the largest integer with $N_m\le n$ and $N_m\equiv n\bmod 2$, and write $q=(n-N_m)/2$. Then $q\le 2m$ for large $m$ (the next triangular number of the same parity has index at most $m+3$). Use the self-conjugate partition
$$
 D=(m+q,m-1,m-2,\ldots,2,1^{q+1})\vdash n.
$$

**Theorem.** For every sufficiently large integer $n$, $S^D$ has both symmetric and exterior square occurrences for every output partition of $n$ except $(n)$, $(n-1,1)$, $(n-2,2)$, which occur only in the symmetric square, and $(1^n)$, which occurs in exactly one of the two parts.

This proves the sufficiently-large-$n$ version of [Bessenrodt–Bowman, Conjecture 10.3](https://archive.numdam.org/item/10.5802/alco.294.pdf#page=36), including their simultaneous assertion. No verification for all remaining integers $n\ge10$ is claimed. Their closing observation about an arbitrary self-conjugate source optimal for the alternating square also follows: the ordinary square contains trivial and sign, is invariant under transposing outputs, and already contains the conjugates of $(n-1,1)$ and $(n-2,2)$ for $n\ge10$. This is a different issue from mere universal occurrence in the ordinary square, or both-sign positivity on a density-one set of outputs as in [Nwabuisi, Theorem 5.9](https://hexagonmath.org/pdf/2612.02414v1#page=42).

## 1. Inputs and operations

Say a source supplies a partition if it occurs in its ordinary tensor square, and supplies it doubly if it occurs in both flip signs. We use these companion results.

* [**The two halves of every staircase square**](../s0047-bessenrodt-bowman-split-kronecker-squares/kronecker-refined-all.md), §§1,7 and its theorem for $\rho_j=(j,j-1,\ldots,1)$. A strict row cut on the reflected cyclic square supplies outer induction of reflected cyclic factors, equivariantly for the flip. Individual distinct rows therefore supply their Young permutation module in the positive sign. When **adding** outputs componentwise, one may combine their sources by componentwise sum or by sorted row union. Flip signs multiply by the highest-weight polynomial argument; thus in such a combination only one component need supply its output doubly, provided all others supply theirs. Transposing a source leaves both signs unchanged.
* [**A uniformly random self-conjugate partition has universal tensor square**](kronecker-random-universal.md), deterministic theorem: a sequence $E=E'\vdash n_1\to\infty$ with $\Gamma(E)=\max_i i(E_i-E_{i+1})=O(\sqrt{n_1})$ eventually supplies every output in the ordinary square. We require this only for sparse symmetric row-and-column deletions from $D$. Equivalently, $\Gamma(E)$ bounds the size in boxes of each packet of equal rows, by self-conjugacy.
* [**A uniform Kronecker support region for sources of bounded row multiplicity and gap**](kronecker-horn.md), §§1–2: (i) ordinary outer induction of a list of types with all heights $\le A$ and widths $\le B$ supplies every partition of their total size $R$ with height $H$ and width $W$ satisfying $3AW+2BH\le R$; (ii) in the reflected cyclic square of a band of $a\ge64$ rows of length $\le J$ and spread $\Delta$, if $a^3\le J$, some type has height at most $a^2$ and width at most $64J/a+2a\Delta$.

We identify a target $\lambda$ with its multiset of columns. Taking disjoint groups of columns means decomposing the partition as a componentwise sum. In the source take distinct row indices $I$ all with $d_i=D_i\le m/4$. The same columns have the same lengths, and the two selections of cells are disjoint, since all selected indices exceed $m/4$. Remove these rows and then these columns, leaving $D_1=D_1'$. Write $E$ for the selected row lengths as a partition. Thus if two disjoint target packets of size $R=|E|$ are supplied by $E$, and $D_1$ supplies the remaining columns, then $D$ supplies the whole target, doubly if any one supply is double. Indeed the removed columns are $E'$ as a source, and we undo that deletion by componentwise sum, then undo the row deletion by row union.

Below $R=o(m^2)$ and no run of selected indices has length more than 20. Thus $|D_1|\sim m^2/2$ and
$$
 \Gamma(D_1)\le21\Gamma(D)\le63m.                                     \tag{1}
$$
In fact the column deletion sends lengths to lengths by a nondecreasing 1-Lipschitz integer map fixing zero. A drop in the retained row list is bounded by the sum of at most 21 old consecutive drops at indices at least as large as the new row index, including for the final drop to zero. This proves (1), and the cited deterministic result supplies any residual output ordinarily. Uniformity over our choices follows equivalently by taking any sequence of failures.

## 2. A signed narrow-target lemma for the residual

We will also need double occurrence in a special residual case. Suppose $L=L'\vdash n_1\sim m^2/2$ satisfies (1), its first two rows are distinct singletons, and its bottom packets are one row of length 2 and $q+1$ rows of length 1, with $0\le q\le 2m$. Assume these groups are disjoint and $L_1\le 3m$. Then $L$ supplies **doubly** every $\xi$ with
$$
 2\le \xi_1\le .004m.
$$

**Proof.** Group equal-height columns of $L$ into packets. Let $M$ be the permutation module of ordered allocations $R$ of labels to the packets, with only the packet sets specified. For each refinement $r$ of $R$ into the prescribed column sets take the unit real column polytabloid $x_r$ in $S^L$, determined up to sign. Then
$$
 M\longrightarrow (S^L)^{\otimes2},\qquad R\longmapsto\sum_{r\prec R}x_r\otimes x_r
$$
is injective. For a fixed allocation $R_0$, fix a refinement $r_0$ and use a test pair of row tabloids $U,V$ which give the labels of each column of $r_0$, of height $a$, the respective row indices $1,\ldots,a$ and $a,\ldots,1$. Pair against $U\otimes V$ in the row tabloid realization. A contributing $r$ must use each of $1,\ldots,a$ in each of $U,V$ on every height-$a$ column. Its row-index sum over that column is therefore $a(a+1)$ for the two tabloids combined. But a label from an original height-$b$ column has combined index $b+1$. Longest columns force only longest labels, and repeating proves $R=R_0$. All nonzero terms have the same sign: within each contributing column the two assignments are reversals of one another. The reference term is nonzero, proving injection even when heights repeat.

As in §2 of the staircase proof, take a real orthogonal sign intertwiner $J$ and apply it in the second layer. This gives an injection of $M\otimes\epsilon$. For the pairing against flip, a nonzero entry between allocations $R,S$ requires some two refinements to be column-transversal, by the common-transposition test. In that case the incidence matrix is the Ferrers matrix of $L$, because a binary matrix with row lengths $L_i$ and column lengths $L_i'=L_i$ attains the upper bound $\sum_i\min(k,L_i)$ in every initial $k$ columns. In particular every bottom label of $R$ (column height at most 2) is in the first two columns of $S$.

Select the trivial type over the union of the first two columns, all middle packet modules, and the type $\tau=(q+2,1)$ on the union of the two bottom packets. The latter occurs in $h_2 h_{q+1}$ by Pieri. As in the staircase proof, sum over allocations to the three groups. Pairing this submodule with itself across flip is zero: in any possibly contributing block the permutations of the bottom label set on the row side act on the other side trivially, whereas the row side has type $\tau$. Hence both flip projections are injective on the selected twisted submodule.

Finally $\xi'$ contains $\tau$ since it has at least two rows and first row $\ge n_1/(.004m)>q+2$. Any skew constituent of $\xi'/\tau$ has height at most $.004m$ and size $n_1-q-3$. Hence it dominates the packet sizes in the middle and the merged top size: each is at most $63m$, and $.004m\cdot63m<n_1-q-3$ eventually. Young's rule proves the desired occurrence before twisting, so $\xi$ itself occurs doubly. $\square$

## 3. Two equally weighted packets of short columns

Suppose at least $.001m$ columns of $\lambda$ have heights in $[3,1000m]$. We will select two disjoint packets, both supplied doubly by the same $E$ from §1, allowing completely arbitrary residual columns.

By dyadic pigeonholing there is a bucket of heights in $[h,2h)$, $3\le h\le1000m$, with $\gtrsim m/\log m$ entries (start at 3 and double). Sort them and pair consecutive entries disjointly. The sum of the differences is at most $h$; thus at least a constant fraction have differences $O(\log m)$. Match pairs having equal difference, losing at most $O(\log m)$ pairs. Each match $(a,a+d),(b,b+d)$ supplies the two equal-weight pairs $(a,b+d)$ and $(b,a+d)$. Keep enough matches to get two packets of equal weight $R$ and of equal width
$$
 B_0=2\lfloor m^{.9}/2\rfloor,\qquad B_0 h\le R\le 2 B_0 h.
$$
In particular $R=o(m^2)$.

We can select $E$ with distinct row lengths containing the consecutive triple $4,3,2$, all lengths at most $2j$ with $j\asymp\sqrt R=o(m)$, internal gaps at most 5 and no run of more than 20 consecutive selected lengths. Here is an explicit choice. Take $2,3,4$ and all even lengths $6,\ldots,2j$, adding 5 also when $R$ is even. The total is $j(j+1)+c$, with $c=3$ for odd $R$, $c=8$ for even $R$. Take $j$ least reaching $R$. The even excess $e$ is between 0 and $2j-2$. If $e\ge6$ remove the length $e$. For $e=2$ remove 6 and 14 and insert 7 and 11; for $e=4$ remove 6 and 16 and insert 7 and 11. These choices work for all sufficiently large $R$ and have the asserted bounds. All these row lengths are singletons of $D$ and correspond to consecutive indices in reverse order when consecutive.

The reflected cyclic square of the triple $4,3,2$ supplies $(7,1,1)$ doubly. The symmetric occurrence uses the individual row cuts; the exterior one follows from $(5,1,1)$ of the top pair, by the full two-row cyclic result and [Bessenrodt–Bowman, Theorem 7.11](https://arxiv.org/pdf/2202.03066#page=28), and the trivial last row. Each target packet contains $(7,1,1)$. Choose any constituent $\eta$ of the skew remainder. Its height is at most $2h$, width at most $B_0$, and size $R-9$. It suffices to supply this type in the remaining reflected cyclic square; the triple is at the bottom, separated by a strict drop.

* For $h\le m^{.8}$ the product $2h\cdot 2j$ is $o(R)$ because $h/B_0=o(1)$. Thus $\eta$ dominates the remaining row lengths, and individual row cuts supply it.
* For $h>m^{.8}$ divide the remaining rows into consecutive bands of heights $a\asymp j^{1/3}$ with $a^3\le 2j$, for example groups of $\lfloor j^{1/3}/3\rfloor$ rows with a final undersized remainder appended to the preceding group. There are $\asymp j$ rows, and spreads are $O(a)$. The narrow-band result of §1 gives one cyclic constituent per band of height and width $O(j^{2/3})$. In the outer-induction criterion the cost is $O(j^{2/3}m)=o(R)$, since $R\gtrsim m^{1.7}$ and $j\asymp\sqrt R$. Thus these choices also supply $\eta$.

This proves both double supplies, and (1) with §1 gives double occurrence of the whole target.

## 4. All cases

Handle the exceptional outputs first. The sign multiplicity is one by self-conjugacy. The one-row shape and $(n-1,1),(n-2,2)$ can occur only symmetrically by the multiplicity-free restriction argument in §7 of the staircase proof; they do occur by (1) with no deletions. For all other two-row targets use the row-union of $\rho_4$ and the remaining rows, subtracting $(7,3)$ for second part 3 or 4 and $(5,5)$ for larger second part as in that proof. These two types occur doubly at $\rho_4$, and the remaining two-row target dominates the remaining equal-row packet sizes since all are $O(m)$ while its size is $n-10$. Thus it is supplied by the cut argument. The sign-preserving semigroup property gives both signs.

Now let $\lambda$ have at least three rows, width at least two. Write $s=\lambda_1-\lambda_2$, the number of singleton columns.

* If $s\ge8m$, delete the first row and then the first column of $D$, leaving exactly $\rho_{m-2}$. These two source pieces, a row of length $m+q$ and a column of length $m+q-1$, supply the same numbers of singleton output columns via the trivial type. The residual output still has at least three rows and width at least two, so is supplied doubly by the staircase theorem. Undo the two deletions by the semigroup property as in §1 (here the row and column had one common cell, counted only with the row).
* If at least ten columns have height two, take the indices of rows of lengths $4,3,2,1$, selecting index $m$ for the last. Both removed sources of §1 are staircases $\rho_4$ up to transposition. Each supplies $(5,5)$ doubly; use (1) for the residual.
* If the hypothesis of §3 holds, it settles the problem.

We can thus assume $s<8m$, fewer than ten columns of height two, and fewer than $.001m$ of heights from 3 through $1000m$. At most $n/(1000m)\le .001m$ columns are taller. Hence $\lambda_2\le .002m+10$.

If $s\le500$, make no deletion. Otherwise take $R=\lfloor(s-1)/2\rfloor\ge250$. Select 20 distinct lengths at least 3 and at most $m/4$ totaling $R$. Indeed the first 20 such lengths sum to 250, and one can add $\lfloor(R-250)/20\rfloor$ to each and 1 to the last $(R-250)\bmod20$; the largest is at most $m/5+23$. Use §1 with these row indices and the two trivial types, removing $2R$ singleton columns. In either case the residual target has width at most $.002m+510\le .004m$ and at least two, since if we made deletions at least one singleton column remains.

The residual source $D_1$ satisfies §2. Indeed the bottom lengths 1 and 2 have not been touched; all other small retained lengths are unchanged and large ones remain large. Its first three row lengths have all been reduced by exactly the number of selected indices, as every selected column has height at least three. In particular the first two are still distinct singleton lengths. The bound (1) applies. Thus the residual is supplied doubly. This proves the theorem.
