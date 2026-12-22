# The two halves of every staircase square

Write $\rho_m=(m,m-1,\ldots,1)$, $N=N_m=m(m+1)/2$ and $V_m=S^{\rho_m}$, over $\mathbb C$. The terms *symmetric* and *alternating* refer to the eigenspaces of the flip on the **two tensor factors**, not to the parity of the acting permutations.

**Theorem.** For every $m\ge1$, every $S^\lambda$, $\lambda\vdash N$, occurs in **both** $\operatorname{Sym}^2 V_m$ and $\bigwedge^2 V_m$, with precisely these exceptions:

* $(N),(N-1,1),(N-2,2)$, when partitions, occur only in the symmetric square;
* $(1^N)$ occurs only in the alternating square if $m\equiv 2\pmod4$, and only in the symmetric square otherwise;
* at $m=3$, $(2,2,2)$ occurs only in the symmetric square.

This is [Bessenrodt–Bowman, Conjecture 10.2](https://arxiv.org/pdf/2202.03066#page=33), not their Conjecture 10.3. [V. Nwabuisi, Hexagon 2612.02414v1, Theorems 1.2 and 5.9](https://hexagonmath.org/pdf/2612.02414v1#page=4) already gives both signs on one common density-one family, more precisely for source and output each having at most $cN^{2/3}$ boxes outside the square of side $\lceil N^{.51}\rceil$, in sufficiently large degree. The proof here needs no asymptotic input: the cyclic induction is initialized at $m=8,9$ by a short reproducible finite calculation. Its key step is orthogonality under a transversal incidence operator, using two disjoint groups of colors.

## 1. Flip-compatible staircase cuts

Use the cyclic construction of [OpenAI, Theorem 3.1](https://mathcommunity.github.io/oai-math-revised/papers/A-Cyclic-Polytabloid-Proof-of-Saxls-Conjecture-September-24-2026/paper.pdf) and [Slonim, arXiv:2612.02906, Lemmas 1.2 and 4.1–4.3](https://arxiv.org/pdf/2612.02906#page=5). For a straight shape $\theta$, let $W(\theta)$ be the span under diagonal relabeling of $e_p\otimes e_q$ with $e$ denoting a column-antisymmetrized polytabloid and $q$ obtained by reflecting each row of $p$. This module is flip-stable: reflection is an involutory relabeling interchanging the two generating polytabloids. Put $W_m=W(\rho_m)$, $Y_{m,s}=W((m,\ldots,m+1-s))$.

We use the following facts.

1. $W_m$ contains every ordinary irreducible of $S_{N_m}$, with no assertion about its sign.
2. For $1\le s<m$ there is a surjection
   $$
   W_m \longrightarrow \operatorname{Ind}(Y_{m,s}\boxtimes W_{m-s}),
   $$
   with induction from the evident Young subgroup. Thus $s=1$ contributes a trivial representation on $m$ letters. For $s=2$ the factor $Y_{m,2}$ is the **full** square of $S^{(m,m-1)}$; it contains every partition of $2m-1$ with at most four rows.
3. These surjections commute with flip, acting on the right as the product of the two flips. Indeed the projection keeps a tabloid pair only if the two label sets above the cut coincide; then separate top and bottom in both tabloids. A common label set in the two generating polytabloid expansions must be the original one: if it changes, a positive number of labels from below enter the top in place of labels from above. In either tableau the number of entering labels equals the number leaving in each column, because column permutations preserve those totals. Hence the sums of column numbers agree for entering and leaving in each tableau. But the sum of the two column numbers of each label is its original row length plus one, strictly smaller for entering labels. This proves the claim and also gives the same projection between two consecutive groups of rows of any strictly decreasing shape. For the common original label set the vertical column permutations factor separately, giving the indicated tensor of generators; its relabelings span the induction.

Thus if $c^\lambda_{\nu,\eta}>0$ and the two factors supply $\nu,\eta$, with **at least one** supplied in both signs, then $W_m$ supplies $\lambda$ in both signs. This follows by semisimplicity, since the ordinary occurrence in the other factor can be chosen in some eigenspace. Here and below $c$ denotes a Littlewood–Richardson coefficient. One useful elementary choice in $\lambda/\nu$ is the partition $\eta$ whose columns are the nonzero skew column lengths sorted in decreasing order. Indeed fill each skew column downwards with $1,2,\ldots$; row weak increase follows from the skew tops and the lattice-word property holds columnwise in every reading prefix.

## 2. A submodule which survives both flips

View the Young permutation module $M^{\rho_m}$ as functions on tabloids $r$, i.e. labelings by colors $1,\ldots,m$ with multiplicities $m,m-1,\ldots,1$. Use real orthogonal models and complexify. For each $r$ choose a unit polytabloid $x_r$ whose **column** sets are the color blocks of $r$; it is unique up to sign. Write $\epsilon$ for the sign character and take an orthogonal intertwiner $J$ satisfying $Jg=\epsilon(g)gJ$ on $V_m$, which exists by self-conjugacy and real absolute irreducibility. Then $J^2=\delta_0 I$ for $\delta_0=\pm1$.

Slonim's injection ([Lemma 4.1 and §5](https://arxiv.org/pdf/2612.02906#page=6)) may be written
$$
 I:M^{\rho_m}\otimes\epsilon\hookrightarrow W_m,\qquad
 I(r\otimes1)=x_r\otimes Jx_r .
$$
Indeed at the generating tabloid his second vector is the nonzero sum of the reflected polytabloid over the column subgroup fixing $r$, and the invariant line for that subgroup has dimension one by Young's rule $K_{\rho_m,\rho_m}=1$. The line is spanned by $Jx_r$. Equivariance then identifies the two maps up to one nonzero scalar; the choices of signs cancel.

Let $F$ denote flip and $A$ the symmetric adjacency matrix on tabloids, with $r\sim s$ if each block of $r$ meets each block of $s$ in at most one label. Then
$$
  I^* F I = \text{constant}\cdot A.
$$
Indeed its real matrix entry is $\delta_0\langle Jx_r,x_s\rangle^2$. A transposition internal to a block in both tabloids forces this pairing to vanish, since it fixes $Jx_r$ and negates $x_s$. Otherwise the color incidence matrix is uniquely $1_{i+j\le m+1}$: the longest row meets every column once, and one repeats after removing this row and the exhausted column. Such pairs form a single orbit under relabeling, giving the same squared pairing.

Take $2\le j\le m/2$. Group the colors into the first $j$ (top), the middle $m-2j$, and the last $j$ (bottom). For each fixed allocation of label sets to these three groups, select the tensor subspace of the three permutation modules consisting of:

* the sum of all isotypic components with **fewer than $j$ rows** on the top label set;
* the whole middle module;
* the component indexed by the hook $\mu=(C+1,1^{j-1})$, $C=\binom j2$, on the bottom label set.

Their direct sum over allocations is a submodule $X_j$ of $M^{\rho_m}$; the hook occurs since it dominates $\rho_j$. For any two allocations, restrict $A$ to their block of matrix entries, with $r$ the row index and $s$ the column index. A nonzero entry requires the bottom label set $B$ of $r$ to lie in the top label set of $s$ by the Ferrers incidence matrix. In this case the block intertwines $S_B$, since simultaneous relabeling by that subgroup preserves both allocations. On the $s$ side only partitions of length less than $j$ can occur on $B$ by restriction from its top group; on the $r$ side only the $j$-row $\mu$ occurs there. Thus the pairing of the selected subspaces under $A$ vanishes for every pair of allocations.

It follows that $\langle Iv,FIv\rangle=0$ for every $v\in X_j\otimes\epsilon$. Both flip projections $(1\pm F)I/2$ are injective on this space. By Young's rule and induction, $W_m$ therefore supplies $\lambda$ in both signs whenever $\lambda'$ occurs in
$$
 s_\mu s_\eta h_{m-j} h_{m-j-1}\cdots h_{j+1},                         \tag{1}
$$
where $\eta$ has fewer than $j$ rows and dominates $(m,m-1,\ldots,m+1-j)$. An empty run of $h$'s means 1.

## 3. A numerical criterion

Put $T_k=km-\binom{k}{2}$ and suppose $\mu'=(j,1^C)\subseteq\lambda$. Set $z_i=\lambda_i-\mu'_i$, $G(t)=\sum_i\min(t,z_i)$. A sufficient criterion for (1) with some allowed $\eta$ is
$$
 \begin{split}
 G(t)&\ge T_t &&(1\le t<j-1),\\
 G(t)&\ge T_{t+1} &&(j-1\le t\le m-j-1).                              \tag{2}
 \end{split}
$$

To see this, assign the colors $1,\ldots,m-j$ with counts $m,m-1,\ldots,j+1$ to columns of heights $z_i$, so each column gets distinct colors and at most $j-1$ of its colors belong to $1,\ldots,j$. For a subset consisting of $a$ top and $b$ middle colors, the cut condition is
$$
 \text{total demand of these colors}\le G(\min(a,j-1)+b).
$$
Indeed use an integral flow network from the source to color vertices with the prescribed capacities, from each color to each column with unit capacity, through a gate of capacity $j-1$ for the top colors at that column, and from each column to the sink with capacity $z_i$. Having fixed the source-side colors, every column has minimum cut cost $\min(z_i,\min(a,j-1)+b)$ in its branch. For $a=j$ the condition follows from the second line of (2), and for $a<j$ use demand $\le T_{a+b}$. Total capacity is the required total $N-N_j$. Thus the assignment exists.

Write $x_i$ for the top load at each column. Let $\delta$ be the sorted-column constituent of $\lambda'/\mu$, and let $\eta$ have sorted column heights $x_i$. Clearly $\eta\subseteq\delta$, $\ell(\eta)\le j-1$, and its first $t$ row sizes sum to $\sum_i\min(t,x_i)$, at least the demand of the first $t$ top colors. In particular $\eta$ dominates the prescribed top shape. Matching the $x_i$ in decreasing order to the $z_i$ in decreasing order can only **increase** the sums $\sum_i\min(t,z_i-x_i)$: exchanging an inverted pair balances its two nonnegative differences, preserving their sum. Before sorting these sums already bound the demand of the first $t$ middle colors. Hence the sorted-column constituent of $\delta/\eta$ dominates the middle content. By Young's rule and §1 this places $\delta$ in the product of $s_\eta$ and the middle factors, and then $\lambda'$ in (1).

## 4. All narrow cases

Suppose $m\ge10$, $2\le w=\lambda_1\le m-1$ and $s_4=\lambda_1+\cdots+\lambda_4\le 2m-1$. Write $H=\ell(\lambda)$. We prove (2).

Let $j_0$ be the smallest integer with $\binom{j_0}2\ge m$, except set $j_0=5$ when $m=11,12$. Put
$$
 j=\min\left(j_0,w,m-\lambda_2,\ \max\{k:1+\tbinom k2\le H\}\right),\qquad C=\binom j2.
$$
Here $2\le j\le m/2$: $\lambda_2\le m-2$ by the first-four bound; $j_0\le m/2$ follows directly (for $j_0\ge7$, $m\ge\binom{j_0-1}2+1\ge 2j_0$). This choice gives $\mu'\subseteq\lambda$. All $z_i\le m-j-1$: for the first two use $w\le m-1$ and $\lambda_2\le m-j$, for the third use the same second-row bound if $j\ge3$ and $\lambda_3\le(2m-1)/3$ if $j=2$, and thereafter use $\lambda_4\le\lfloor(2m-1)/4\rfloor$.

First let $j-1\le t\le m-j-1$.

* If $\lambda_4\le t$, there are at most three terms with $z_i>t$. With $d=m-j-1-t$,
  $$
  N-N_j-G(t)\le3d\le d(2j+d+1)/2=N-N_j-T_{t+1}.
  $$
* If $\lambda_4\ge t+1$, put $R(k)=\sum_i\min(k,\lambda_i)$. At $k=t+1$,
  $$
  R(k)\ge k\left(4+\frac{N-(2m-1)}{\lfloor(2m-1)/4\rfloor}\right)\ge(m+2)k.
  $$
  Indeed the four largest rows contribute $4k$ and each subsequent row contributes at least $k\lambda_i/\lfloor(2m-1)/4\rfloor$. With $D=\#\{i>C+1:\lambda_i>t\}$,
  $$
  G(t)\ge R(t+1)-j-C-D\ge T_{t+1}+j-D.
  $$
  The loss is at most $j$ in row 1, one in each of the next $C$ rows and one in each counted tail row. Thus $D\le j$ suffices. If $C\ge m$ and $D>0$, then rows 2 through $C+2$ already contribute $(C+1)t\ge mt\ge T_{t+1}$.

  It remains here to handle $C<m$, $D>j$. The height constraint on $j$ cannot then be binding, since $H>C+j+1$. Nor can $j=m-\lambda_2$, since this would force $s_4\ge 2(m-j)+2j$. If $j=j_0$ with $C<m$ we must have $m=11,12$ and $j=5$, whence $D\le\lfloor N/5\rfloor-11\le4$. Thus $j=w$, $t=j-1$, $\lambda_4=j$ and $m\ge2j+1$. The only columns of height $z_i>t$ are unshaved rows of length $j$. Their number is bounded by
  $$
  \lfloor N/j\rfloor-C-1\le N_{m-j}-N_j.
  $$
  Indeed $\lfloor N/j\rfloor+j-1\le N_{m-j}$ holds at $m=2j+1$ for $j\ge4$ and at $m=10$ for $j=2,3$, then persists on incrementing $m$. This proves $G(j-1)\ge T_j$.

For the smaller $t$, concavity of $G$ with $G(0)=0$ reduces the task to $G(j-1)\ge m(j-1)$. This follows from $T_j$ if $C\le m$. When $C>m$ necessarily $j=j_0$ and $C<m+j$. If $\lambda_4\ge j$, the preceding estimates give $G(j-1)\ge T_j+j$ when $D=0$, or at least $(C+1)(j-1)$ otherwise. If $\lambda_4<j$ we have
$$
 G(j-1)\ge N-N_j-3(m-2j)\ge m(j-1).
$$
For the last inequality twice the surplus is $m^2-(2j+3)m-j^2+11j$, nonnegative for $j=6,m\ge13$, $j=7,m\ge16$, and for $j\ge8$ by $m\ge\binom{j-1}2+1\ge3j-2$. This finishes the proof of (2).

## 5. Induction above two rows

**Lemma.** If $m\ge8$ and $\lambda\vdash N_m$ has height $H\ge3$, then $W_m$ supplies both signs except possibly for the sign partition and the critical hook $(m,1^{N_m-m})$.

The two bases $m=8,9$ are proved in §8. Let $m\ge10$ and induct. Use $w=\lambda_1$, $s_i=\sum_{a\le i}\lambda_a$. Width one is excluded, and §4 handles $w\le m-1,\ s_4\le2m-1$ (pad by zeros as needed).

**A single-row cut.** If $w\ge m$, delete a horizontal strip of size $m$. The possible residual widths fill the integer interval
$$
 [\max(w-m,\lambda_2),\,\min(w,w-m+\lambda_2)].
$$
Indeed select $m$ columns, varying the count of height-one columns, always selecting rightmost columns within any equal-height group. If $H=3$, then $w>m$ by size; choose the rightmost $m$ columns, leaving height three, which excludes both bad shapes at the next level. Otherwise the remaining height is always at least three. When $w>m$ one can avoid widths 1 and $m-1$: if $\lambda_2\ge m$ simply retain width $w$, and otherwise the interval contains at least two consecutive integers. At $w=m$ the residual is $(\lambda_2,\lambda_3,\ldots)$. This avoids the two excluded shapes at level $m-1$, except if $\lambda$ itself is critical or if $\lambda=(m,m-1,1,\ldots,1)$. Defer the latter to the next case. In all other cases induction and the one-row cut apply.

**A two-row cut.** It remains that $w\le m-1$ with $s_4\ge2m$, or that $\lambda=(m,m-1,1,\ldots,1)$, which also satisfies $s_4\ge2m$. In both cases $H\ge7$, since $N/(m-1)>m/2+1$ in the first case. Put $E=N-H$. Choose $\nu\subseteq\lambda$ of size $2m-1$ and exactly $t=4$ rows, except use $t=3$ if $s_3\ge 2m-1$ and $E=3m-8$. Such subshapes exist by reducing the first $t$ rows without removing their first column. Use the sorted-column constituent $\eta$ of $\lambda/\nu$. Its height is at least $H-4\ge3$.

If $\eta$ is either excluded shape at level $m-2$, then $H\ge\ell(\eta)\ge N_{m-2}-(m-3)$, hence $E\le3m-4$. In this case the remaining first column of height $H-t$ is longest: every other column has length at most $\lambda'_2\le4+E-(s_4-4)\le m+4<H-4$. So the number of boxes outside the first column of $\eta$ equals
$$
 E'=E-(2m-1-t).
$$
At $t=3$ our rule gives $E'=m-4$, neither 0 nor $m-3$. At $t=4$, one has $E\ge s_4-4\ge2m-4$, so $E'\ge1$. The only remaining risk is $E'=m-3$, i.e. $E=3m-8$ and $s_3<2m-1$. In that case choose the four-row $\nu$ to take the first two rows entirely. This is feasible because $\lambda_1+\lambda_2\le2m-3$ and $s_4\ge2m$. The remaining columns number at most $\lambda_3\le(2m-2)/3<m-2$, so the critical hook cannot occur. Induction now applies, and $Y_{m,2}$ supplies $\nu$ by §1. This proves the lemma.

## 6. The critical hook in the full square

We need not prove this case for the cyclic submodule. For $0\le r\le m-1$ let $g_r$ denote the ordinary multiplicity in $V_m^{\otimes2}$ of the hook $(N-r,1^r)$, equal also to the multiplicity of its conjugate by self-conjugacy of the source. Set $g_{-1}=0$. With $X_\alpha=S^{\rho_m/\alpha}$ a skew Specht module, put $P(X)=\langle X,X\otimes\epsilon\rangle$ for the character inner product in the appropriate degree. Then
$$
 A_r:=g_r+g_{r-1}=\sum_{\substack{\alpha\subseteq\rho_m\\|\alpha|=N-r}}P(X_\alpha).
$$
Indeed induce $\mathbf1_{N-r}\boxtimes\epsilon_r$ and apply Pieri, or restrict the two tensor factors and pair equal left labels.

We claim $A_r\ge(m-r+1)A_{r-1}$ for $1\le r\le m-1$. At an old diagram with $r-1$ removed cells at least $m-r+1$ original staircase corners still remain. Removing any one adds an isolated singleton to the skew diagram, changing $X$ into $UX$, where $U$ is induction with one trivial letter. Let $D$ be its branching adjoint. They commute with the respective sign twists and $DU=I+UD$ by branching. If the old skew diagram has $u$ isolated cells then $X=U^uY$ by skew factorization, so $DX\ge uU^{u-1}Y$ in character order when $u\ge1$. Hence
$$
 P(UX)=P(X)+\langle DX,DX\otimes\epsilon\rangle\ge(u+1)P(X),
$$
since pairing the bound on $DX$ with $DX\otimes\epsilon$ gives $uP(X)$ by adjunction. Each child has exactly $u+1$ parents by the prescribed operation: the isolated cells are precisely the original staircase corners that can be restored. Indeed being isolated forces both rightmost and bottommost in the original diagram and having all left and upper neighbors in the retained diagram. Other isolated cells are unaffected by the operation. Divide each child's contribution by its number of parents and sum. In particular $A_0=1$, $A_{m-1}\ge m!$ and $g_{m-1}\ge A_{m-1}-A_{m-2}\ge m!/2$.

Now let $b_r$ be the trace of flip on the multiplicity space of the **conjugate** hook, and $b_{-1}=0$. The trace $b_r+b_{r-1}$ is the trace on the multiplicity space for $\epsilon_{N-r}\boxtimes\mathbf1_r$ on restriction. In the two restricted factors the left labels must be conjugates, the right labels equal. Non-self-conjugate left labels come in interchanged summands contributing zero. For equal left labels $\alpha=\alpha'$ and equal right labels $\beta$ the two pairing lines have absolute flip trace 1 and flip on the two multiplicity factors has trace $c^{\rho_m}_{\alpha,\beta}$. Therefore
$$
 |b_r+b_{r-1}|\le\sum_{\substack{\alpha=\alpha'\subseteq\rho_m\\|\alpha|=N-r}}\sum_{\beta\vdash r} c^{\rho_m}_{\alpha,\beta}.
$$
Each Littlewood–Richardson coefficient is at most $f^\beta$ by the lattice reading word. To estimate the sum over all $0\le r\le m-1$, write $d=\lceil m/2\rceil$ for the Durfee size of $\rho_m$. Any self-conjugate $\alpha$ is determined by its diagonal arms. If it has $d-c$ diagonal cells, encode it by the $d$ nonnegative decreases of the staircase arms $m+1-2i$, using $-1$ for each missing arm in $\alpha$. The total of these decreases is $(r+c)/2\le(m-1+d)/2$. The total number of $\alpha$ is thus at most
$$
 \binom{d+\lfloor(m-1+d)/2\rfloor}{d}\le2^{5m/4+1/4}.
$$
By Cauchy–Schwarz and the regular representation, $\sum_{\beta\vdash r} f^\beta\le2^{(m-1)/2}\sqrt{(m-1)!}$. Therefore
$$
 |b_{m-1}|\le\sum_{r=0}^{m-1}|b_r+b_{r-1}|
 \le 2^{7m/4}\sqrt{(m-1)!}<m!/2\quad(m\ge28);
$$
the last bound holds at 28 and its ratio decreases thereafter.

For $8\le m\le27$ the following short exact bound, evaluated in the companion verifier, is less than $m!/2$. Missing $c$ diagonal hooks cost
$$
 D_c=\sum_{i=d-c+1}^d(2(m+1-2i)+1)=c(2c+(-1)^m).
$$
For each $r$ and $0\le c<d$ with $u=(r-D_c)/2$ a nonnegative integer, bound the number of $\alpha$ by the number $\binom{d-c-1+u}u$ of arm-decrease lists for the remaining $d-c$ cells. The case $c=d$ would give an empty $\alpha$ and cannot occur. Multiply this bound by $\sum_{\beta\vdash r}f^\beta=I_r$, the involution number by Robinson–Schensted, and sum over $0\le r<m$ and the indicated $c$. Here $I_0=I_1=1$, $I_r=I_{r-1}+(r-1)I_{r-2}$. Thus $|b_{m-1}|<g_{m-1}$ throughout $m\ge8$, so the critical hook occurs in both signs.

## 7. The boundary rows

For $m\ge8$ and $\lambda=(N-j,j)$, $3\le j\le N/2$, we use the elementary sign-preserving semigroup property. Horizontal addition of both sources and outputs multiplies the flip eigenvalues: realize the multiplicity vectors as highest-weight polynomials in the symmetric algebra on $A\otimes A\otimes B$ by Schur–Weyl duality, in sufficiently large fixed dimensions. The flip interchanges the two copies of $A$; multiplication adds weights and is nonzero in this polynomial ring. Transposing the source leaves both multiplicities unchanged, since it tensors each source copy with sign, whose square is trivial with positive flip. Thus we can also combine **vertically** on sources (union of row multisets), horizontally on outputs.

For $\rho_4=(4,3,2,1)$ the two multiplicities at $(7,3)$ are $(11,4)$, and at $(5,5)$ are $(4,2)$. These small integer computations can be reproduced without character tables: for each partition $\pi$ of 10 set $z_\pi=\prod a^{m_a}m_a!$, let $\pi^{[2]}$ split every even cycle into two halves, and evaluate
$$
 \frac12\sum_{\pi\vdash10}\frac{\chi^\lambda(\pi)}{z_\pi}
 \left(\chi^{\rho_4}(\pi)^2\pm\chi^{\rho_4}(\pi^{[2]})\right).
$$
For each $\theta$ of length $l$ use the coefficient of $\prod_i x_i^{\theta_i+l-i}$ in $\prod_{i<j}(x_i-x_j)\prod_{a\in\pi}(\sum_i x_i^a)$ for $\chi^\theta(\pi)$.

Subtract $(7,3)$ for $j=3,4$ and $(5,5)$ for $j\ge5$ componentwise. The remaining two-row partition (possibly one nonzero row) dominates $(m,m-1,\ldots,5)$ for $m\ge8$: its first row is at least $N/2-5\ge m$. Consequently the latter source supplies the residual output by its individual row cuts and Young's rule. Vertical addition proves both signs for the desired $\lambda$.

Finally $j=0,1,2$ give symmetric occurrences alone: ordinary occurrences follow from §1, and restriction to $S_{N-j}\times S_j$ is multiplicity-free by Pieri for each $j\le2$. Thus the restricted exterior square has no invariant, whereas $(N-j,j)$ would contribute one. The sign partition occurs once and has precisely the asserted flip by [Bessenrodt–Bowman, Theorem 6.1](https://arxiv.org/pdf/2202.03066).

## 8. Reproducible finite bases

The [companion JavaScript file](kronecker-refined-all-verifier.js) uses no packages. Run `node kronecker-refined-all-verifier.js` from this directory. We detail the algorithms so the small checks can also be implemented independently.

First, the table $W$ records only **certified lower supports** for cyclic flip signs. Enumerate partitions up to staircase level 9. On at most two rows mark the symmetric sign: the partition dominates $\rho_m$ and single-row cuts supply it. On $(1^N)$ mark its known sign by ordinary cyclic occurrence and Theorem 6.1 above. For other shapes:

1. Take the union of lower supports after all horizontal $m$-strip removals.
2. For every contained $\nu\vdash2m-1$ of height at most four, take $\eta$ given by sorting the column lengths of $\lambda/\nu$, and include the certified supports of $\eta$ from $m-2$, reversing them exactly if $\nu$ has three odd parts. This uses the full $Y_{m,2}$ and [Bessenrodt–Bowman, Theorem 7.11](https://arxiv.org/pdf/2202.03066#page=28).
3. Add both signs whenever §3 applies for any $2\le j\le\lfloor m/2\rfloor$ with $\mu'\subseteq\lambda$.

One may stop a test as soon as both signs have appeared. Through $m=9$ the numbers of partitions with at least three rows **not** certified for both by this lower-support computation are
$$
 0,\ 1,\ 4,\ 7,\ 6,\ 3,\ 5,\ 2,\ 2.
$$
At 8 and 9 they consist of precisely the two exclusions in §5. This proves its bases.

For $m\le7$, on every still-undecided partition (including boundary rows), compute both full-square multiplicities by the formula in §7 with $10$ replaced by $N_m$. These checks give exactly the theorem. To implement the Frobenius coefficient recursively, set $b_i=\theta_i+\ell(\theta)-i$ and remove a part $a$ of the cycle partition. Lower any one $b_i$ by $a$, discarding negative or repeated entries, sort back into decreasing order and include the sorting sign. This is coefficient extraction of the power sum factor with the alternating Vandermonde. Removing trailing zero parts of the new shape is harmless by the same character formula. The finite arithmetic uses integers, weighting each cycle type by $N!/z_\pi$ before dividing by $2N!$.

Together §§5–8 give the claim for every rank.
