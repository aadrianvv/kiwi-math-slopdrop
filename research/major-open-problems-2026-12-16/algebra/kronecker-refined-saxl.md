# The two halves of the staircase square, for every target in sufficiently large degree

Write $\rho_m=(m,m-1,\ldots,1)$, $N=N_m=m(m+1)/2$ and $V_m=S^{\rho_m}$, over $\mathbb C$. The terms *symmetric* and *alternating* refer to the eigenspaces of the flip on the **two tensor factors**, not to the parity of the acting permutations.

**Theorem.** For all sufficiently large $m$, every $S^\lambda$, $\lambda\vdash N$, occurs in **both** $\operatorname{Sym}^2 V_m$ and $\bigwedge^2 V_m$, with precisely these exceptions:

* $(N),(N-1,1),(N-2,2)$ occur only in the symmetric square;
* $(1^N)$ occurs only in the alternating square if $m\equiv 2\pmod4$, and only in the symmetric square otherwise.

This is the sufficiently-large-$m$ version of [Bessenrodt–Bowman, Conjecture 10.2](https://arxiv.org/pdf/2202.03066#page=33), not a verification over every remaining finite $m$ and not their Conjecture 10.3. We invoke [V. Nwabuisi, Hexagon 2612.02414v1, Theorems 1.2 and 5.9](https://hexagonmath.org/pdf/2612.02414v1#page=4) only for the region with **both** width $\le 3m$ and height $\le40m$. That preprint already gives both signs on one common density-one family, more precisely for source and output each having at most $cN^{2/3}$ boxes outside the square of side $\lceil N^{.51}\rceil$. Our specified bounded rectangle and the source lie entirely in that square eventually. The new task is the deterministic, **all-target** treatment of the rest, including arbitrarily long thin shapes, not a density improvement. Sections 1–5 below do not use that balanced-region input.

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

View the Young permutation module $M^{\rho_m}$ as functions on tabloids $r$, i.e. labelings by colors $1,\ldots,m$ with multiplicities $m,m-1,\ldots,1$. Use real orthogonal models and complexify. For each $r$ choose a unit polytabloid $x_r$ whose **column** sets are the color blocks of $r$; it is unique up to sign. Write $\epsilon$ for the sign character and take an orthogonal intertwiner $J$ satisfying $Jg=\epsilon(g)gJ$ on $V_m$, which exists by self-conjugacy and real absolute irreducibility. Then $J^2=\delta I$ for $\delta=\pm1$.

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
Indeed its real matrix entry is $\delta\langle Jx_r,x_s\rangle^2$. A transposition internal to a block in both tabloids forces this pairing to vanish, since it fixes $Jx_r$ and negates $x_s$. Otherwise the color incidence matrix is uniquely $1_{i+j\le m+1}$: the longest row meets every column once, and one repeats after removing this row and the exhausted column. Such pairs form a single orbit under relabeling, giving the same squared pairing.

Let $P_{i,j}$ be orthogonal averaging over the refinements of the merged colors $i,j$ back into two colors of the specified sizes. Disjoint averages commute. For $m\ge4$,
$$
 A\,\operatorname{im}P_{1,2}\ \subseteq\ \operatorname{im}P_{m-1,m}.
$$
Indeed a uniform neighbor $s$ of $r$ comes by independently assigning the $s$-colors $1,\ldots,m+1-i$ bijectively to the labels of each $r$-color $i$. Once one forgets the distinction between $s$-colors 1 and 2, the entire union of the last two $r$-blocks has constant merged color. The number of neighbors is independent of $r$.

Consequently
$$
 X=\operatorname{im}P_{1,2}\cap\ker P_{m-1,m}
$$
satisfies $\langle Iv,FIv\rangle=0$ for every $v\in X\otimes\epsilon$. Both flip projections $(1\pm F)I/2$ are injective on this space. The untwisted Frobenius characteristic of $X$ is
$$
  h_{2m-1}h_{m-2}\cdots h_3(h_2h_1-h_3)
  =s_{(2,1)}h_{2m-1}h_{m-2}\cdots h_3.                 \tag{1}
$$
Here merging the first pair and then also the last pair gives exactly the two permutation modules whose difference is taken. In particular every $\lambda'$ occurring in (1) supplies $\lambda$ in both signs in $W_m$.

## 3. All tall targets apart from two boundary shapes

**Lemma.** If $\lambda\vdash N_m$ has height $H\ge40m$, then $W_m$ supplies both signs except possibly for the sign partition and the critical hook $(m,1^{N_m-m})$.

Induct on $m$. Nonvacuity requires $m\ge79$. Write $w=\lambda_1$, $s_j=\lambda_1+\cdots+\lambda_j$.

**Small width and small first four rows.** Suppose $2\le w\le m-1$ and $s_4\le 2m-1$. Write $\tau=(2,1)$. The skew columns of $\lambda'/\tau$ have heights $z_i=\lambda_i-\tau'_i$. The sorted-column constituent from §1, followed by Young's rule for the $h$-factors in (1), proves the assertion if
$$
 G(t)=\sum_i\min(t,z_i)\ \ge\ B(t)=(t+1)m-t(t+1)/2,\qquad 1\le t\le m-3 .
$$
Here $B(t)$ is the sum of the $t$ largest strip sizes and their total is $N_m-3$. Every $z_i\le m-3$: the first loses two, the second loses one and $\lambda_2\le m-2$ by $s_4\le2m-1$ and $H\ge4$, while $\lambda_3\le(2m-1)/3$. For $t\ge q=\lfloor m/2\rfloor$ at most three terms exceed $t$. With $d=m-3-t$,
$$
 N_m-3-G(t)\le 3d\le d(d+5)/2=N_m-3-B(t).
$$
For $1\le t\le q$, the concave function $G(t)-mt$ is at least $39m-2$ at 1 and at least $-m$ at $q$ by the same $3d$ estimate. At integral $t\le m/4$ its chord bound is at least $m$; for $m/4\le t\le q$ one has $B(t)-mt=m-t(t+1)/2\le-m$. This proves all inequalities.

**A single-row cut.** If $w\ge m$, delete a horizontal strip of size $m$. The possible residual widths fill the integer interval
$$
 [\max(w-m,\lambda_2),\,\min(w,w-m+\lambda_2)].
$$
Indeed select $m$ columns, varying the count of height-one columns, always selecting rightmost columns within any equal-height group. When $w>m$ one can avoid widths 1 and $m-1$: if $\lambda_2\ge m$ simply retain width $w$, and otherwise the interval contains at least two consecutive integers, with lower endpoint at least 1 and upper endpoint at least 2. At $w=m$ the residual is $(\lambda_2,\lambda_3,\ldots)$. This avoids the two excluded shapes at level $m-1$, except if $\lambda$ itself is critical or if $\lambda=(m,m-1,1,\ldots,1)$. Defer the latter to the next case. In all other cases the residual height is at least $H-1$, so induction and the one-row cut apply.

**A two-row cut.** It remains that $w\le m-1$ with $s_4\ge2m$, or that $\lambda=(m,m-1,1,\ldots,1)$, which also satisfies $s_4\ge2m$. Put $E=N_m-H$. Choose $\nu\subseteq\lambda$ of size $2m-1$ and exactly $t=4$ rows, except use $t=3$ if $s_3\ge 2m-1$ and $E=3m-8$. Such subshapes exist by reducing the first $t$ rows without removing their first column. Use the sorted-column constituent $\eta$ of $\lambda/\nu$. Its height is at least $H-4$, enough for induction.

If $\eta$ is either excluded shape at level $m-2$, then $\ell(\eta)\ge N_{m-2}-(m-3)$, hence $E\le3m-4$. In this case the remaining first column of height $H-t$ is longest, because every other column has length at most $E$. So the number of boxes outside the first column of $\eta$ equals
$$
 E'=E-(2m-1-t).
$$
At $t=3$ our rule gives $E'=m-4$, neither 0 nor $m-3$. At $t=4$, one has $E\ge s_4-4\ge2m-4$, so $E'\ge1$. The only remaining risk is $E'=m-3$, i.e. $E=3m-8$ and $s_3<2m-1$. In that case choose the four-row $\nu$ to take the first two rows entirely. This is feasible because $\lambda_1+\lambda_2\le2m-3$ and $s_4\ge2m$. The remaining columns number at most $\lambda_3\le(2m-2)/3<m-2$, so the critical hook cannot occur. Induction now applies, and $Y_{m,2}$ supplies $\nu$ by §1. This proves the lemma.

## 4. The critical hook in the full square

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
 |b_r+b_{r-1}|\le\sum_{\substack{\alpha=\alpha'\subseteq\rho_m\\|\alpha|=N-r}}\sum_{\beta\vdash r} c^{\rho_m}_{\alpha,\beta}
 \le {r+m-1\choose m-1} 2^r\sqrt{r!}.
$$
The first counting bound uses the $m$ row deletions, and $c^{\rho_m}_{\alpha,\beta}\le f^\beta\le\sqrt{r!}$ by counting lattice reading words and using the regular representation. Iteration gives $|b_{m-1}|\le m\,8^m\sqrt{m!}<m!/2$ eventually. Thus the critical hook occurs in both signs.

## 5. Wide targets and boundary rows

Suppose $w\ge3m$ and $\lambda_3\ge1$. The partition $\nu=(3m-5,1,1)$ of $3m-3$ lies in $\lambda$ and occurs in both signs of $Y_{m,3}$:

* The symmetric occurrence follows by three successive individual row blocks and Young's rule.
* In the full two-row square of $T=S^{(m,m-1)}$, the exterior square contains $(2m-3,1,1)$. Indeed on restriction to $S_{2m-3}\times S_2$, $T$ contains $S^{(m-1,m-2)}$ paired with each of the trivial and sign characters, by Pieri. Their cross term in the exterior square gives $\mathbf1\boxtimes\epsilon$, so either $(2m-2,1)$ or $(2m-3,1,1)$ occurs there. The former cannot: restriction of $T$ to $S_{2m-2}$ is multiplicity-free with real orthogonal constituents, so its exterior square has no invariant vector. Add the third row block, a symmetric trivial factor of size $m-2$, by Pieri.

Use any Littlewood–Richardson constituent of $\lambda/\nu$ and the ordinary cyclic result for $W_{m-3}$. The three-row cut gives both signs.

For $\lambda=(N-j,j)$, $3\le j\le N/2$, we use the elementary sign-preserving semigroup property. Horizontal addition of both sources and outputs multiplies the flip eigenvalues: realize the multiplicity vectors as highest-weight polynomials in the symmetric algebra on $A\otimes A\otimes B$ by Schur–Weyl duality, in sufficiently large fixed dimensions. The flip interchanges the two copies of $A$; multiplication adds weights and is nonzero in this polynomial ring. Transposing the source leaves both multiplicities unchanged, since it tensors each source copy with sign, whose square is trivial with positive flip. Thus we can also combine **vertically** on sources (union of row multisets), horizontally on outputs.

For $\rho_4=(4,3,2,1)$ the two multiplicities at $(7,3)$ are $(11,4)$, and at $(5,5)$ are $(4,2)$. These small integer computations can be reproduced without character tables: for each partition $\pi$ of 10 set $z_\pi=\prod a^{m_a}m_a!$, let $\pi^{[2]}$ split every even cycle into two halves, and evaluate
$$
 \frac12\sum_{\pi\vdash10}\frac{\chi^\lambda(\pi)}{z_\pi}
 \left(\chi^{\rho_4}(\pi)^2\pm\chi^{\rho_4}(\pi^{[2]})\right).
$$
For each $\theta$ of length $l$ use the coefficient of $\prod_i x_i^{\theta_i+l-i}$ in $\prod_{i<j}(x_i-x_j)\prod_{a\in\pi}(\sum_i x_i^a)$ for $\chi^\theta(\pi)$.

Subtract $(7,3)$ for $j=3,4$ and $(5,5)$ for $j\ge5$ componentwise. The remaining two-row partition (possibly one nonzero row) dominates $(m,m-1,\ldots,5)$ for large $m$: its first row is at least $N/2-5\ge m$. Consequently the latter source supplies the residual output by its individual row cuts and Young's rule. Vertical addition proves both signs for the desired $\lambda$.

Finally $j=0,1,2$ give symmetric occurrences alone: ordinary occurrences follow from §1, and restriction to $S_{N-j}\times S_j$ is multiplicity-free by Pieri for each $j\le2$. Thus the restricted exterior square has no invariant, whereas $(N-j,j)$ would contribute one. The sign partition occurs once and has precisely the asserted flip by [Bessenrodt–Bowman, Theorem 6.1](https://arxiv.org/pdf/2202.03066).

## 6. Conclusion

Height at least $40m$ is covered by §§3–5; width at least $3m$ by §5. In the remaining rectangle the cited balanced-region theorem applies for all sufficiently large $m$, proving the result. The finite threshold in that input is not used as a claim about any smaller rank. In particular there is no assertion here that the remaining finite verification is small.
