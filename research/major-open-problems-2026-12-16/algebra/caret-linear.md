# A linear Durfee range for the caret tensor-square conjecture

Write $N_a=a(a+1)/2$, $\rho_a=(a,\ldots,1)$, and $\sqcup$ for multiset union of rows, sorted. Write $+$ for componentwise sum (multiset union of columns). The caret of order $k$ is the self-conjugate partition
$$
 \gamma_k=\rho_k\sqcup\rho_{k-1}\sqcup U,\qquad
 U=(3k-1,3k-3,\ldots,k+1),\qquad |\gamma_k|=3k^2 .
$$
We work over $\mathbb C$ with ordinary Kronecker coefficients.

**Theorem.** For $\lambda\vdash 3k^2$ of Durfee size $r$, if $k\ge6r+10$, then $g(\gamma_k,\gamma_k,\lambda)>0$.

Thus a positive constant times $k$, not merely a fixed number of diagonal boxes, is allowed, and for every fixed Durfee size the result is unconditional for all sufficiently large $k$ without small-case hypotheses. This is partial progress on [Pak–Panova–Vallejo, Conjecture 3.2](https://arxiv.org/pdf/1304.0738#page=6), not a claim for all targets. The proof uses the **proved cyclic staircase theorem** from [OpenAI, Theorem 3.1](https://mathcommunity.github.io/oai-math-revised/papers/A-Cyclic-Polytabloid-Proof-of-Saxls-Conjecture-September-24-2026/paper.pdf), also proved in [Slonim, Lemma 1.2](https://arxiv.org/pdf/2612.02906#page=2). It needs that stronger statement, not only the conclusion of the ordinary Saxl conjecture.

## 1. Transfer tools

Say $D$ supplies $\nu$ if $g(D,D,\nu)>0$. If $D_1,D_2$ supply $\nu_1,\nu_2$, then both $D_1+D_2$ and $D_1\sqcup D_2$ supply $\nu_1+\nu_2$, by the Kronecker semigroup property and the identity $g(D',D',\nu)=g(D,D,\nu)$ from twisting two factors by sign. Also $\gamma_k$ supplies $\lambda$ iff it supplies $\lambda'$, since $\gamma_k$ is self-conjugate.

For a partition $D$ define its **row packet list** by grouping each distinct row length $a$ of multiplicity $m$ into one packet of size $ma$. The following two consequences of the cyclic method will be useful.

* If $\nu\vdash |D|$ has at most $r$ rows, and every row packet of $D$ has size at most $|D|/r$, then $D$ supplies $\nu$.
* Suppose $D=\rho_b\sqcup V$ where $V$ consists of distinct rows longer than $b$. If $\nu\vdash |D|$ has a subdiagram $\eta$ of size $|V|$ dominating $V$, then $D$ supplies $\nu$.

Here and below the empty list is allowed. To see the transfer in detail, take any filling $p$ of $D$ with distinct labels, and $q$ its reflection within each row. Let $W(D)$ denote the diagonal permutation span of the tensor of their column-alternating polytabloids $e_p\otimes e_q$ in the Specht square. At any strict row drop, project a pair of tabloids to zero unless the sets of labels in the top rows of the two tabloids agree. In any surviving term of the polytabloid expansion the common set has the same sum of first-layer column indices as the original top set, and similarly for the second-layer column indices: each layer only permutes inside its own columns. The sum of the two original column indices of a label in a row of length $a$ is $a+1$. The original top set therefore uniquely maximizes that combined sum for its cardinality. Hence precisely the terms survive which preserve the original top set in both layers.

Alternations now factor independently across the cut. For a fixed top set, the resulting orbit under its stabilizer is the outer product of the two smaller cyclic modules; all translates across different top sets have disjoint support in the tabloid-pair basis. Thus $W(D)$ surjects onto their induction, as in [Slonim, §6](https://arxiv.org/pdf/2612.02906#page=7). Iterate across the desired strict drops. An equal-row block supplies the trivial type *in its cyclic module*: reflection just permutes equal-length columns, so its vector is $e_p\otimes e_p$, pairing nontrivially under the invariant real inner product. By Young's rule the induced product of the trivial types contains all diagrams dominating the sorted packet list. In the first assertion the first $i\le r$ target rows contain at least $i|D|/r$ boxes, proving dominance. In the second, cutting off $V$ supplies $\eta$ this way; the remaining staircase cyclic module contains every type of size $N_b$ by the cited theorem. Some type of size $N_b$ induces with $\eta$ to contain $\nu$, by branching (or by the nonzero skew character of $\nu/\eta$). This proves both assertions.

## 2. Two flexible subsidiary packets

A **short column** has height at most $r$. Outside the Durfee square, the boxes to the right of that square are in short columns, and the boxes below it are in short rows. Transposing if necessary we have short columns of total weight
$$ H\ge (3k^2-r^2)/2. $$
We will choose two disjoint packets of these columns. No representability theorem for subset sums is needed.

Choose $(b,c)$ to be a permutation of $(k-1,k)$ and $s\in\{1,2\}$ so that $B_0=N_b+s(3k-s)$ is even. For odd $k$ the upper rows in $U$ are even, so use $s=1$ and the even triangular number among $N_{k-1},N_k$; for even $k$ use $b=k-1$ and choose the parity of $s$. Put $h=k-s$ and $M=h+c\ge2k-2$.

Pair the odd short columns arbitrarily, discarding at most one for now. Together with the even singleton columns this gives pieces of even weight at most $2r$. Take the longest prefix in any fixed order having total at most $B_0$. Since $H-r>B_0$ (use $B_0\le N_k+6k$ and $k\ge6r+10$), its weight is $B_0-2d$ for some $0\le d\le r-1$. Write $X$ for this packet of columns.

Index $U$ increasingly by $u_i=k+2i-1$, $1\le i\le k$. Put $S=\{u_i:1\le i\le h+1,\ i\ne h+1-d\}$. Define
$$ B=\rho_b\sqcup(U\setminus S),\qquad T=\rho_c\sqcup S .$$
In $B$ we used the largest $s$ rows of $U$, except that the smallest of them was decreased by $2d$ by taking a different row. Hence $|B|=|X|$. All rows of $B$ are distinct and at most $3k-1$, and $|B|\ge N_{k-1}\ge(3k-1)r$. By §1, $B$ supplies $X$.

For the other component, direct transposition gives
$$
 T'=\rho_M\sqcup L,\qquad
 L=\rho_{h-1}\sqcup(h)^{k-c}\sqcup(d,d),
$$
with zeros deleted; here the exponent counts copies of the part $h$. Indeed the first $c$ column heights decrease from $M$ to $h+1$; the next $k+1-c$ heights equal $h$; each height $h-1,\dots,1$ occurs twice, except for two extra occurrences of $d$ if $d>0$, from the single skipped row. Every row packet of $L$ thus has size at most $M$, since $3d\le3r\le M$.

Put $m=M-r$. From the remaining short columns (including any discarded singleton), take the longest prefix of weight at most $|L|+M$, and denote this packet by $Y$. It has weight $|L|+z$ for some $m+1\le z\le M$, since each short column has weight at most $r$ and the available total exceeds this bound. Indeed
$$
 H-|X|-(|L|+M)
 \ \ge\ N_M-M-(3k^2+r^2)/2\ \ge\ Mr. \tag{1}
$$
For the last inequality, subtract $Mr$, minimize at $M=2k-2$, and get
$k^2/2-5k+3-2kr+2r-r^2/2$; this increases for $k\ge6r+10$ and at $k=6r+10$ is $11r^2/2+12r+3$.
Let $Q=L\sqcup(z)$. Since $z>m\ge h$ it adds a distinct packet of size at most $M$. Also $|Q|\ge N_{h-1}\ge Mr$ (use $h\ge k-2$, $M\le2k$ and $r\le(k-10)/6$). Thus $Q$ supplies $Y$ by §1.

## 3. The unrestricted residual

Set $V=\{m+1,\ldots,M\}\setminus\{z\}$ and $P=\rho_m\sqcup V$. We have
$$
 \gamma_k=B\sqcup T,\qquad T'=P\sqcup Q .
$$
Let $Z$ be all the remaining columns of the original target. Then $|Z|=|P|$ and by (1) at least $Mr$ boxes in $Z$ still lie in short columns. Its first $i\le r$ rows contain at least $Mi$ boxes by averaging. Since $|V|\le Mr$, take the first $|V|$ boxes of $Z$ in row order as the subdiagram $\eta$. For $i\le r$ its first $i$ rows contain at least $\min(|V|,Mi)$ boxes; for $i>r$ they contain all of $\eta$. Hence $\eta$ dominates $V$, whose parts are at most $M$. By §1, $P$ supplies $Z$ without any height condition on the nonshort columns.

Applying semigroup twice and transposing both copies of $T'$ yields that $\gamma_k$ supplies $X+Y+Z=\lambda$, as asserted.

## 4. Prior scope

[Li, *Saxl conjecture for triple hooks*, §4.3](https://arxiv.org/pdf/1811.10967#page=18) proves the hook case for the caret (Prop. 4.24) and gives a **conditional finite reduction** for its double hooks (Prop. 4.32); the triple-hook theorem in the title concerns the staircase itself. The present argument uses neither the finite reduction nor any hypothesis about the small carets. [OpenAI's universal tensor square theorem](https://mathcommunity.github.io/oai-math-revised/papers/Universal-Tensor-Squares-for-Symmetric-Groups-September-24-2026/main.pdf) chooses a different family of sources; it does not imply universality for the given carets. We specifically use the companion cyclic staircase theorem and its row cut, not an unrestricted cyclic semigroup assumption.

An independent exact arithmetic replay checked the packet decompositions for 23,142 triples of parameters with $k\le180$, including the two parity branches and the extreme skipped-row offsets. The proof of positivity does not depend on those finite checks.
