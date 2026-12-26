# One untransposed trace forces both actual transposed exchange signs

**Scope.** For genuine symmetric-group Specht modules, the universal inequality below is now [kernel-checked in Lean](../../KiwiLean/S0047/SplitAssociatorSigns.lean), with [the exact 54-module audit](../../audit/s0047-middle27/UniversalTransposedMultiplicity-2026-12-26.json). The finite small-block applications below are independent exact-arithmetic cross-checks, not yet kernel-checked applications of that inequality. This note does not declare any degree of S0047 newly complete. The companion program applies the same fixed choice of source partitions as the main entry. Its 897 tests are families inside that single entry, not 897 new results.

## General inequality

Let $G$ be a finite group, $e:G\to\{\pm1\}$ a sign, $V$ a complex irreducible satisfying $V\simeq V\otimes e$, and $W$ an irreducible. Put $m_\pm(U)=[\mathrm{Sym}^2V:U]$ or $[\bigwedge^2V:U]$ respectively, and $t(W)=m_+(W)-m_-(W)$. Let $D_e$ consist of the elements of $\ker e$ whose centralizer contains no element of sign $-1$. Then
\[
  2\min(m_+(W\otimes e),m_-(W\otimes e))
     \ \ge\ |t(W)|-\max_{x\in D_e}|\chi_W(x)|.
\]
An empty maximum can be replaced by zero. No assumptions on the sign splitting of the starting target $W$ are used.

Take a nonzero sign intertwiner $J$ from $V$ to its sign twist. Its square is a nonzero scalar by irreducibility, so over $\mathbb C$ scale it to $J^2=1$. No unitary normalization is needed. On $M=\operatorname{Hom}_G(W,V^{\otimes2})$ let $S$ be postcomposition with the swap and $Q$ postcomposition with $J\otimes J$. They are commuting involutions. Postcomposition with $J\otimes1$ identifies $M$ with the multiplicity space of $W\otimes e$; the swap on the latter transports to $SQ$. If $C=\operatorname{tr}_M Q$, the four joint eigenspace dimensions give
\[
  2m_+(W\otimes e)\ge |t(W)+C|,\qquad
  2m_-(W\otimes e)\ge |t(W)-C|.
\]
Indeed $t+C$ is twice the difference of the two like-sign joint dimensions, whereas $t-C$ is twice the difference of the unlike-sign ones.

Put $v(g)=\operatorname{tr}(J\rho_V(g))$. Conjugating $g$ by $h$ multiplies $v(g)$ by $e(h)$, so $v$ vanishes if an odd element centralizes $g$ (in particular if $g$ is odd). Since $Q$ commutes with the group, split $V^{\otimes2}$ into its two $Q$-eigenspaces; the inner product of their character difference with $\chi_W$ is $C$. The difference at $g$ is exactly $v(g)^2$ by the tensor trace identity. Thus
\[
 |C|\le \max_{g\in D_e}|\chi_W(g)|\ |G|^{-1}\sum_g |v(g)|^2.
\]

For the last factor, restrict $V$ to $H=\ker e$, where its $J$-eigenspaces are honest subrepresentations with characters $u,w$. On $H$, $v=u-w$, and $\chi_V=u+w$. Character orthogonality gives $\langle u,w\rangle_H=\dim\operatorname{Hom}_H(V_-,V_+)\ge0$, so $\sum_H|u-w|^2\le\sum_H|u+w|^2$. The full $G$-sum of $|\chi_V|^2$ is $|G|$. This proves the claimed bound without computing a twisted character formula or identifying either of the two restricted irreducibles.

In $S_n$, $D_e$ consists precisely of the cycle types with pairwise distinct odd part sizes, **including fixed points**. An even-length cycle itself is odd; for two cycles of equal odd length, swapping their supports pointwise is odd and centralizes the permutation. Conversely a commuting permutation can only rotate cycles or permute equal-length cycles; if the odd lengths are distinct, every rotation is even. For the upper bound only the two exclusion arguments are needed.

## Cheap evaluation for near-column outputs

Let $W=[n-k,\tau]$ where $|\tau|=k$, $n\ge2k$, and let $V=[\lambda]$ be the self-conjugate prescribed source. Use the ordinary horizontal Pieri inverse: $W$ is the signed sum, over $\tau/\nu$ a vertical strip, of $\operatorname{Ind}(\mathbf1_{n-|\nu|}\boxtimes[\nu])$, with sign $(-1)^{k-|\nu|}$. This is the ordinary (un-twisted) version of the finite interlacing inversion in the companion note.

For each such block write $m=|\nu|$. For each cycle partition $d\vdash m$, let $A_\beta(d)$ be the small-segment Murnaghan–Nakayama coefficient in $\chi_\lambda(u\sqcup d)=\sum_\beta A_\beta(d)\chi_\beta(u)$. The contribution to $t(W)$ is exactly
\[
  \frac1{m!}\sum_{d\vdash m}|C_d|\chi_\nu(d)\sum_\beta A_\beta(d^2).
\]
This follows from the actual flip trace $\chi_\lambda(g^2)$, followed by averaging over the large block, where the **ordinary** Frobenius–Schur indicator of every Specht is $+1$. There are no ordinary Kronecker or LR multiplicity products, twisted indicators, or signed source character values here. On a distinct-odd type, the value of the induced character is the sum of $\chi_\nu(b)$ over subsets of its cycles of total length $m$. In particular for $k\le6$ only the presence or absence of lengths $1,3,5$ matters.

## Exact fixed-source checks

* Across the supported degrees 26 through 64 and depths 4, 5 and 6, all **897/897** targets pass the gate. The absolute-value cap for every such $W$, even allowing the empty or any infeasible small-cycle pattern, is at most **1**. The least value of $|t(W)|-C$ is **13**.
* At $n=27$, $\lambda=(8,6,4,3,2,2,1,1)$, $W=(14,13)$, the untouched full $S_{27}$ class sum and the small-block computation independently give $t(W)=2067$. Over all 14 distinct-odd types at 27, $\max |\chi_W|=1$ (the simpler unrestricted small-pattern upper bound is 2). Thus the desired two-column $(2^{13},1)$ appears at least **1,033 times in each actual exchange sign**. This is a sufficient lower bound, not an assertion of the exact multiplicities; the independent full signed sums give 22,705 and 22,660.
* The checked source-side route using the 336 retained entries remains separate. The universal associator bound has passed the kernel separately. The finite inputs for this particular route must still be bound to genuine Specht characters before these 897 applications can count as formalized.

Reproduce: `python near-column-associator-gate.py --cross-check --formalization /path/to/kiwi/formalization --output near-column-associator-gate.json` with `near-column-lr.py` in the same directory.

All 897 resulting lower bounds were compared with the earlier independent ordinary/LR plus signed indicator calculation. All 46 opposite-target traces in degrees 26 and 27 were also compared independently with the entire original symmetric-group class sum, not only the compressed block. SHA-256 of the fully expanded JSON: `2838a807983725ae093b68297c35e2a2cd7fc45f7e57146b22ef55a095078aa9`.
