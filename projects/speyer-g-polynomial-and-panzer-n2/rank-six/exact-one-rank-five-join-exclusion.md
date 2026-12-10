# Exclusion of a sole rank-five join in a spanning triple

> **Provenance:** Extracted from the opening reduction of the 3 December 2026 rank-six draft (*"How this note completes the preceding reductions"*), with a self-contained proof completed during the 2026-12-09 correctness pass (excluding the same-block alternative and deriving the rank-four pair rule in place). Supplies the prerequisite referenced by [`rank-six-audit-map.md`](rank-six-audit-map.md) §4, item 2. Historical global claims from the surrounding draft are intentionally not imported.

## Lemma (No spanning triple has exactly one rank-five pair)

Assume $`M`$ is a simple 3-connected rank-six matroid with no cocircuit of rank at most three, and let $`F, G, H`$ be three problematic rank-three $`1+2`$ cores (positive ordinary $`A`$, upper type $`1`$ plus connected rank-$`2`$) whose joint span is all of $`M`$. Then $`F, G, H`$ cannot have **exactly one** pair joining in rank five (with the other two pairs joining in rank four).

## Proof

Write $`X+Y=\mathrm{cl}_M(X\cup Y)`$ for joins of flats. For a core $`X`$ let $`A_X,C_X`$ be the ground sets of the rank-one and connected rank-two components of $`M/X`$. Put $`S_X=X\cup A_X`$. This is a rank-four flat. The set $`A_X`$ is the complement of the rank-five flat $`X\cup C_X`$, so it is a cocircuit. Under the hypothesis on cocircuit rank, $`r(A_X)=4`$ and $`S_X=\mathrm{cl}_M(A_X)`$.

Suppose $`U=F+G`$ has rank five while $`J_F=F+H`$ and $`J_G=G+H`$ have rank four, and $`F+G+H`$ spans. Then $`H\not\subseteq U`$. Write $`D=E\setminus U`$, a cocircuit of rank at least four. A rank-two flat in the direct sum $`M/F=A_F\oplus C_F`$ is either the whole connected component $`C_F`$ or the union of $`A_F`$ with one parallel class of $`C_F`$. If $`U\setminus F=C_F`$, then $`D=A_F`$ and $`r(F\cup D)=4`$. In $`M/G`$ the complement of the rank-two flat $`U\setminus G`$ has rank at most two, so $`r(G\cup D)\le5`$. The union of these two sets spans $`M`$, and their intersection contains $`D`$. Submodularity then gives $`r(D)\le4+5-6=3`$, a contradiction. Symmetrically $`U\setminus G\ne C_G`$. Hence $`S_F,S_G\subseteq U`$.

In $`M/F`$, the rank-one flat $`J_F\setminus F`$ cannot be $`A_F`$, because then $`J_F=S_F\subseteq U`$, contrary to $`H\not\subseteq U`$. So it is a full parallel class $`L_F`$ of $`C_F`$. The two components of $`M/J_F`$ are the nonempty rank-one sets $`A_F`$ and $`C_F\setminus L_F`$; all elements in the latter become parallel and none is a loop. The same quotient obtained via $`M/H`$ cannot come from contracting $`A_H`$, which would leave connected $`C_H`$. Thus $`J_F\setminus H`$ is a parallel class $`P`$ of $`C_H`$, and the two components are $`A_H`$ and $`C_H\setminus P`$. If $`A_F=A_H`$, the rank-four flats $`S_F=\mathrm{cl}(A_F)`$ and $`S_H=\mathrm{cl}(A_H)`$ coincide. Then $`J_F=S_F=S_H`$, already ruled out. Consequently $`A_F=C_H\setminus P`$.

The identical argument for $`G`$ gives a parallel class $`Q=J_G\setminus H`$ of $`C_H`$ with $`A_G=C_H\setminus Q`$. The classes differ, since otherwise $`J_F=J_G`$ and the triple lies in a single rank-four flat. They are disjoint, so $`C_H=A_F\cup A_G\subseteq U`$. Both $`F`$ and $`G`$ lie in the rank-five flat $`H\cup C_H`$. Their rank-five join must then equal $`H\cup C_H`$, contrary to $`H\not\subseteq U`$. $`\square`$
