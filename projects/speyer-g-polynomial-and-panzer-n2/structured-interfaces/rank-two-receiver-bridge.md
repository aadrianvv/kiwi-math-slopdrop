# The rank-two receiver capacity used by the low-cocircuit proofs

This proof replaces the earlier full-rank rank-two growth schedule. It does not assert an unrestricted higher-rank receiver theorem.

## Normalize a prefix and isolate the only common payment

Fix a last prefix $`P`$ of a receiver $`J`$; write $`X=M/P`$, $`N=X|(J-P)`$, $`D=E(M)-J`$, $`Q=(X/D)|(J-P)`$, and $`\Delta=r(N)-r(Q)`$. In the low-prefix cases under consideration $`\Delta>0`$, $`q=r(Q)\le2`$, and each physical exterior of an incoming flat has rank at least three. Incoming terms are of the form $`A(N|F)\omega(N/F)`$, with $`F=H-P`$ and $`Q/F=N/F`$ connected. Their maximum-defect cut is loopless, by [canonical cut accounting, §2](shared-receiver-accounting.md#2-a-canonical-modular-cut-for-any-receiver-with-positive-defect). Positive physical exterior defect follows from its rank at least three and its relative rank at most two.

Let $`K`$ be the set of loops of $`Q`$. For $`q=1`$ the only possible $`F`$ is $`K`$. For $`q=2`$, $`F`$ is $`K`$ or the full preimage $`K\cup E_j`$ of one simple direction. Indeed a maximum-defect $`N`$-flat is contained in the closure of its $`Q`$-projection, and its rank already attains the largest possible rank $`r(N)-q+r_Q(F)`$ there. Thus it is that full preimage. A charged $`K`$ has corank two in $`N`$; a direction preimage has corank one. With at least three directions, all distinct possible exteriors overlap; since they are connected, [exact shared-cell accounting, §1](shared-receiver-accounting.md#1-simultaneous-accounting-in-one-modular-cut) gives additive payment. With exactly two directions, $`K`$ cannot be charged, since $`Q/K`$ is disconnected. The two hyperplane preimages can have a repeated allocation only if they are modular, i.e. $`r_N(K)=r(N)-2`$. Thus the sole remaining capacity estimate is $`A(N)\ge A(N|H_1)+A(N|H_2)`$, where the two hyperplanes cover $`N`$, meet in a rank-$`(r(N)-2)`$ flat $`K`$, and each exterior has rank at least three. We may simplify for this estimate.

## Mixed threshold and common-hyperplane comparisons

Write $`B(U,V)=\deg(c_{r(V)-1}(\mathcal Q_U)\cap\mathrm{Berg}(V))`$ for a same-ground strong quotient $`U\to V`$. Under rank-preserving common deletion of a mark $`e`$,

```math
B(U,V)\ge B(U-e,V-e)+B(U-e,V/e).
```

Here the right mark is a nonloop; a loopful Bergman branch contributes zero. The [mixed Chern comparison](../rank-six/speyer-all-rank-penultimate-large-cocircuits-2026-12-03.md#1-mixed-degrees-and-two-hyperplanes) derives this by splitting off the old-left threshold root and adding/subtracting the right threshold. The right-threshold term pushes down to the contracted right Bergman fan. The difference is 0 or 1 on each old right-flat ray, and is 1 exactly if the right but not the left span contains the mark. On such a star the lower and upper quotient Chern weights are effective. For identical left and right matroids the gap is zero, giving the ordinary identity $`A(T)-A(T-e)=B(T-e,T/e)`$.

If $`S`$ is a common hyperplane of $`U,V`$, two left-independent exterior points $`x,y`$ suffice for $`B(U,V)\ge B(U|S,V|S)`$. Keep $`S+x+y`$ by nonnegative common deletions. If the witnesses are right-independent, use right contraction by $`y`$ while deleting $`y`$ on the left. The surviving $`x`$ is a left coloop and right nonloop, and forgetting it preserves right rank; the Chern class pulls back and the Bergman class pushes to the restricted pair. If the witnesses are parallel on the right, the old singleton ray of $`x`$ gives a threshold gap of 1, and its star contracts a coloop over $`S`$ on both sides, giving the same degree. Other terms are effective.

## The two covering hyperplanes

Choose distinct $`x_1,x_2,x_3`$ in $`H_1-K`$ and $`y_1,y_2,y_3`$ in $`H_2-K`$. Start with $`H_1+y_1+y_2`$, of ordinary top at least $`A(H_1)`$, by the [single-hyperplane seam](near-spanning-cocircuits.md#4-direct-rank-one-receiver-capacity). Also $`A(K+y_1+y_2)=A(K)`$: after deleting $`y_2`$, $`y_1`$ is a coloop, so that ordinary term vanishes. In the derivative $`B`$, forget the left coloop/right nonloop $`y_1`$, since $`K`$ spans after the right contraction.

Add $`y_3`$ and write its derivative as $`B(U,V)`$. Branch at $`x_3`$. In $`B(U-x_3,V-x_3)`$, the common hyperplane $`K+y_1+y_2`$ and left-independent witnesses $`x_1,x_2`$ pay exactly the local $`H_2`$ derivative for $`y_3`$. In $`B(U-x_3,V/x_3)`$, retain $`K+x_1+y_1`$. On the left $`x_1,y_1`$ are coloops. On the right they are nonloops, since $`x_3,y_3`$ are from opposite arms and the two witnesses within either arm are independent in their hyperplane. The contraction of $`x_3,y_3`$ preserves the rank of $`K`$ and makes it spanning. Forgetting the two coloops over it therefore yields $`A(K)`$, paying the initial $`H_2`$ value. Later $`H_2`$ additions are paid by the same common-hyperplane comparison. This proves $`A(N)\ge A(H_1)+A(H_2)`$.

In the independent-attachment proof, higher prefixes are not put through this rank-three-exterior lemma: their possible coincidence is excluded separately by the degree-sensitive three-component condition, the strict defect condition, or the impossibility of a loopless cut containing the empty flat. This is essential to the stated scope.
