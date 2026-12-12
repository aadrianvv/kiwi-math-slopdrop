# A conditional marked tree-gluing theorem

Write $`\Delta_e(M)=g_M-g_{M\setminus e}-g_{M/e}`$, and compare polynomials coefficientwise. Take a finite tree with a matroid $`M_v`$ at each vertex, pairwise disjoint ground sets except for the symbols explicitly identified at joins, and a distinct port for each incidence at $`v`$. Start with connected matroids of size at least two, with the ports neither loops nor coloops, and perform 2-sums at the edges, deleting the glued port as usual. Write $`T`$ for the result. Select an unglued element $`e`$ of $`M_v`$. Assume additionally that $`e`$ is neither loop nor coloop and that all ports of $`M_v`$ are neither loops nor coloops **in each** of $`M_v\setminus e`$ and $`M_v/e`$. Then

```math
\Delta_e(T)=\Delta_e(M_v)\prod_{w\ne v}\frac{g_{M_w}}{t}.
```

In particular a nonnegative $`\Delta_e(M_v)`$ propagates whenever every other block has nonnegative $`g`$. If the original blocks have nonnegative $`g`$, then $`g_T\ge0`$, independently of the marked hypotheses.

**Proof.** The bases of $`A\oplus_2 B`$ at $`p`$ are $`(X\cup Y)\setminus\{p\}`$ for bases $`X,Y`$ with $`p`$ in exactly one of $`X,Y`$. For $`e\ne p`$, avoiding $`e`$ on the first side yields the bases for deletion; containing $`e`$ and then removing it yields the bases for contraction. The nonloop and noncoloop hypotheses make this description valid for both operations. It yields the stated commutation at every step: at a 2-sum a different surviving element on either side is a loop or coloop precisely when it was one on that side. To see the reverse implication, each basis of that side can be completed using an opposite choice at $`p`$ on the other side. Thus the port tests made locally suffice throughout the iterated gluing. The same observation ensures an ordinary deletion and contraction at the final unglued $`e`$.

Apply the [Fink–Speyer 2-sum polynomial formula, §9](https://arxiv.org/html/1004.2403#S9) to the three iterated sums separately, and subtract. Each other factor has zero constant coefficient and hence division by $`t`$ merely shifts its coefficients. For the absolute assertion the same product gives $`g_T=g_{M_v}\prod_{w\ne v}(g_{M_w}/t)`$, with no choice of mark needed. $`\square`$

The [Fink–Speyer 2-sum formula](https://arxiv.org/abs/1004.2403) is Theorem 9.3 there; a sanity replay of the single 2-sum step on small matroids is [exact-tools/checks/verify-marked-tree-gluing.py](../exact-tools/checks/verify-marked-tree-gluing.py).

This theorem does not prove that adjoining any freely placed physical ports preserves a pre-existing marked inequality. It applies once the augmented block and both marked minors satisfy the displayed hypotheses and the block inequalities have been independently established.
