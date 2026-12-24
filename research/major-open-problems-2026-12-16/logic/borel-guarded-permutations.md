# Borel CSP effectivization for guarded permutations, including unrestricted rock–paper–scissors

[Thornton, *An algebraic approach to Borel CSPs*, arXiv:2203.16712](https://arxiv.org/abs/2203.16712), Theorem 6.5 treats the template of rock–paper–scissors invariant relations for **locally countable** instances. We remove that restriction and give an unbounded-size family with multi-variable guards. The method is a two-phase reduction to Thornton's dual-discriminator and width-one theorems; it does not address all bounded width as in [Grebík–Vidnyánszky, Conjecture 5.1](https://arxiv.org/abs/2501.06114).

## 1. Templates

Let $D$ be a finite tournament; write $a\preceq b$ for $a=b$ or $b$ beats $a$. A **chain** means a subset on which $\preceq$ is a linear order. Assume that for each $a\in D$ its upper neighborhood
$$
 U_a=\{b:a\preceq b\}
$$
is a chain. No global transitivity is assumed. Besides the directed triangle, examples of arbitrary odd size are the carousel tournaments on $\mathbb Z/(2m+1)$ where $a+1,\dots,a+m$ beat $a$.

**Theorem.** Any finite-signature template with the following constraint types on $D$ is effectivizable: any lightface $\Delta^1_1$ instance having a Borel solution has a lightface $\Delta^1_1$ solution. This relativizes, and yields the coanalytic upper bound on the space of codes as in Thornton.

1. Unary lists and equations $z=\pi(y)$ for tournament automorphisms $\pi$.
2. Guarded versions of these constraints: a fixed list of variables $x_1,\dots,x_k$ is **unconditionally** restricted to chains $L_1,\ldots,L_k$; if their tuple belongs to a fixed down-set $P\subseteq\prod L_i$, the indicated equation or unary list on other variables must hold. Variable repetitions are allowed. A conjunction of several consequences simply uses multiple constraints.

The theorem passes to relations defined by fixed primitive-positive formulas using such a template. Indeed introduce a copy of the witness variables indexed by each constraint tuple; a Borel solution lifts Borelly by a first successful finite witness, and effective solutions restrict effectively. Atomic occurrences can be kept indexed by the originating tuple using fresh variables identified by equality, so projections need not be Borel.

For the directed triangle take the generating relations of Thornton Theorem 6.5: the cyclic successor equation and
$$
 x\in\{p,s\},\quad x=p\ \Longrightarrow\ y=z
$$
where $s$ beats $p$. These generate by primitive-positive definitions all relations invariant under the rock–paper–scissors winner operation, as recorded there. Thus the theorem applies to all these relations without any local countability hypothesis. For the entire recursively coded invariant signature, a defining formula can be found uniformly by enumerating the finite formulas and testing their finite relation tables; the same finite auxiliary target suffices.

## 2. Analytic forcing of equations

Fix a lightface $\Delta^1_1$ instance with some Borel solution $g$. Derive exclusions of colors at vertices and forced unary or permutation constraints by the following rules:

* unconditional lists (including guard lists) exclude their complements; unconditional equations are forced;
* whenever the current remaining lists of the guard variables have Cartesian product contained in its down-set $P$, force the consequence;
* apply forced lists and propagate exclusions in both directions along forced permutations.

Use all finite derivations, equivalently take the least closure of these finitary rules. The relations of exclusion and forced constraints are lightface analytic: every finite proof is coded by finitely many variables of the instance together with natural-number data, using only positive occurrences of earlier exclusions. For the down-set rule it suffices to witness, for each of the finitely many guard tuples outside $P$, an excluded entry; the Cartesian product test is exact even when the guard variables repeat, as a test on the lists rather than on consistent realizations. Every forced consequence holds under $g$ and no excluded color is used by $g$, by induction on derivations.

Denote the remaining lists by $H(x)$, all nonempty. They need **not** be effectively Borel. Nevertheless for each forced equation $z=\pi(y)$ we have
$$
 H(z)=\pi H(y)
$$
by propagation. Every guard position has $H(x_i)\subseteq L_i$.

There is an effective solution $h$ satisfying every forced equation and every exclusion. Indeed this auxiliary instance, with analytic relations, has the dual discriminator as polymorphism (lists and permutation equations only) and has the Borel solution $g$. To apply Thornton's Theorem 6.2 in its effective form, replace each analytic relation by the projection of a lightface $\Delta^1_1$ witness relation. For each tuple **with its witness** add fresh copies of each endpoint, impose the constraint on the copies and link each copy to its original by equality. This gives a lightface $\Delta^1_1$ instance, since its added indices retain the witness, and $g$ extends by copying. Restrict its effective solution to the original vertices. In particular $h(x)\in H(x)$ everywhere.

## 3. Effective refinement by maxima

Call a variable raised if $H(x)$ is a chain. The following assignment is only a classical witness:
$$
 h^*(x)=
 \begin{cases}
  \max H(x)&\text{if }H(x)\text{ is a chain},\\
  h(x)&\text{otherwise}.
 \end{cases}
$$
All forced equations are respected since their permutations identify the lists order-isomorphically and preserve the chain test. Every unary exclusion is respected. Moreover whenever a guard is active under $h^*$, its down-set contains the entire Cartesian product of the remaining lists, since every guard position is raised. Hence its consequence was forced. The same test follows at finite proof depth because only finitely many exclusions are involved.

Construct a new effective instance with an additional list $U_{h(x)}$ at each vertex. Keep all original constraints, except for the following strengthening of guarded equations: when $h(z)\ne\pi h(y)$, forbid the guard from being active. This test and the added lists are effective because $h$ is. The witness $h^*$ satisfies this system: $h^*(x)\in U_{h(x)}$ and any active guard forces the original equation under $h$ as well.

Every relation of the new system, with its input coordinates restricted to their respective added lists, is closed under coordinatewise chain maximum. Unary lists are automatic. For an equation whose baseline values align, $\pi$ identifies $U_{h(y)}$ and $U_{h(z)}$ order-isomorphically, so maxima preserve it. For a guard, the guard-list orders agree with the orders on the respective added lists on their intersections. If a maximum tuple activates the guard, both original tuples activate it, so a forbidden activation stays impossible and the unary or aligned permutation consequence is preserved. Unconditional equations are already aligned.

Formally give each vertex the tagged sort $U_{h(x)}$; each constraint is split into finitely many relations according to its tuple of tags, and the sort is imposed by a unary list. Put any total order on the disjoint union of tagged sorts extending each chain order. These relations admit maximum of every arity on the disjoint union, hence are essentially classical and effectivizable by Thornton's Theorems 1.11, 5.2 and Corollary 5.9. The classical witness thus implies an effective solution of the strengthened instance. Forgetting the tags gives the required effective solution of the original instance. $\square$

The extra phase is essential to this argument: the first closure only produces analytic exclusions, not Borel lists. Choosing their maxima directly is not justified, nor is the existence of an effective solution of the auxiliary equations alone enough without the guarded refinement.
