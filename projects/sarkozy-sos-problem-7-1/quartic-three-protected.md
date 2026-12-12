# Clean isolated fillers and a three-target protected repair at (2,2,-3,-3)

> **Verification campaign (2026-12):** VERIFIED — [report](../../review/reports/p3g.md) (as part of entry P3g; scope, credit and replay are in the [universal-lift note](mixed-sign-quartic-universal-clean-lift.md#statement-and-scope-added-in-the-verification-campaign)).

Write $`g_E(d)=\#\{(x,y)\in E^2:2x-3y=d\}`$ and $`R_E=g_E*g_E`$. Say a positive target $`n`$ is clean if every $`d>0`$ with $`g_E(d)g_E(n-d)>0`$ has even $`g_E(d)`$. This condition gives $`4\mid R_E(n)`$: off-diagonal terms occur twice and at least one of the two arguments is positive; the diagonal is the square of an even count.

## Isolated fillers of 32 and 36 preserving cleanliness

**Lemma.** Given a finite $`E`$, any finite protected list disjoint from a clean positive target $`n`$, and any integer $`D\ge224`$ divisible by 4, one can add fresh elements above $`E`$ so that each protected count is unchanged, $`R(n)`$ goes up by exactly $`D`$, and $`n`$ stays clean. Each newly added packet has at most 12 elements.

Use the following two finite sets of odd positive integers:

```math
W_{32}=\{45,49,87,97,101,103,105,143,185,269\},\qquad
W_{36}=\{37,57,61,63,93,109,201,205,423,597,633,741\}.
```

Define $`b_W(t)=\#\{(u,v)\in W^2:2u-3v=t\}`$. The following are all positive $`t`$ for which both $`b_W(t)`$ and $`b_W(-t)`$ are nonzero. The positive count in every row is 2.

| $`W`$ | Positive $`t`$ | Corresponding counts $`b_W(-t)`$ |
| --- | --- | --- |
| $`W_{32}`$ | $`55,59,67,109,223,235`$ | $`1,2,1,2,1,1`$ |
| $`W_{36}`$ | $`3,75,213,867,1083,1155`$ | $`2,2,2,1,1,1`$ |

Also $`b_W(0)=0`$, and $`b_W(3w)=b_W(-2w)=0`$ for every $`w\in W`$. Thus no nonempty proper sublist of $`(2,2,-3,-3)`$ makes a zero weighted sum on $`W`$. For all-same-sign sublists this is automatic; the other checks are exactly the binary and the two triple tests just stated. The certificates can be reproduced by the following direct count:

```python
for W in ([45,49,87,97,101,103,105,143,185,269],
          [37,57,61,63,93,109,201,205,423,597,633,741]):
    from collections import Counter
    g = Counter(2*x-3*y for x in W for y in W)
    assert not g[0] and not any(g[3*w] or g[-2*w] for w in W)
    print([(t,g[t],g[-t]) for t in sorted(g) if t > 0 and g[-t]])
    print(sum(k*g[-t] for t,k in list(g.items())))
```

For the chosen target $`n`$, adjoin

```math
B_L=\{(Lw-n)/2:w\in W\},\qquad L\equiv n\pmod2,
```

with $`L`$ sufficiently large. Integrality follows because $`W`$ is odd. A full tuple using only $`B_L`$ has output $`n+(L/2)F(\mathbf w)`$, where $`F=2(x_1+x_2)-3(y_1+y_2)`$. A mixed old/new tuple has nonzero $`L`$-slope because of the proper-sublist tests. Accordingly the only new fixed tuples are the pure ones at $`n`$, and their count is $`2\sum_{t>0}b_W(t)b_W(-t)`$, either 32 or 36. Finite avoidance keeps all other mixed or pure moving tuples off $`n`$ and every protected site.

A binary source in a pure tuple has value $`n/2+(L/2)t`$ for one of the complementary signed $`t`$'s; $`t\ne0`$, and for large $`L`$ its sign agrees with $`t`$. No old or mixed binary pair can join that fiber: it would make a forbidden mixed full tuple at $`n`$ with the pure complementary witness. No new witness can change an old fiber involved at $`n`$ or any protected site, for the same reason using its old complement. The positive pure fibers are even by the table. The insertion can therefore be repeated with $`n`$ still clean and with the other sites still protected. Write $`D=4m`$, $`m\ge56`$; then $`m=8x+9y`$ with $`x,y\ge0`$, by taking $`y\in\{0,\ldots,7\}`$ with $`y\equiv m\pmod8`$. This finishes the lemma.

## An example repairing one site while preserving three

For $`E=\{1,8,9,20,30,32\}`$, preserve $`2,12,26`$, and repair $`28`$. All three protected sites are clean initially and share involved old binary sources with 28. Use copies $`x+sU`$, with one common $`U`$, from the following menus:

```math
S_1=S_8=\{0,2\},\quad S_9=\{0,2,3,6\},\quad
S_{20}=S_{32}=\{0\},\quad S_{30}=\{0,3,6\}.
```

This adds seven elements. The exact before/after counts are $`4/4,8/8,8/8`$ at the protected sites and $`10/40`$ at 28; the enlarged set is clean at 28. These claims can be checked using the tag convolution in [Shared-parameter repair](mixed-sign-quartic-shared-parameter-58-64.md). Alternatively, take $`U=1000`$ and count pairs directly: the old two-source constants have absolute value below 200, so no nonzero total gradient can give any of these four targets, or alter the sign of a growing binary source. The relevant positive source values at 28 after repair are $`13,15,36,37,5991,6015,6036`$, or can be recovered directly by counting pairs and testing whether the complement is present.
