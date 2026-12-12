# Speyer positivity across a rank-three cocircuit

3 December 2026. Working proof, not independently reviewed.

> **Verification campaign note (2026-12):** this is a working proof, not cleared. The rank-six audit map uses it only at rank six. The general-rank statement below has not been reviewed — [report](../../../review/reports/p2g.md).

**Theorem.** Let a simple 3-connected matroid of rank $`r`$ have a rank-three cocircuit $`A`$. For $`X\subseteq E-A`$, take its rank loss after contracting $`A`$. A line of $`A`$ is *exceptional* if it becomes parallel after contracting some such $`X`$ of rank loss one. If even one line of $`A`$ is not exceptional, coefficientwise positivity follows from positivity in ranks strictly less than $`r`$. The proof does not require the exceptional lines to be disjoint or few. The case where every line is exceptional remains open in this approach.

## 1. Exact linewise formula

Generalizes the uniform-arm pair formula to arbitrary long lines. Let $`A`$ be a rank-three cocircuit with simple restriction $`P=M|A`$, $`J=E-A`$, $`N=M|J`$, $`Q=(M/A)|J`$, $`r=r(M)`$, $`m=|A|`$. Put $`d(X)=r_N(X)-r_Q(X)`$ for $`X\subset J`$. The generic model $`\widehat M`$ is the Higgs lift with rank

```math
\widehat r(X+Y)=\min(r_N(X)+r_P(Y),r_Q(X)+3),\quad Y\subset A.
```

It is matroidal as $`Q\oplus U_{0,A}`$ is a quotient of $`N\oplus P`$. Since $`J`$ is a hyperplane, any $`a\in A`$ raises rank by one over every $`X`$. If $`Y`$ has rank three it spans $`A`$. If $`Y`$ has rank two it spans some line $`L`$ of $`P`$; a discrepancy from the generic rank arises only for $`d(X)=1`$ and $`r_M(X+L)=r_N(X)+1`$. If $`d=0`$ a two-rank set giving increase only one makes it impossible to reach full increase three by adding one point; if $`d=2`$ even one point gives full allowable increase one. A collapsed $`L`$ is an entire parallel class on $`A`$ after contracting X (two original lines sharing a point would merge to a rank-three set). Call a line exceptional if it collapses for some $`X`$ with $`d(X)=1`$.

## Construct the isolated-line models

For a fixed exceptional $`L`$, set $`R_L=(M/L)|J`$ (rank $`r-2`$). The tower of quotients

```math
Q\oplus U_{0,A}\ \preceq\ R_L\oplus(P/L)\ \preceq\ N\oplus P
```

gives, by first lifting from bottom to middle by one and then from that to top by two, the matroid $`M_L`$ with rank

```math
r_L^*(X+Y)=\min\{r_N(X)+r_P(Y),\ r_{R_L}(X)+r_{P/L}(Y)+2,\ r_Q(X)+3\}.
```

Indeed $`r_{R_L}(X)`$ differs from $`r_N(X)`$ by at most one (both are successive ranks $`r-2,r-1`$); if $`Y\not\subset L`$, middle bound is $`r_{R_L}(X)+3`$ and does not change the generic formula, using $`r_{R_L}(X)=r_N(X)`$ when $`d(X)=0`$, and $`r_{R_L}(X)\ge r_Q(X)`$ when $`d(X)\ge1`$. If $`Y\subset L`$, middle bound lowers the generic value exactly when $`r_P(Y)=2`$ and $`X,L`$ collide at $`d=1`$. $`M_L`$ is therefore the exact generic model with only the discrepancy for $`L`$ retained.

The polytope caps omitted by distinct exceptional lines are disjoint. A generic basis violating $`x(X+L)\le r_N(X)+1`$ at $`d(X)=1`$ has exactly two A points, both in $`L`$, and its J subset $`I`$ saturates X in N. Counts one and three cannot violate (three points form a P basis, so meet a line in at most two and the J subset is Q independent). The flat $`\mathrm{cl}_N(I)`$ has $`d=1`$ and contains X. If $`L'\ne L`$, it has at most one of the chosen A pair. Were the other inequality not at least one unit slack, $`I`$ would also saturate $`X'`$, forcing both collapsed distinct lines to share an element in the contraction by $`\mathrm{cl}_N(I)`$, impossible. Thus sum of any two inequalities always holds on vertices, hence the open caps are disjoint on the entire polytope. Closed indicators and the dimension sign in the covaluative invariant give

```math
g_M=g_{\widehat M}-\sum_L(g_{\widehat M}-g_{M_L}).
```

## One correction depends only on the line length and a rank $`r-1`$ model

Within the isolated $`L`$ calculation, replace $`P`$ by $`P^{(L)}`$, rank three with bases all triples not inside $`L`$. The newly allowed bases are accessible by removing the other A-line caps $`x(L')\le2`$. The resulting generic and isolated models (same ranks formula, $`P^{(L)}/L=P/L`$) have the same generic-minus-isolated difference as before. To see the key geometric claim, in the generic model with $`P^{(L)}`$, vertices violating the isolated interaction cap for $`L`$ have exactly two A points in $`L`$, so lie a unit below $`x(L')\le2`$ for any distinct line $`L'`$. Vertices violating $`x(L')\le2`$ use three A points in $`L'`$, hence at most one in $`L`$, and their J set is Q-independent, so the interaction inequality for $`L`$ is at least one unit slack. Again the sum argument gives disjoint open caps. The intersection with the other A-line inequalities imposes the original $`P`$ exactly on both models: changes to $`r_P(Y)`$ only for Y inside another line follow from $`x(Y)\le2,\ x(X)\le r_N(X)`$. Thus their indicator difference is identical before and after the cuts.

Now $`A-L`$ is clonal in both models. Contracting any one of these elements kills every difference, since ranks with it present cannot be exceptional. Clonal slicing therefore reduces the difference to the first slab, multiplier $`g_{U_{1,|A-L|+1}}/t=1`$: delete all but one $`c\in A-L`$. Next $`L`$ is clonal in the two remaining models, and its attainable counts are $`0,1,2`$ (use c alone for count zero). The layer of count one agrees; the first slab agrees because it retains only one point of $`L`$. The sole surviving slab retains $`b\in L`$, contracts $`a\in L-b`$ and deletes remaining L, with multiplier $`g_{U_{2,|L|+1}}/t`$. We obtain

```math
g_M=g_{\widehat M}
-\sum_{L\ \mathrm{exceptional}}\frac{g_{U_{2,|L|+1}}}{t}
(g_{V_\mathrm{gen}}-g_{V_L}).
```

Here $`V_L=(M_L|_{J+\{a,b,c\}})/a`$, rank $`r-1`$, and $`V_\mathrm{gen}`$ is analogous generic one, independent of $`L`$. All original long-line correlations have thus been accounted for by a length factor, not by a quadratic number of pairs. For $`|L|=2`$ the factor is one, recovering the exact uniform A formula.

## Generic budget and a subtraction-free criterion

The three count layers on A in the generic model are products. Realize the two slabs by 2-sums as before, with A-side free extension of its rank2 truncation on the first slab and free extension $`P^+`$ on the second. One obtains

```math
g_{\widehat M}=(g_{U_{2,m+1}}/t)g_{L_1}
+(g_{P^+}/t)g_{L_2}+g_{U_{2,m}}g_{H_2},
\qquad
g_{V_\mathrm{gen}}=g_{L_1}+g_{L_2}+t g_{H_2}.
```

$`L_1,L_2,H_2`$ ranks $`r-1,r-2,r-2`$ denote the generic ports from the pair note. $`V_\mathrm{gen}`$ follows from the clonal pair of remaining generic points after contracting a. Put $`C(t)=\sum_{L\ \mathrm{exceptional}}[(|L|-1)+(|L|-2)t]`$. Then

```math
g_M=(g_{U_{2,m+1}}/t-C)g_{L_1}
+(g_{P^+}/t-C)g_{L_2}
+(g_{U_{2,m}}-tC)g_{H_2}
+\sum_{L\ \mathrm{exceptional}}(g_{U_{2,|L|+1}}/t)g_{V_L}.
```

Whenever the three parenthetical scalars are nonnegative coefficientwise, this is a full lower-rank positivity transfer, now with arbitrary lines in A, not just U3,m. In rank six all ports have rank ≤5. Every isolated model here is constructed as an actual matroid.

## Audit and readily checked positivity class

Exact rank-oracle cyclic-chain computations also checked the formula on two finite-field examples, including intersecting exceptional lines of sizes four and three.

For a simple rank-three $`P`$ on $`m`$ points one has

```math
g_{P^+}/t \ \ge_{\mathrm{coeff}}\ (m-2)+(m-3)t.
```

Use the usual simple rank-three line formulas (e.g. Speyer Prop. 10.3, also in Larson's exposition). The free point means no new lines of size ≥3. To bound both line sums, choose a longest line $`K`$ of size $`k`$. For each other line $`B`$, the $`\binom{|B|-1}{2}`$ counted pairs can be chosen entirely outside K (exclude its single possible point in K), and no pair counted in two lines. Thus $`\sum_B\binom{|B|-1}{2}\le\binom{k-1}{2}+\binom{m-k}{2}\le\binom{m-2}{2}`$, since $`2\le k\le m-1`$. This gives $`\beta(P^+)\ge m-2`$. Also $`(|B|-2)^2\le [2(m-3)/(m-2)]\binom{|B|-1}{2}`$, giving $`\sum (|B|-2)^2\le(m-3)^2`$ and $`g_2(P^+)\ge (m-2)(m-3)-(m-3)^2=m-3`$. Higher coefficients are nonnegative by rank-three positivity. Consequently the simple size-only threshold

```math
\sum_{L\ \mathrm{exceptional}}(|L|-1)\le m-2
```

suffices for lower-rank transfer: the linear coefficient of $`C(t)`$ is its constant minus the number of exceptional lines, so it is at most $`m-3`$ (or zero when there are none). In particular, if all exceptional lines are pairwise disjoint, this threshold holds, whether or not they collapse at the same set X. A single exceptional line can have up to $`m-1`$ points. This includes, rather than assumes away, arbitrarily long lines.

## 2. Lower-rank budgets at a point

Fix $`a\in A`$ and choose any nonempty collection $`\mathcal S_a`$ of exceptional lines through $`a`$ (valid also when $`A`$ nonuniform). In $`M/a`$, retain one representative of each chosen line minus $`a`$, deleting all other points of $`A-a`$. Representatives from distinct lines give distinct elements on the rank-two $`A/a`$ flat. If only one retained, freely add one new generic point on that flat *before* deleting the other points. This is a genuine lower-rank matroid $`W_a`$ on $`J+D`$, with $`k=\max(2,|\mathcal S_a|)`$ simple rank-two ports $`D`$, preserving quotient $`Q`$ after contracting them. $`W_a|J=N`$ has full rank $`r-1`$. Its generic model $`\widehat W_a`$ is obtained by freely placing all $`k`$ ports on that same flat (principal extensions then delete originals) and has a clonal block $`D`$.

All deviations from the generic rank in $`W_a`$ occur only with a **single** port $`b\in D`$, $`d(X)=1`$ and $`X+b`$ not increasing rank. If $`d=0`$, losing the port would prevent adding the full rank-two flat from increasing by two; if $`d=2`$, adding any port leaves rank unchanged already in the generic model. With two or more ports the rank is already fixed by Q. For distinct ports the omitted open caps are disjoint: at a violating generic vertex $`I+b`$, $`I`$ has rank $`r-2`$ in N and $`r-3`$ in Q, and saturates its X. Were a different port's bound not at least one unit slack, $`I`$ would also saturate the second X', so both distinct ports would collapse after the single loss-one flat $`\mathrm{cl}_N(I)`$, impossible. The vertex-sum argument and signed-by-dimension valuation give exact additive correction sum. Replacing all ports except b by generic ones gives only its defect; clonal slicing on the free ports reduces that difference to keep b plus one generic c (contraction of any generic port erases the difference). This yields exactly $`q_L`$ for the corresponding L. For a connected model after factoring the untouched components, this gives

```math
\sum_{L\in\mathcal S_a} q_L + g_{W_a}
= g_{\widehat W_a}
= g_{L_1} + [(k-1)+(k-2)t]\,g_{L_2}+t g_H.
```

To see the last equality, clonal slab 0/1 is series-parallel uniform factor $`g_{U_{1,k+1}}/t=1`$ times $`L_1`$ on J plus one port; slab 1/2 is factor $`g_{U_{2,k+1}}/t`$ times $`L_2`$ after contracting one and retaining another. Interior count1 slice is $`U_{1,k}\oplus H`$.

### The dimension-sign exception

Remove and factor all connected components of $`W_a`$ avoiding D: these persist under every generic replacement (the free points are placed along D in the other ground set). On the remaining set, if $`W_a`$ is connected, both $`\widehat W_a`$ and isolated models contain all its bases and are connected, so the exact equality written above holds. If $`W_a`$ is disconnected there are just two components meeting D, necessarily $`k=2`$ with one port each: for $`k\ge3`$, any three ports are a circuit, so all are in one component. The exceptional two-component case requires $`h_x=2`$, since if one port is generic padding it necessarily connects both nonzero directions whenever they lie in distinct components. Write $`W_a=W_1\oplus W_2`$ with ports $`b_1,b_2`$. Both isolated models and the generic model are connected, since introducing a point freely on the line spanning the old ports joins every component touched by the ports in each deletion, and deleting the old ports after the placement preserves these connections: this also follows from the basis descriptions of the series/parallel constructions below. Thus the closed-indicator sign changes for $`W_a`$, and $`\sum q_L=g_{\widehat W_a}+g_{W_a}`$ instead.

The original product $`g_{W_a}=g_{W_1}g_{W_2}=t g_{L_1}=t g_{L_2}`$. In fact $`L_1`$ is the **series connection** of $`W_1,W_2`$ over $`b_1,b_2`$ identified as the single generic port, and $`L_2`$ is their **parallel connection**. Compare their bases depending on whether zero, one or both old ports are present: series keeps none or maps one to the new port; parallel drops one or maps both to the new port. They give exactly deletion N and contraction H for $`L_1`$, deletion H and contraction Q for $`L_2`$. The Fink–Speyer product holds for series/parallel as well as 2-sum. For connectivity of an isolated model, retaining $`b_1`$ and replacing $`b_2`$ by generic c yields the series connection of $`W_2`$ with $`W_1`$ after **parallel extension** of $`b_1`$ by a duplicate: identify the duplicate with $`b_2`$ as c; replacing by a free point on the old line gives this identical rank function. (This follows also by inspecting bases: labels $`b_1,c`$ in the result correspond to 0/1/2 old directions; when only c, it is generic across the two old components.) Thus it is connected; the generic model contains it.

## 3. Allocating the budgets

The incident-port budgets give the stated reduction for arbitrary line sizes, including overlapping exceptional lines. The only cocircuit-wide case left is *every* line exceptional. The budget calculations follow.

Let $`P=M|A`$, $`m=|A|`$. Sum $`C_0=\sum_\mathrm{exc}(\ell-1)`$ and $`C_1=\sum_\mathrm{exc}(\ell-2)`$; let $`\eta_0,\eta_1`$ be the same sums on nonexceptional lines. Set $`C_i^*=C_i+\eta_i`$ and $`b=\beta(P^+)-(m-2)\ge0`$. By the simple rank-three line formulas and counting every pair once,

```math
C_0^*=2m-3+b,\quad
g_2(P^+)=2C_0^*+C_1^*-4m+6,\quad
g_3(P^+)=C_0^*+C_1^*-3m+6.
```

Use two allocations. Choose $`p,q`$ in the same nonexceptional line $`L_0`$. For each exceptional line select $`\ell-1`$ points avoiding $`p,q`$ for the constant allocation. Independently choose any third point $`w`$ distinct from them and select $`\ell-2`$ per line avoiding $`p,q,w`$ for the linear allocation. Both are feasible since an exceptional line cannot contain p and q. A location with $`h>0`$ selected lines uses the exact local budget for these lines, or generic padding up to two ports if $`h=1`$. Write $`q_i^1,q_i^2`$ for the numbers of locations of load one and at least two in allocation i. Any eligible point outside $`L_0`$ with both exceptional spokes to p,q is selected by *both* spokes (forced since each excludes one point). The remaining locations outside $`L_0`$ can be charged to other nonexceptional lines through p or q, at most $`\eta_0-(|L_0|-1)`$ of them, and within $`L_0`$ at most $`|L_0|-2`$. Hence $`q_0^2\ge m-1-\eta_0`$ and $`q_0^1\le\eta_0-1`$. There are at most $`m-2`$ and $`m-3`$ active locations in the two allocations.

**All port models connected after factoring untouched components.** Usage of $`g_{L_1}`$ and $`t g_H`$ fits their generic multipliers by active-location counts. Usage of $`g_{L_2}`$ in degrees 0,1,2 has scalars respectively

```math
C_0-q_0^2,\quad C_0-2q_0^2-q_0^1+C_1-q_1^2,\quad C_1-2q_1^2-q_1^1.
```

Constant cost ≤ $`\beta(P^+)`$ from $`q_0^2`$ bound. For linear, sufficient and necessary to the algebraic comparison is

```math
b+\eta_0+\eta_1+2q_0^2+q_0^1+q_1^2\ge 2m-3.
```

For quadratic, if $`b\ge m-3`$ it already fits even without subtracting any load terms. If $`b=m-4`$, it fits by the subtraction of at least one if $`C_1>0`$, else zero cost. For linear when $`b\ge m-3`$: use the lower bound on $`q_0^2`$ if $`\eta_0\le m-2`$, direct comparison if $`\eta_0\ge m`$, and if $`\eta_0=m-1`$ the one possible missing unit is supplied by any active constant location; no active location means no corrections. For $`b=m-4`$, the same arguments resolve $`\eta_0\le m-3`$ and $`\eta_0\ge m+1`$. At $`\eta_0=m-2`$, $`C_0=2m-5>m-1`$, thus there are two active locations, at least one with load ≥2, giving three units. At $`\eta_0=m-1`$, $`C_0=2m-6>m-1`$ for $`m\ge6`$, giving two active; for $`m=5,b=1`$, there are two triples covering all points, so max number of lines through one point is at most 3 and $`C_0=4`$ again forces two active. At $`\eta_0=m`$, one active location suffices.

**If any port model is disconnected even after factoring untouched components**, then as in the dimension audit $`g_{L_1}=g_{L_2}=g_H`$ (the same two old components with series connection, parallel connection and 2-sum). Pool the three coefficients. Generic scalar budgets const/linear/quadratic are $`C_0^*,\,2C_0^*+C_1^*-2m+2,\,C_0^*+C_1^*-2m+3`$. A load $`h>0`$ uses $`k+(k-1+\mathbf1_\mathrm{disc})t`$, $`k=\max(2,h)`$, with disc possible only at $`h=2`$. Aggregate constant cost $`C_0+q_0^1`$ fits since $`q_0^1\le\eta_0-1`$. Linear cost ≤ $`C_0+C_1+(m-3)`$, quadratic cost ≤ $`C_1`$. Hence linear fits when $`b+\eta_0+\eta_1\ge m-2`$, quadratic always. The only issue for $`b\ge m-4`$ is $`b=m-4,\eta_0=1,\eta_1=0`$. Then all eligible constant locations have load at least two, and $`C_0=3m-8>2(m-2)`$ for $`m>4`$; at least one has load ≥3, where disc overrun cannot occur, saving the one unit required.

**Why $`b\ge m-4`$ outside near-pencils.** Let the longest line have size $`k`$, $`s=m-k`$. The longest-line outside-pair proof gives $`b\ge(k-2)(s-1)`$. For $`k\ge4,s\ge3`$ this is ≥ $`m-3`$; for $`s=2`$ it is $`m-4`$. For $`k=2`$ the bound follows from no long lines. For $`k=3,m\ge8`$, $`\#`$ triples ≤ $`\binom m2/3`$, giving $`b\ge m-3`$; for m=7 at most 7 triples, b≥3; m=6 at most 4 triples (each point occurs in ≤2, incidence), b≥2; m=5 at most 2 triples (two already cover all five with one common point, no third can fit), b≥1. $`m=4,k=3`$ is near-pencil. The uniform small case m=3 was handled above.

**Near-pencil separate check** $`K`$ of size $`m-1`$ and one point $`z`$ outside, $`m\ge4`$: then $`\beta(P^+)=m-2,\ g_2(P^+)=m-3,\ g_3(P^+)=0`$. If K nonexceptional, choose p,q on K, assign their exceptional spokes to z (load ≤2), and all other exceptional spokes to their K endpoints (loads one). No linear allocation; constant $`L_2`$ cost ≤m−2 (if all spokes exceptional z has load two), linear cost ≤1 only for disconnected load-two z, fits. If K exceptional, choose p,q as the endpoints of a nonexceptional spoke $`z,p`$, and $`w\in K-\{p\}`$. Assign K to all $`m-2`$ eligible K points in the constant allocation, and every exceptional spoke to its leaf there; loads one or two. Any load two retains all directions in $`A/a`$ after deleting parallel copies, hence $`W_a`$ is connected by 3-connectivity of M (no extra dimension cost). Constant $`L_2`$ cost m−2, linear zero. Linear allocation gives precisely one K correction to each m−3 eligible location; its $`L_2`$ linear total is m−3 and quadratic zero. The other multipliers fit by active-location counts. Thus arbitrary rank-three cocircuit with one nonexceptional line is settled by lower-rank positivity, including near-pencils.

This is conditional only on the standing lower-rank positivity bound and the checked linewise corrections and port budgets. It does not assert unrestricted rank six, nor give a general proof when every line of every rank-three cocircuit is exceptional.

## References used

- Fink and Speyer, [K-classes of matroids and equivariant localization](https://arxiv.org/abs/1004.2403), Theorem 9.3 for direct sums, 2-sums, and series and parallel connections.
- Speyer, [A matroid invariant via the K-theory of the Grassmannian](https://arxiv.org/abs/math/0603551), simple rank-three line formulas.
