# A proof by counting affine slices

The [original product proof](PROOF.md) and [equality supplement](equality.md) give the statements and earlier arguments. The [Lean proof](../../../formalization/KiwiLean/R011Induction.lean) counts a largest fiber of each family. Its two key estimates come from charging coordinates and comparing successive binomial ratios. They dispense with entropy and external numerical certificates.

Write $c_j=4^{-j}\binom{2j}{j}$ and let $M(n,t)$ denote the claimed optimum, $\binom nt$ for $n\le 2t-1$ and $2^n c_t$ for $n\ge 2t-1$. The formulas agree at the boundary. We work with $|A\cap B|=t$ throughout. Complementing both families gives the [constant-union equality criterion](../../../formalization/KiwiLean/R011.lean).

## Reduction and affine coordinates

Induct on $n$. For $t=0$ the supports are disjoint, with equality precisely for full power sets on complementary supports. For $n<2t-1$ count each cross pair once for each common point. The two families through a given point, with it removed, have product at most $\binom{n-1}{t-1}$. Summing gives $t|\mathcal A||\mathcal B|\le n\binom{n-1}{t-1}$. Equality forces equality in every restriction, giving the full ground set against the complete level as in the [supplement](equality.md).

Now $t>0$ and $n\ge2t-1$. If at least half of $\mathcal A$ avoids a coordinate, keep those members and project $\mathcal B$ off it. If some $A$ uses the coordinate, projection is injective by the cross condition. Otherwise it loses at most a factor two. Since $2M(n-1,t)\le M(n,t)$, induction gives the bound.

Suppose then that every coordinate occurs in a strict majority on each side. A singleton family forces the full ground set against a subfamily of the $t$-level, and equality requires $n=2t-1$. Assume both families have more than one member.

Choose [pivot coordinates](../../../formalization/KiwiLean/R011Pivots.lean) independent modulo constants, maximal on each side. Every coordinate is affine in the pivot bits. The two ranks $a,b$ satisfy $k=n-a-b\ge1$. Indeed the directions of either affine hull annihilate every opposite member. Thus after choosing the first pivots, projection off them is injective on the opposite direction space. The equation given by any first member has nonzero constant $t$, costing one more dimension. Each pivot column has a negative entry, since its pivot entry is one and some opposite member contains that pivot.

## Two bounds on density

Write $x=|\mathcal A|/2^a$ and $y=|\mathcal B|/2^b$. Whenever an affine row involves $j\ge2$ unexposed pivots, expose all $j$. For each old pattern the fraction accepted is at most
$$
 \ell(j)=2^{-j}\binom{j+1}{\lfloor(j+1)/2\rfloor}=2c_{\lfloor(j+2)/2\rfloor}.
$$
Indeed, adjoining one bit for the binary output gives a single equation with nonzero coefficients. Flipping signs by complementing bits gives an antichain, so Sperner applies.

At termination, a negative row for each remaining pivot must also use an exposed pivot. Otherwise that row decreases from one to zero as the pivot increases, contradicting strict majority of both bits. Both pivot values occur by independence. Thus at least two pivots were exposed.

* **Rank bound.** For a remaining pivot, both values can work only on a proper affine hyperplane of the old bits. This covers at most half their cube. Adding the pivot therefore takes density $\rho$ to at most $\rho/2+1/4$. The [resulting caps](../../../formalization/KiwiLean/R011Cap.lean) $H(a)$ for ranks $2$, $3$–$5$, $6$–$7$, $8$, and $9$ or more are respectively $3/4,5/8,9/16,17/32,33/64$. With $3/4$ temporarily allowed at rank three, these caps dominate each $\ell$, satisfy $H(i)H(j)\le H(i+j)$, and survive the unary step. At rank three, six patterns would require all four containing each pivot, hence at least seven patterns.
* **Fiber bound.** Fix a largest fiber of the exposed pattern. Let $a-r$ remaining pivots vary there. Its size is at most $2^{a-r}$. Put $f(j)=\ell(j)$ except $f(6)=9/16$ to allow two triples. The [merge inequalities](../../../formalization/KiwiLean/R011Merge.lean) $f(i)f(j)\le f(i+j)$ and $f(i)/2\le f(i+1)$ for $i,j\ge2$ follow by successive binomial ratios. Merge the exposures and halve for each further fixed pivot. This yields $x\le f(r)$, $r\ge2$. Likewise $y\le H(b),f(s)$ with $b-s$ varying pivots.

## Charging the two fibers

Each varying pivot influences a disjoint set of rows on its own side, since no row uses two remaining pivots. Comparing two members differing at that pivot shows that each nonzero coefficient there is $\pm1$. Set the varying pivots to $1/2$ and keep the others fixed. This gives a point $p$ of the affine hull in $[0,1]^n$, equal to $1/2$ on every such support. Similarly obtain $q$ opposite. Bilinearity gives $p\cdot q=t$.

Each signed direction sums to zero on every opposite member. Any two coordinates occur together somewhere by strict majority. This rules out supports of size one or three, since two equal signs in a triple cannot cancel. A pair has opposite signs, so its two coordinates agree throughout the opposite family. A pair from the opposite side cannot touch it, since that swap would break the agreement.

[Charge](../../../formalization/KiwiLean/R011Charge.lean) $1/2$ per coordinate of a pair and $1/4$ per coordinate of any larger support. Each direction collects at least one. At each coordinate the two charges plus $p_iq_i$ are at most one, since a doubly charged coordinate has product $1/4$ and at most one charge of $1/2$. Consequently
$$
 t\le k+r+s,\qquad 2(a-r)\le n,\qquad 2(b-s)\le n.
$$

We also need the stronger bounds $a-r\le n-a$ and $b-s\le n-b$. Each varying pivot has a negative row outside its own pivot set. No two varying pivots share such a row, by the stopping rule. Thus the $a-r$ varying pivots on the first side use distinct rows among its $n-a$ nonpivots. The second side gives the other bound.

## The strict numerical comparison

[Numeric](../../../formalization/KiwiLean/R011Numeric.lean) proves $xy<2^k c_t$. Order $a\le b$. Reduce $k$ one unit at a time by replacing $(b,s,y)$ with $(b+1,s+2,y/2)$. This preserves the needed bounds, including $b\le s+a+k$, by merging with a block of size two. At $k=1$ we have
$$
 2t\le a+b+2,\qquad 2t\le s+2a+3,\qquad t\le r+s+1.
$$
The rank caps alone give $xy<2c_t$ for $a=2$ through $t=6$, for $3\le a\le5$ through $t=12$, and for $a\ge6$ through $t=14$, using $b\ge\max(a,2t-a-2)$.

In the first two ranges beyond those cutoffs, $i=\lfloor(s+2)/2\rfloor$ satisfies $i\ge t-3$ or $i\ge t-6$ respectively. Use $y\le2c_i$. The starting inequalities $(3/4)c_4<c_7$ and $(5/8)c_7<c_{13}$ propagate because $c_{j+1}/c_j=(2j+1)/(2j+2)$ increases.

For $a\ge6$, $t\ge15$, either $r=s=7$ and $t=15$ if both counts are below eight, or we may arrange $s\ge8$. The former uses $(35/64)(33/64)<2c_{15}$. In the latter $i\ge5$. For $r\le6$ or $r=7$, use $(9/16)c_5<c_{16}$ or $(35/64)c_5<c_{17}$ respectively. For $r\ge8$ put $j=\lfloor(r+2)/2\rfloor$ and use $2c_i c_j<c_{2i+2j-1}$ starting at $i=j=5$. All three comparisons propagate by the ratio inequality $c_{i+1}/c_i\le c_{m+2}/c_m$ for $m\ge2i+1$. This proves strictness with only fixed rational starting inequalities.

## Lifting equality and identifying the blocks

The induction carries a [rank condition](../../../formalization/KiwiLean/R011Lift.lean) at equality for $n\ge2t-1$. The ranks sum to $n-1$ and one family realizes every pivot pattern. The singleton case starts it. Equality through deletion requires exact doubling and cannot cross the threshold, where doubling is strict. Exactly one family doubles. Its rank increases by at least one, witnessed by the restored coordinate on the avoiding slice or by two members with identical projection. The other rank cannot decrease. The rank sum bound forces precisely these changes, preserving the condition.

Remove coordinates unused on one side, which maximality makes free on the other. On the active ground set take the family realizing the full pivot cube. A binary affine function on a full cube is constant, a bit, or its complement. Thus this family includes a fixed set and independently chooses one of two disjoint nonempty sets $P_i,N_i$ per pivot. Flipping a choice shows that every opposite member meets its two sides equally.

If all sides are singletons, these pairs and the fixed singletons are blocks. The opposite members are unions of $t$ blocks. Equality fills both families and forces the number of blocks to maximize $2^{-j}\binom jt$, hence $j=2t-1$ or $2t$.

Otherwise apply the [twin lemma](../../../formalization/KiwiLean/R011Twin.lean) to a side $X$ of size at least two. Half the first family avoids it. In each opposite projection fiber off $X$, the trace on $X$ has fixed size, by testing a member containing $X$. A level has at most $2^{|X|-1}$ elements. Applying the product bound after removing $X$ and iterating doubling forces equality in every fiber, hence every trace has size one. Balance gives the same on the paired side.

For side sizes $u,v$, removing both sides reduces the intersection to $t-1$, losing at most $2uv$ in the product. Since $2u\le2^u$ and similarly for $v$, we get $2c_t\le c_{t-1}$. This forces $t=1$ and $u,v\le2$. Activity leaves no other coordinates. Exchanging families gives the two blocks and their transversals. Restoring the free coordinates yields exactly the [listed maximizers](equality.md).
