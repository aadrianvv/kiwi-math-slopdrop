# Shared-parameter repair through the protected 58 / current 64 example

> **Verification campaign (2026-12):** VERIFIED — [report](../../review/reports/p3g.md) (as part of entry P3g; scope, credit and replay are in the [universal-lift note](mixed-sign-quartic-universal-clean-lift.md#statement-and-scope-added-in-the-verification-campaign)).

Let $`F=2(x_1+x_2)-3(y_1+y_2)`$. The example where matching protected fibers obstructs the Cartesian procedure does admit a repair using different tag menus on a shared parameter. This is a finite repair certificate, not a proof of an infinite schedule.

## Exact tag formulation

Let $`E`$ be finite and assign a finite set $`S_x\subset\mathbb Z_{\ge0}`$ containing 0 to each $`x\in E`$. Put $`E_U=\{x+sU:x\in E,\ s\in S_x\}`$. For each old source $`d`$ define

```math
K_d(t)=\sum_{\substack{x,y\in E\\2x-3y=d}}
\#\{(s,v)\in S_x\times S_y:2s-3v=t\}.
```

Take $`U`$ larger than the span of all old binary constants, the diameter of $`E`$, and $`|n-d-e|`$ for the finitely many certified targets $`n`$ and old binary constants $`d,e`$. Then distinct copies remain distinct, the actual binary fiber at $`d+tU`$ has count $`K_d(t)`$, and a pair of sources makes a tuple at $`n`$ exactly when their old constants are complementary and their tag gradients cancel. In particular

```math
R_{E_U}(n)=\sum_{d,t} K_d(t)K_{n-d}(-t).
```

At a protected site every old tuple persists, so protection is equivalent to having no contributions at nonzero $`t`$ and no zero-gradient increase in any involved fiber. At a current site every involved growing-positive source is even exactly when $`K_d(t)`$ is even for all $`t>0`$ with $`K_{n-d}(-t)>0`$; the involved zero-gradient sources in the parity range need the separate condition at $`t=0`$.

## The row-template criterion and its obstruction

The known whole-row menus are $`X=\{0,6,21,39,48\}`$, $`Y=\{0,4,10,16\}`$. Give $`X`$ to each origin in $`P`$, $`Y`$ to each origin in $`Q`$, their union to origins in both, and just zero to all other origins. The nonzero $`Y`$-tags are all 1 modulo 3 and the $`X`$-tags are 0 modulo 3. Thus no positive slot can use a nonzero $`Y`$-tag in a zero-gradient quartet. Also at least one negative tag must be a nonzero $`Y`$-tag, since $`2(X+X)\cap3(X+X)=\{0\}`$. Each fresh quartet therefore projects to an old tuple containing a directed incidence $`P\times Q`$. Conversely, any such incidence in an old tuple can be copied at tags $`(6,4)`$, creating a new fixed tuple. This gives exact protection for this one axis.

On this axis the positive complementary gradients from the union of menus are $`12,30,48,66`$. For a source with positive origin in $`P`$ and negative origin in $`Q`$, each of these has count two (including when the negative origin also lies in $`P`$), and the zero has count two. For a negative origin outside $`Q`$ there is one witness at 12 and otherwise none at positive complementary gradients, whether or not that origin lies in $`P`$. The only complementary pair realizing gradient $`-12`$ is $`(0,4)`$. Thus the extra check beyond zero-gradient repair is that the number of old witnesses $`(x,y)`$ of $`d`$ with $`x\in P,y\notin Q`$ be even whenever $`n-d`$ has an old witness whose negative origin lies in $`Q`$.

For the old set $`E=\{1,3,5,9,16,22,25\}`$, with $`58`$ protected and $`64`$ current, zero repair of $`47`$ needs the only old witness $`(25,1)`$ to belong to $`P\times Q`$. Protection then forces $`22\notin P`$ (using the protected witness $`(22,1)`$ at 41) and $`5\notin Q`$ (using the protected witness $`(25,5)`$ at 35). The other old witness of 35 is $`(22,3)`$, so the source $`(d,t)=(35,12)`$ has just one witness. Its complement $`(29,-12)`$ is present from $`(16,1)`$. A finite Cartesian product of such template axes has the same obstruction: repair of 47 requires at least one axis selecting $`(25,1)`$, and one can check the same defect on that axis with all other gradient coordinates zero. On the other axes there are no extra zero-gradient witnesses of 35, because protection of 58 forbids them. For the complement of the defect, take the indicated $`-12`$ on the selected axis and all-zero tags on the others.

## An eight-copy shared-axis certificate

The following actual physical tags use one common parameter and are not restricted to the two whole-row menus:

| Old origin $`x`$ | $`S_x`$ |
| --- | --- |
| 1 | $`0,4`$ |
| 3 | $`0,6`$ |
| 5 | $`0,2`$ |
| 9 | $`0`$ |
| 16 | $`0,15`$ |
| 22 | $`0,12,15`$ |
| 25 | $`0,6,18`$ |

Take any integer $`U>210`$. At 58 the involved old sources $`17,23,29,35,41`$ each keep count two at gradient zero, with no complementary gradients other than zero. Thus $`R_{E_U}(58)=20`$. Here is the full list at 64; the notation $`t:m`$ records the gradients that actually have complements, with their counts $`K_d(t)=m`$.

| Source constant $`d`$ | Involved $`t:m`$ at 64 |
| --- | --- |
| 17 | $`0:2`$ |
| 23 | $`-18:1,0:2,12:2`$ |
| 29 | $`-12:1,-6:1,0:2,18:2`$ |
| 35 | $`-18:1,0:2,6:2,12:2`$ |
| 41 | $`-12:1,0:2,18:2`$ |
| 47 | $`0:2`$ |

Thus the ordered count at 64 rises from 20 to 44. Every binary source of positive value involved at 64 has even count; all remaining odd fibers in the table have negative actual source, since $`U>210`$. In particular the troublesome $`35+12U`$ now has the two witnesses of origins $`(25,5)`$ and $`(22,3)`$, with tags $`(6,0)`$ and $`(15,6)`$, respectively. The old protected fiber counts themselves are unchanged. The table was checked both by affine-gradient enumeration and by direct integer convolution at $`U=1000`$.

## Scope

This removes the obstruction for this particular protected/current pair, even though no Cartesian product of the stated row template suffices there. It does not show that arbitrary previously fixed sites admit such a shared-axis extension.
