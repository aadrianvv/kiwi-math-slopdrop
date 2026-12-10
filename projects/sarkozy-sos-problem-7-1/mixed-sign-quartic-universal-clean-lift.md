# A role-separated clean lift for arbitrary finite patterns

For a coprime pair $`a,b>0`$, let $`R_{r,E}`$ count ordered representations by $`r`$ copies of $`+a`$ and $`r`$ copies of $`-b`$, using one finite set $`E`$ in all positions. The following finite construction works for $`r\ge2`$ and $`\max(a,b)>r`$. In particular it works for the open quartic $`(2,2,-3,-3)`$.

## A clean copy of an entire finite window

Given finite sets $`E`$ (the base pattern) and $`A_0`$ (any older values), and a finite window of targets $`[-K,K]`$, choose positive scales $`W\gg L\gg1`$. Use four fresh copies of each $`e\in E`$:

```math
X_{e,s}=bW+e+bLs,\quad s\in\{0,r\},\qquad
Y_{e,t}=aW+e+aLt,\quad t\in\{1-r,1\}.
```

All are distinct and above $`A_0`$. Write $`V`$ for this packet. Then for every $`|n|\le K`$,

```math
R_{r,A_0\cup V}(n)=R_{r,A_0}(n)+2r\,R_{r,E}(n).
```

In this window no mixed full tuple and no new proper partial tuple is introduced. Every positive binary source belonging to a fresh full tuple has even multiplicity, including in $`A_0\cup V`$. If a target is already clean in $`A_0`$, it stays clean; this statement does not repair old dirty tuples.

**Coarse-scale check.** Let $`p,u`$ be the counts of $`X,Y`$ values in positive slots, and $`v,q`$ the counts of $`X,Y`$ values in negative slots. Zero $`W`$-coefficient means

```math
(p-q)ab+ua^2-vb^2=0,\qquad p+u\le r,\quad q+v\le r.
```

Coprimality gives $`b\mid u`$ and $`a\mid v`$. If $`b>r`$, then $`u=0`$, and $`v>0`$ would give $`p-q=(v/a)b\ge b>r`$. If $`a>r`$, the symmetric argument also forces $`u=v=0`$. Thus the only coarse-scale cancellation is $`p=q`$ in the intended roles.

**Fine-scale check.** With $`p=q=k`$, the fine coefficient in units of $`abL`$ is $`r\ell-k`$, where $`\ell`$ counts the $`X`$'s with tag $`r`$ plus the $`Y`$'s with tag $`1-r`$. It vanishes only if $`k=0`$, or $`k=r,\ell=1`$. The latter uses all slots of the full form, and the one marked slot can be any of the $`2r`$ slots. The remaining constant is exactly the original base tuple's target, even when some base entries coincide.

The binary coefficients in the intended roles are $`-1`$ (one tag choice), $`r-1`$ (two choices) and $`2r-1`$ (one choice). A fixed fresh full tuple has exactly one marked slot, so a pairing of positive with negative slots uses only fibers at $`-abL+d`$ and $`(r-1)abL+d`$, with $`d=ax-by`$ a base value. The former are negative and the latter positive, with multiplicity $`2g_E(d)`$. They cannot meet old or wrong-role binary sources by the separation of scales. Choosing $`L`$ first to dominate the finitely many relevant constants and then $`W`$ to dominate the fine coefficients makes all these statements exact.

Thus an arbitrary finite seed can be lifted to a fully clean copy of its entire positive window, at the uniform cost of multiplying each count by four in the quartic case. The witnesses of the base pattern are relocated, not cleaned in place. The lifted pattern can be inserted alongside already clean frozen objectives if one wants the displayed additive increment.

## In the quartic: successive shadows can be cleaned monotonically, but at growing counts

Suppose $`r=2,\ a<b`$, with the same coprimality hypotheses. Keep the two $`Y`$-tags $`-1,1`$, but allow $`X`$-tags $`0,2,\ldots,2M`$, for $`M\ge1`$. Fix any finite $`M`$ before choosing $`W,L`$. For two fresh pairs in the correct roles, write the fine coefficient of a binary pair as $`2j-1`$. Its tag multiplicity $`F_M(j)`$ is

```math
F_M(0)=F_M(M+1)=1,\qquad F_M(j)=2\ (1\le j\le M),
```

and zero otherwise. The positive shadow band with index $`h`$ consists of the targets $`2(h-1)abL+n`$, where $`n`$ ranges over the bounded base output window. At band $`h`$, fresh full counts are multiplied by $`(F_M*F_M)(h)`$. For $`1\le h\le M`$ this is exactly $`4h`$, and every such positive target is clean on the fresh contributions: each positive fiber there has index $`1\le j\le M`$. In the central band $`h=1`$, the multiplier stays four for every $`M`$.

Choose the scales together for a prescribed final horizon. Start with the two $`X`$-tags $`0,2`$, and append one higher $`X`$-tag layer at a time (one copy per $`e`$). Appending tag $`2m`$ first affects band $`h=m`$: the smallest new binary index is $`m`$, and the smallest complementary index is zero. It repairs that band without changing earlier bands. Wrong-role terms of an all-fresh tuple have strictly negative coarse slope when $`a<b`$. For mixed old/new tuples, the only possible cancellation of the coarse slope has one correct fresh pair, with odd fine slope; hence these mixed tuples miss every displayed even-slope band, for scales chosen sufficiently large. All fresh tags $`2m`$ are above the earlier values. In particular there is a separate wrapper with an arbitrarily long finite run of above-maximum repairs, unlike the six-label seed whose particular low parity pattern forbids this.

This does not yield a bounded construction. The multipliers $`4h`$ grow with the number of bands repaired, and the next band has a new odd boundary source.
