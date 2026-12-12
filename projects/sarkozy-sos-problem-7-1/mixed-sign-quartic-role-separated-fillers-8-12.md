# Role-separated clean quartic fillers of 8 and 12

> **Verification campaign (2026-12):** VERIFIED — [report](../../review/reports/p3g.md) (as part of entry P3g; scope, credit and replay are in the [universal-lift note](mixed-sign-quartic-universal-clean-lift.md#statement-and-scope-added-in-the-verification-campaign)).

Let $`a,b`$ be distinct coprime positive integers with $`a\ne2b`$ and $`b\ne2a`$. Put $`F=a(x_1+x_2)-b(y_1+y_2)`$ and $`g_E(d)=\#\{(x,y)\in E^2:ax-by=d\}`$. A positive target $`n`$ is *clean* if every positive $`d`$ with $`g_E(d)g_E(n-d)>0`$ has even $`g_E(d)`$.

**Lemma.** For any finite $`E`$, any clean $`n>0`$, and any finite list of protected targets other than $`n`$, there is an increasing extension adding exactly 8 (or exactly 12) ordered representations at $`n`$, keeping $`n`$ clean and preserving every protected count. The two packets use only six and eight new values, respectively. Thus any deficit divisible by four and at least eight can be filled. The lemma applies across the coprime opposite-pair quartic family apart from the stated coefficient ratios.

## A finite two-color counting rule

Use the following two pairs of sets $`(P,Q)`$:

```math
(\{0,1\},\{0,1,2\}),\qquad(\{0,1,2,4\},\{0,2,3\}).
```

The numbers $`d(p')=\#\{p\in P:p+p'\in Q\}`$, listed over $`p'`$ in increasing order, are $`(2,2)`$ and $`(2,2,2,0)`$, respectively. In either case all are even; their total is 4 or 6.

Choose integers $`H=16`$ and $`T`$ sufficiently large depending on $`a,b`$. Each new element will have an integer physical slope times a common parameter $`U`$, plus an integer constant. Make $`U`$ large at the end. Terms of order $`T`$ in the slopes lock the signs in a full tuple; terms of order $`H`$ separate a positive binary gradient from its negative complement.

## Case $`b`$ odd

Use the following three *classes of elements of the same set*:

```math
X_p=b(T+H+p)U+r\ (p\in P),\quad
Y_q=a(T+q)U+s\ (q\in Q),\quad
Z=a(T+2H)U+v.
```

Choose integers $`r,s,v`$ with $`2ar-b(s+v)=n`$, possible since $`\gcd(2a,b)=1`$.

Any full tuple on new labels with zero slope must use the $`bT`$-class positively and $`aT`$-classes negatively. Indeed, relative to the intended leading coefficient zero, $`i`$ positive slots using an $`aT`$-class and $`j`$ negative slots using a $`bT`$-class change that coefficient by $`(a-b)(ai+bj)`$, which can vanish only for $`i=j=0`$. For sufficiently large $`T`$ no nonzero coefficient of $`T`$ is canceled by the bounded offsets. Then $`H`$ forces one $`Y`$ and one $`Z`$, and the residual tag equation is $`p+p'=q`$. These quartets all give $`n`$. There are $`2\sum_{p'}d(p')`$ ordered tuples, counting both negative orders.

The positive binary source paired with a witness $`(X_{p'}, Z)`$ has slope $`ab(H-p')>0`$ and comes from $`(X_p,Y_{p+p'})`$. Its fiber consists of exactly $`d(p')`$ pure witnesses. Values of $`p'`$ give distinct slopes, and any additional witness combined with the indicated complement would have to be a full fixed tuple, for which the allowed slot classes have just been proved. The complementary slope of $`(X_{p'},Z)`$ is negative.

## Case $`b`$ even, so $`a`$ odd

Use instead

```math
X=bTU+r,\qquad Z_q=b(T+2H+q)U+v\ (q\in Q),\qquad
Y_p=a(T+H+p)U+s\ (p\in P).
```

Choose $`a(r+v)-2bs=n`$, using $`\gcd(a,2b)=1`$. Sign locking is the same. In the zero-slope full tuples the positives are one $`X`$ and one $`Z`$; the negatives are $`Y_p,Y_{p'}`$; the remaining equation is again $`q=p+p'`$. Now the positive source is $`(Z_{p+p'},Y_p)`$ with slope $`ab(H+p')`$, and its complement is $`(X,Y_{p'})`$. The positive fiber again has $`d(p')`$ witnesses. There are two positive slot orders and $`\sum_{p'}d(p')`$ ordered choices of the other tags.

## No proper partial zero slopes, and protection

For a proper sublist of the four slots, all assigned new slopes have leading part $`aT`$ or $`bT`$, strictly positive. Same-sign sublists cannot cancel. In a one-positive/one-negative sublist the leading terms can cancel only in the intended roles, as $`a\ne b`$; their $`H`$-offsets differ by $`H`$, so the remaining parts cannot cancel. In a two-positive/one-negative sublist, divide the leading coefficient by $`b^2`$ and put $`t=a/b`$. The possible positive totals are $`2t^2,t^2+t,2t`$, and the negative magnitude is $`1`$ or $`t`$. Equality for a positive rational $`t`$ requires $`t=1/2`$: the other possible equations with positive roots of $`t^2+t=1`$ or $`2t^2=1`$ are irrational. Likewise one positive and two negatives could only cancel at $`a=2b`$. These excluded ratios are precisely the rational triple resonances in this check. Thus choose $`T`$ so there are no proper nonempty zero slopes and so the physical slopes of the distinct new elements are distinct.

Any full tuple mixing old and new values has nonzero $`U`$-slope by the proper-sublist check. Any pure new full tuple not counted above also has nonzero slope. Choose $`U`$ large enough for positivity, distinctness, increase above $`E`$, the sign statements, and avoidance of all unintended tuple contributions at the designated and protected sites. At $`n`$ the old and new involved fibers cannot mix: using a witness from the other packet or from mixed old/new slots together with an existing complement would create a mixed full tuple. The same argument preserves the fibers at protected sites using their old complements. Thus the old clean contribution stays clean; each pure positive fiber is even; and nothing else is introduced at the designated sites.

Finally $`8x+12y`$ represents every multiple of four from eight onwards. Iterate the independently placed packets to adjust the count.

## Scope

This is a uniform solution to adjustment *after* cleaning. It does not show how to clean every newly encountered target while keeping all prior counts fixed, or bound the pre-adjustment count over a cleaning schedule. Moving side targets born during the packet insertion need not be clean. The useful transferable structure here is to separate the two signs of the carried binary sources by role offsets, and place the parity condition only on the positive side.
