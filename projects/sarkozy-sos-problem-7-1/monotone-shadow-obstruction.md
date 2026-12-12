# Above-maximum extensions cannot clean all the first shadows

> **Verification campaign (2026-12):** VERIFIED — [report](../../review/reports/p3g.md) (as part of entry P3g; scope, credit and replay are in the [universal-lift note](mixed-sign-quartic-universal-clean-lift.md#statement-and-scope-added-in-the-verification-campaign)).

Consider $`R_A(n)`$ for $`2x_1+2x_2-3y_1-3y_2=n`$, and put $`g_A(t)=\#\{(x,y)\in A^2:2x-3y=t\}`$. A target is clean if its count is finite and every positive binary source with a represented complement there has even multiplicity.

Take the [six-label filler](mixed-sign-quartic-first-shadow-and-in-band-repair.md) for an **odd** $`n>0`$. Its labels are

```math
P_i=3(T+H+i)U+n\quad(i=0,1),\qquad
Y_j=2(T+j)U\quad(j=0,1,2),\qquad Z=2(T+2H)U+n,
```

where $`B=6U>n`$, $`H=16`$, and $`T`$ is sufficiently large. Write $`E`$ for the six labels and $`d_0=2P_0-3Z=-HB-n`$.

**Proposition.** No extension $`A\supseteq E`$ obtained solely by adding labels greater than $`\max E`$ can preserve $`R_A(n)=8`$ and make all sixteen targets $`n+B,n+2B,\ldots,n+16B`$ clean. There is no restriction on the number, new scales, or affine pattern of the labels added. In fact it suffices to assume that the only labels below $`Z`$ in $`A`$ are the three $`Y_j`$.

**Proof.** Write $`f(k)=g_A(d_0+kB)\bmod 2`$ wherever the fiber is finite. At $`n`$, the old pair $`(P_0,Y_j)`$ supplies a complement to $`d_0+jB`$. Preservation of the count fixes each fiber for $`j=0,1,2`$, giving

```math
f(0)=1,\qquad f(1)=1,\qquad f(2)=0.
```

Indeed the only old witnesses at these sources are $`(P_0,Z)`$ and $`(P_1,Z)`$ for $`j=0,1`$; $`j=2`$ has none. This follows by comparing leading $`T`$-coefficients in $`2x-3y`$ and then offsets in $`B`$.

For $`\delta=1,\ldots,16`$, fix the positive coordinate $`P_0`$ at target $`m_\delta=n+\delta B`$. Join distinct labels $`y,z`$ by an edge if $`2P_0+2x-3(y+z)=m_\delta`$ for an $`x\in A`$. There is at most one $`x`$ for each pair. The graph is bipartite on the parity classes because $`m_\delta`$ is odd, and has finitely many active edges since $`R_A(m_\delta)`$ is finite. The degree at $`y`$ is

```math
g_A(m_\delta-2P_0+3y),
```

and its complement $`2P_0-3y`$ is represented. For $`y\ge Z`$ the argument of this degree is at least $`(H+\delta)B+2n>0`$. Cleanliness therefore makes all these degrees even. The remaining labels $`Y_0,Y_1,Y_2`$ lie on the even side and have degree parities $`f(\delta),f(\delta+1),f(\delta+2)`$. Equality of the two degree sums yields

```math
f(\delta)+f(\delta+1)+f(\delta+2)=0\quad\text{in }\mathbb F_2.
```

Starting from $`f(1)=1,f(2)=0`$, this forces the periodic pattern $`1,1,0`$ on indices $`1,\ldots,18`$ (ones exactly at indices $`0,1\bmod 3`$). In particular $`f(18)=1`$. But at $`\delta=16`$ the source $`d_0+18B=2B-n>0`$ has an old complement $`(P_0,Y_2)`$. Its positive multiplicity is odd, contradicting cleanliness. $`\square`$
