# A finite obstruction to increasing positive-fiber repair

> **Verification campaign (2026-12):** VERIFIED — [report](../../review/reports/p3g.md) (as part of entry P3g; scope, credit and replay are in the [universal-lift note](mixed-sign-quartic-universal-clean-lift.md#statement-and-scope-added-in-the-verification-campaign)).

For a finite set $`E`$ put $`g_E(d)=\#\{(x,y)\in E^2:2x-3y=d\}`$ and $`R_E(n)=\sum_d g_E(d)g_E(n-d)`$. Call a positive target clean if every positive involved source $`d`$ with $`g_E(d)g_E(n-d)>0`$ has even count.

**Proposition.** Let $`E=\{1,3,5,10,13\}`$. Then $`R_E(7)=8`$, and no extension adjoining only values greater than 13 can make 19 clean while preserving $`R_E(7)=8`$. The conclusion holds for finite extensions and for infinite extensions with finite counts at both 7 and 19.

**Proof.** Directly enumerate the 25 binary pairs. The complementary pairs at 7 are $`\{17,-10\}`$ and $`\{11,-4\}`$; in each pair the positive source has two witnesses and the negative source one. Thus $`R_E(7)=8`$. With the fixed positive context 13 at target 19, form the graph on the extended set $`E'`$ whose edges are pairs $`\{y,z\}`$ such that $`2x-3(y+z)=-7`$ for some $`x\in E'`$. Each edge determines $`x`$ and gives an ordered full tuple at 19 with one positive coordinate fixed to 13. The graph is therefore finite on its nonisolated vertices if $`R_{E'}(19)`$ is finite. It is loopless since $`3(y+z)-7`$ has to be even, so $`y+z`$ is odd. The degree at $`y`$ is exactly $`g_{E'}(-7+3y)`$. If that source has positive value and nonzero degree, its complement at 19 is witnessed by $`(13,y)`$; cleanliness at 19 forces the degree even. Only $`y=1`$ can have nonpositive source, since the next smallest value is 3. So the handshaking lemma forces the degree at 1 even as well. In $`E`$, $`g_E(-4)=1`$ (its witness is $`(13,10)`$). Thus $`g_{E'}(-4)`$ must increase. It has complementary source $`11`$ at 7 already present in $`E`$, so $`R_{E'}(7)>R_E(7)`$, as all counts are nonnegative and can only increase. ■

This rules out a particular extension invariant, not existence of an infinite set for the quartic.
