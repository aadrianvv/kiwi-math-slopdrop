# Critical hook: genuine skew-Specht envelope

This is a partial checkpoint, not a split-square badge. Write $B_m$ for the sum over $0\le r<m$, the self-conjugate subdiagrams $\alpha$ of the actual staircase missing $r$ cells, and all partitions $\beta$ of $r$, of the complex dimension of equivariant maps from the actual cyclic skew-polytabloid representation to the ordinary Specht representation indexed by $\beta$.

The strict endpoints now prove $2B_m<m!$ for $8\le m\le27$ and $B_m^4\le 2^{7m}((m-1)!)^2$ for every $m\ge1$. In conjunction with the earlier factorial inequality this is the required comparison in every degree $m\ge8$. The counting argument uses the genuine skew generator, the sum of squares of the dimensions of the native irreducible Specht modules, and Cauchy with a partition count (including the exceptional sharp finite count $p(8)=22$). There is no new character-classification or Robinson–Schensted assumption.

**Not proved by this checkpoint:** the identity or bound relating the restricted signed hook trace to $B_m$, the ordinary multiplicity lower bound via branching, and the complete split-square theorem. `critical_from_skew_restriction` explicitly leaves the trace inequality and ordinary lower bound as premises.

Checked with Lean 4.35.0, mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`; strict warnings, no sorry, no nonstandard axioms. The top-level module's local closure comprised 34 modules. Receipts below are module, source SHA-256, compiled object SHA-256, elapsed seconds, followed by final axiom reports.

```text
KiwiLean.S0047.CriticalHookCauchy	e9c65f756810265ad0cd057503fa555a642517a3b562dc21e20e4fc96200d447	d33c773104d1d95fa47b1e0a9849f6440eea5561af59108b14c83419febe3f76	3.739
KiwiLean.S0047.CriticalHookSkewMultiplicity	b24cc84972e9c3d1e0a7c98a4e03cff34aae5b52a3e337611b54aecc56d55102	9ac398ddc5174a4ae4983ee40452e3ca13d284d35b247f54360a5cbfb3b6a1d1	3.978
KiwiLean.S0047.CriticalHookCharacterSquares	5354ca2589329ba5ae78f8aca83f1134cd85c2f81921261f2c58458822a5f6c6	4b15323b5a03bd586fcb38198f07bdf2abe631080c966688758659a9ec4f0363	3.020
KiwiLean.S0047.CriticalHookTrueBudget	ad1f6c2d4cd798dedf7a171ce8c079c909d951063922fb1a4366fe294ba55dc6	9a32e4e7ce118760cca80df373e88735cf666c0f582d310dbfba584a51bb4510	4.499
'KiwiLean.S0047.CriticalHook.skew_budget_small' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.S0047.CriticalHook.skew_budget_quartic' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.S0047.CriticalHook.critical_from_skew_restriction' depends on axioms: [propext, Classical.choice, Quot.sound]
```
