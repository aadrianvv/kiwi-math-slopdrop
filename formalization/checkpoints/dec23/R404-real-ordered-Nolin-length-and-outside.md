# R404: from a single literal supercritical rectangle to both outside tails

**Strict, conditional on identified ordinary percolation inputs. Not the ranked Stauffer theorem.**

`Nolin.single_disk_subset_alternating_word` crops genuine 4-arm disk paths to the actual rhombus endpoint convention. The four directions at the central hex are distinct and in cyclic order. The physical midpoint order and the rhombus edge enumeration agree after a computed cyclic rotation of each possible (not necessarily consecutive) quadruple. The two endpoints on each rim are uncolored. Loop erasure and cropping preserve disjointness and match each interior arm color to its actual cyclic word. This is the lower-bound direction: no comparison of unordered 4-arms with the alternating event is assumed. The centered sharp disk input gives a positive uniform lower for $L^{5/4}\pi^{alt}_4(0,L)$ at large integer $L$.

`Nolin.upper_characteristic_length` then yields $L(p)\le K|p-1/2|^{-4/3}$ from the **upper** ordinary characteristic product near $1/2$ and boundedness on its complement. This does not assume the target exponent for $L$. For the literal first minority square, the latter boundedness is also derived in the separately checked `Dec23NolinCrossingLength`.

`Nolin.minority_strip_failure` uses five real length-four majority crossings and four transverse overlaps. True intersection or gluing of triangular lattice crossings, all-parameter rotation and translation, Bernoulli color reversal, and a union bound give both the minority open short crossing in the six-high attachment rectangle and the minority closed short crossing in the sixteen-high exterior rectangle, at the common factor 9. `outside_decay_from_four_by_one` scales both estimates using the new upper bound on $L$, giving the original exact `OffCriticalCrossingDecay` needed for the rank-seven result.

The only raw exponential rectangle premise is the **supercritical majority-color** 4-by-1 estimate, at its own characteristic length $L_\epsilon(p)$, [van den Berg–Nolin (2021), §2(ii), (2.4)](https://ir.cwi.nl/pub/30723/30723.pdf#page=18). See also [Nolin (2008), §7.3/7.4, Proposition 34 and the uniform decay lemma](https://arxiv.org/pdf/0711.4948). This does not assume a power of $|p-1/2|$ in that premise, a minority statement, a separate estimate for each geometry, or finite-volume cluster tails. The sharp disk amplitude is the distinct DGLZ original event; no claim that any primary paper has been ported in full.

Sources: `Dec23NolinSingleHexLower` 1d3f213c4ad76229aa48eca94ba32b8e6b7f9190, `Dec23NolinUpperLength` b4217220dd69a1775826f2326645785f02a3d164, `Dec23NolinFourStripGrowth` 2cade67d046924cff5a7a02c32445496ef940bff, `Dec23NolinOutsideAtPhysicalScale` 44940a20f0b30b927d8b9ccb8907c63dd54ffaf9. Native combined original-declaration run `lean -j1 -DwarningAsError=true --error=hasSorry --stdin` exit 0. Driver SHA256 including final newline: `07d5677b81a1e83bab6fe87a823b3250bcda9076cbc7f19f70d986d161e0a93e`. This is a joint strict proof/audit, not a cold project rebuild.

```text
'KiwiLean.R404.Triangular.Nolin.single_disk_subset_alternating_word' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'KiwiLean.R404.Triangular.Nolin.critical_ordered_lower_of_disk' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'KiwiLean.R404.Triangular.Nolin.upper_characteristic_length' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.Nolin.minority_strip_failure' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.Nolin.outside_decay_from_four_by_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
