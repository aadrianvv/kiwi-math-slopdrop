# All other cases reduce to high nonhooks; index twelve through radius fifteen

`optimal_of_high_nonhooks` proves the complete exact signed classification at the prescribed source in any degree at least 65, **conditional only on the high-first-four-row-sum nonhooks in that degree**. Hooks, the complete low-sum family, the height-at-most-four boundary and the exceptional flip signs do not require new hypotheses.

`twelve_through_fifteen` unconditionally proves those remaining high nonhooks at parity index twelve and arm radius at most fifteen. At larger radii `twelve_high_remaining` narrows the possible exceptions to twelve (radius, fourth-column height) pairs with three stated Ferrers bounds. `both_of_five_row_majorant` realizes the actual two signs from a checked five-row Hall layout, independently of the depth-four large-index theorem. No full ranked-entry completion is claimed.

The three endpoint modules were strictly compiled with the repository’s pinned Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`; their actual `#print axioms` output and source/object hashes are below. The TSV inventories all 1168 local dependency **sources**. It is not a claim that every earlier provider has had a new independent source/object replay in this checkpoint. The prior [low midwidth](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/0766250289647f9f67bc15a9dabdc8ae6485f864/formalization/audits/S0047-Low-Four-Midwidth-Complete-Dec25.md) and [depth-four high](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/50a3e42c72cde281658848d0f42498a26283257a/formalization/audits/S0047-Depth-Four-High-Dec25.md) native receipts remain separate.

### EnlargedAdaptiveIndexComplete

`source edc906ca230be9f1f5e4e77dc447cd10a8f433f7371a72392f2b48769a601dbb`  
`object 2bb6abc0c2ad5f883ef278a2cdc96485c2e7a35aefd9add604eb170b749342c2`

```text
'KiwiLean.S0047.optimal_of_high_nonhooks' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### EnlargedTwelveAboveFifteen

`source 727a937ddd5115022973265e2ef096b972100a87c8c6b1dfa35a345ff48fcb20`  
`object 541e9ff31746045de9ab1bfd826cc57711c27e277aef58ac25bf3b1da36e05aa`

```text
'KiwiLean.S0047.Adaptive.twelve_high_remaining' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.S0047.Adaptive.twelve_through_fifteen' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### EnlargedFiveRowMajorant

`source 8900a09f9e4e4efd7571f467006829cc172ba5467cb903f36b646a400995f7f2`  
`object 2a7d1fc097f790dfc0ca5aa4e4bb1b48200b1e5f24d5ee062df6a479af902e46`

```text
'KiwiLean.S0047.ColumnLR.both_of_five_row_majorant' depends on axioms: [propext, Classical.choice, Quot.sound]
```
