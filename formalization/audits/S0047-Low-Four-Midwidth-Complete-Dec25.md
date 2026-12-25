# S0047 low-four-row midwidth closure (2026-12-25)

Native Lean 4.35.0, pinned Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679. Terminal compiler exit 0 with warnings as errors. Source SHA256 d04b904d53da17b140ef6ba0d26ed36ca0974f3670ad0eaba4a19cb58294a247; object SHA256 f32ef71f2bf1abb81df0f090ab54f7b7c1f04801bbffe5299ecbcf1b30b82583.

Both actual_last_narrow and all_low_four_midwidth_complete use only propext, Classical.choice, Quot.sound. The latter covers all n >= 65 at the specified large Tableau, for width 2 through 2*parityIndex(n)-2 and sum of first four rows <= 2*parityIndex(n)+3, without residual exceptions. This is a partial ranked contribution; high-four-row/wide shapes and finite degrees remain separate.
