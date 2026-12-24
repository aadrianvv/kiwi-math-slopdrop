# True split-square support in the dense enlarged regime

**Statement.** For every (n\ge65) with parity-compatible staircase index (m\ge22) (in particular every (n\ge275)), take the manuscript's actual self-conjugate enlarged source of radius (r=(n-m(m+1)/2)/2). For the desired partition, read its **first eight columns**, or all columns if fewer. Provided the first two have heights at least 3 and 2, respectively, first subtract 3 and 2 from these two heights. If the remaining heights (c_i) satisfy
[
  \sum_i \lfloor (c_i-4)_+/2\rfloor <r,
]
the desired irrep itself occurs in **both** the symmetric and exterior square. This is the numerical branch with insufficient arm-pair capacity, not its converse. The final statement does not assume any character, LR support, regular-base input, or unverified existence of a packing.

**Proof.** The Hall allocation on the physical columns is converted to exact adjacent/gap/single-top loads. The interior staircase receives the five reserved cells back; no cell of a short column can simultaneously be used by the interior. An extra parity column receives its single prescribed top token where required. Columnwise LR with the actual flip provides both eigenspaces; the final sum of the actual loads reconstructs the original target, not merely a partition of the same size.

**Strict.** `KiwiLean.S0047.large_dense_at_index` and `KiwiLean.S0047.large_dense_actual`, Lean 4.35.0; the latter prints only `propext`, `Classical.choice`, and `Quot.sound`. Exact source, olean and transitive-build receipt: 845/845 modules, [manifest](all-index-dense-actual-exact.tsv), SHA-256 `bdc1356beb6a5daca7638d06754c540b2b45b67693fa4a7e494932b190d89756`.

**Not the unrestricted entry.** Already separate: complete ordinary staircases (m\ge8), all-radius-zero witnesses, the explicit wide-gap sector, short-column-stock sector, and exact two-row boundary. Among genuinely enlarged targets not already covered, the complementary eight-column capacity case needs signed marked-band transfer; the transposed low-four-row-sum route needs its actual local packet; intermediate indices and outstanding small degrees require separate work. The witnesses here and all prior work on this branch are not a full-entry badge.
