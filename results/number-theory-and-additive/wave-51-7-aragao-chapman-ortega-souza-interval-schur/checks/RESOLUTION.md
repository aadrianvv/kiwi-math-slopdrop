# Quarter-grid Schur resolution certificate

The compressed file records the refutation for the vertices 4 through 164 and four colors. Atom `4 * (vertex - 4) + color` asserts that a vertex has the given color. Clause masks use bit zero for atom zero.

```sh
python replay-schur-resolution.py schur-quarter-resolution-v1.xz
python replay-schur-resolution.py schur-quarter-resolution-v1.xz --format grouped --seed-tags > schur-groups.txt
```

The first command checks the seed references and every resolution step and checks that the terminal clause is empty. The second emits the grouped input for Lean. The expected totals are 5,717 seed clauses, 119,848 learned clauses, 2,732,984 resolutions, and zero weakenings. The terminal clause is group 125,565. Python is a decoder and an independent arithmetic replay. The Lean replay interprets these tags using `Seed.sound`, derives each learned clause using `Resolution.resolve_sound`, and checks that the final masks give the empty clause.

## Seed clauses

The canonical CNF generator enumerates at-least-one clauses for all vertices, at-most-one clauses for each vertex and unordered pair of colors, and every Schur-triple prohibition for each color, ordered by the summands. Equal summands are included. It then enumerates the two anchors and the color-precedence clauses. The anchors set the color of 4 to zero and the color of 8 to one, available after renaming because `4 + 4 = 8` forces distinct colors. The two remaining colors are renamed so that the first appearance of 2 precedes any appearance of 3 in the order of multiples of four, labels congruent to two modulo four, and odd labels, each in increasing order. A precedence clause says that a vertex of color 3 has an earlier vertex of color 2.

## File format

The decompressed data starts with the eight bytes `KSCHUR1\n`. Integers are unsigned base-128 varints with the low bits first and the high bit set on nonterminal bytes.

- The first integer counts the seed clauses. The following integers give the strictly increasing one-based canonical CNF indices by their positive differences.
- Seed clauses have consecutive IDs starting at one. Each following learned group receives the next ID.
- Each group starts with twice its resolution count plus a flag for a final weakening. The next integer is the group ID minus the ID of its starting parent.
- Each resolution stores twice the zero-based pivot atom plus a flag that is one if the current accumulator has the positive pivot. The next integer is the group ID minus the ID of the other parent. The previous resolvent is the new accumulator.
- For a final weakening, the group also stores its resulting positive and negative masks. This certificate uses no weakenings.
- A final descriptor of zero ends the certificate.

The tagged grouped form uses seed rows `b ID TAG [ARGUMENTS] POS NEG`, group headers `g ID START COUNT POS NEG`, and local rows `PIVOT OTHER ACCUMULATOR_POSITIVE`. Each header supplies the final clause masks for its chain. The optional `w POS NEG` row represents a final weakening.
