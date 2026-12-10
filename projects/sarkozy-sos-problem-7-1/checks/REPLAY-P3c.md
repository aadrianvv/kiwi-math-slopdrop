# Replay: signed lists of lengths two to four (P3c)

Files: [`mixed-sign-arity-four.md`](../mixed-sign-arity-four.md),
[`signed-pairs-and-triples.md`](../signed-pairs-and-triples.md),
[`mixed-sign-quadruple.md`](../mixed-sign-quadruple.md),
[`mixed-sign-one-positive-quartics.md`](../mixed-sign-one-positive-quartics.md),
[`mixed-sign-four-residue-repairs.md`](../mixed-sign-four-residue-repairs.md).
Environment used in the verification campaign: Linux x86-64, Python 3.13, standard library only.

The proofs are purely mathematical (computation role: SANITY-ONLY). The bundled root scripts
`verify_125.py`, `verify_fillers.py`, `verify_finite_quartics.py` do not concern these files.

| Command (from `projects/sarkozy-sos-problem-7-1/`) | Role | Runtime |
|---|---|---|
| `python3 checks/p3c_short_signed_check.py` | SANITY-ONLY | about 5 s |

Expected stdout (exit status 0, deterministic); sha256 of stdout
`4ec7e63aae3c638084ec3824c75288fb21783badf98289eb87208d74b9d5ceeb`:

```
Part 1a: unsafe (a,b) for (a,a,2a,-b), nonzero total, a<=25 odd, b<=40 even: [(1, 2), (3, 4), (3, 8)]
Part 1b: unsafe (a,B) for (a,a,a,-3B), nonzero total, a,B<=30: [(2, 1)]
Part 1c: 592 lists (k,k,p,q) with k odd, p,q even, not 2k: profile (2k,p,q) safe
Part 2: (1,1,-2,-2) repair block: fixed outputs match the table (127 full tuples); 3-slot lists 2 and 7; binary only t
Part 2: (1,1,-3,-3) repair block: fixed outputs match the table (127 full tuples); 3-slot lists 2 and 7; binary only t
Part 2: (1,1,-4,-4) repair block: fixed outputs match the table (127 full tuples); 3-slot lists 2 and 7; binary only t
Part 2: forward 3w-2(x1+x2+x3) gadget: fixed outputs 3d (1) and s_a (48); each base s_a+2v has exactly 3 sources
Part 2: two-value repairs (2,2,2,-3), (4,-3,-3,-6), (3,3,6,-4), (3,3,6,-8): fixed outputs as stated
Part 3: (2,-1), c=1: R_A(n)=1 for 1<=n<=12 with |A|=23
Part 3: (1,1,-3), c=2: R_A(n)=2 for 1<=n<=8 with |A|=33
ALL PASS
```

What is checked:

1. **Exceptional ratios** in `mixed-sign-arity-four.md`. Every assignment of the four slots to the
   labels of the carried profile or to "old" is enumerated. The script reports the lists for which
   an essential fresh vector proportional to the profile arises, other than the intended full one.
   Restricted to nonzero total, these are exactly $`(1,1,2,-2)`$, $`(3,3,6,-4)`$, $`(3,3,6,-8)`$
   and $`(2,2,2,-3)`$, as the note states, and none in the one-pair case $`(2k,p,q)`$. Including
   total-zero lists also flags $`(1,1,2,-4)`$ and $`(1,1,1,-3)`$; those belong to the zero-total
   proof, which the reduction uses for them.
2. **Fixed outputs of the repair blocks.** Each new value is an affine form in independent
   parameters. Every tuple with at least one new value and zero gradient (that is, constant
   output) is enumerated exactly. The result is compared with the table for $`(1,1,-q,-q)`$
   ($`q=2,3,4`$, including its three-slot and binary subforms and the pairing of growing values)
   and with the stated constant outputs of the gadget for $`3w-2(x_1+x_2+x_3)`$. That includes the
   48 tuples at $`s_a`$ and the three sources at each new base. It is also compared with the
   two-value repairs for $`(2,2,2,-3)`$, $`(4,-3,-3,-6)`$, $`(3,3,6,-4)`$ and $`(3,3,6,-8)`$. The
   graph repair for $`(8,-3,-3,-6)`$ is not machine-checked.
3. Greedy finite runs that add one two-element block at a time, with brute-force recounts. They
   give $`R_A(n)=1`$ for $`(2,-1)`$ and $`R_A(n)=2`$ for $`(1,1,-3)`$ on an initial segment. They
   illustrate the unit increments but are not the proof's schedules.
