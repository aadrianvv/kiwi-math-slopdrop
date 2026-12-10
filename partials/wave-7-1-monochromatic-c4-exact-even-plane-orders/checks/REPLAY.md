# Replay — Wave 7.1

No computation is theorem-critical for this entry; both scripts are SANITY-ONLY.
Tested 2026-12-10 on Linux x86-64, Python 3.13.18, sympy 1.14.

From the repository root:

```bash
d=partials/wave-7-1-monochromatic-c4-exact-even-plane-orders/checks
python3 "$d/replay_c4_shared_pairs.py"          # standard library, about 10 s
python3 "$d/check_parity_weighted_algebra.py"   # needs sympy, under 1 s
```

Expected output of `replay_c4_shared_pairs.py` (verbatim; fixed seed):

```text
1184 valid packings; 830 used paired wedges; 378 used a noncomplete auxiliary graph
```

It builds the shared-endpoint-pair packing of `supporting/MONOCHROMATIC-C4-SHARP-SECOND-ORDER.md`
on random coloured graphs with 6 to 42 vertices and asserts edge-disjointness, genuine 4-cycles
and the exact leave accounting. It does not test the asymptotic matchability estimate.

Expected output of `check_parity_weighted_algebra.py` (verbatim):

```text
symbolic identities: OK
g(D) < 0 on [q+3, q^2+q] for even 4 <= q <= 128; residue condition 4 | q: OK
q=4: n=21, B=58, (C(n,2)-B)/4=38 = q^2(q^2+q-1)/8=38
q=8: n=73, B=356, (C(n,2)-B)/4=568 = q^2(q^2+q-1)/8=568
q=16: n=273, B=2440, (C(n,2)-B)/4=8672 = q^2(q^2+q-1)/8=8672
q=32: n=1057, B=17936, (C(n,2)-B)/4=135040 = q^2(q^2+q-1)/8=135040
q=64: n=4161, B=137248, (C(n,2)-B)/4=2129408 = q^2(q^2+q-1)/8=2129408
```

(The listed q values only illustrate the formulas; the exact packing value is claimed only for
sufficiently large powers of two, with an uncomputed threshold.)
