# Replay instructions — Audit A6 (eventual unimodality of triangle-free counts)

The theorem is asymptotic and its proof uses **no computation**. The single script here is
**SANITY-ONLY** (added in the 2026-12 verification campaign). Standard library only,
Python ≥ 3.8; about 40 s CPU (≈ 1.5 min wall on a shared machine).

```
python3 checks/check_a6_identities.py
```

What it checks:
- (A) brute force over all labelled triangle-free graphs with n ≤ 7: the layer identity
  (m+1)F_{m+1} = F_m a_m, the two-step identity a_m a_{m+1} = E_m[Σ_{e addable} A(G+e)]
  used in §1, and the loss bound A(G+uv) ≥ A(G) − 1 − deg u − deg v. Row totals agree with
  OEIS A213434 (labelled triangle-free graphs: 1, 2, 7, 41, 388, 5789, 133501). For these
  small n the sequences are unimodal but the mode is **not** ⌊n²/8⌋ (e.g. n = 7: mode 7).
- (B) exact integer arithmetic for U_m = Σ_a C(n,a) C(a(n−a), m): identity (2) of §0.5 at every
  tested m; U strictly unimodal on 0..M with mode ⌊M/2⌋ = ⌊n²/8⌋ for 6 ≤ n ≤ 30, and the same
  sign pattern on |m − ⌊M/2⌋| ≤ 2n for n = 40, 47, …, 131 (both parities of n and of M);
  E_m d at the centre approaches 0.7213 (n even) and 0.4713 (n odd).

Expected output (sha256 of stdout
`549a724f35ca2ec0f6fc1120aa663cc8457eeaa2f32364e0f88d77b3bd2e1e04`); first and last lines:

```
n=2: F=[1, 1]  argmax=0  floor(n^2/8)=0  strictly unimodal=False
n=3: F=[1, 3, 3]  argmax=1  floor(n^2/8)=1  strictly unimodal=False
n=4: F=[1, 6, 15, 16, 3]  argmax=3  floor(n^2/8)=2  strictly unimodal=True
n=5: F=[1, 10, 45, 110, 140, 72, 10]  argmax=4  floor(n^2/8)=3  strictly unimodal=True
n=6: F=[1, 15, 105, 435, 1125, 1773, 1560, 660, 105, 10]  argmax=5  floor(n^2/8)=4  strictly unimodal=True
n=7: F=[1, 21, 210, 1295, 5355, 15204, 29344, 37110, 28875, 12670, 2961, 420, 35]  argmax=7  floor(n^2/8)=6  strictly unimodal=True
(A) identities (m+1)F_{m+1}=F_m a_m, a_m a_{m+1}=E_m[sum A(G+e)], loss bound: OK for n<=7
n=40 (n even, M even): U strictly up to floor(M/2)=200=floor(n^2/8)=200, then down (checked m in [120,280]); E_m d at centre = 0.6704
...
n=131 (n odd, M even): U strictly up to floor(M/2)=2145=floor(n^2/8)=2145, then down (checked m in [1883,2407]); E_m d at centre = 0.4556
n=6..30: U strictly unimodal on 0..M with mode floor(n^2/8)
(B) difference identity exact at every tested m; U-mode = floor(n^2/8) for all tested n
```

("strictly unimodal=False" for n = 2, 3 only reflects ties F_0 = F_1 and F_1 = F_2; the
conjecture's weak form holds there.)
