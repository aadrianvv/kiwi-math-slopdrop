# Replay — Audit B10 (Tsuchiya Conjecture 2.6, eventual version)

Role: **SANITY-ONLY.** The theorem is asymptotic and proved by hand; no step uses this
computation. Added in the December 2026 verification campaign.

`tsuchiya_prop27_check.py` (standard library only) checks, in exact integer arithmetic, the
condition of Tsuchiya's Proposition 2.7 (equivalently the witness criterion of PROOF.md) for
every odd gap $`d-r`$, $`1\le r\le d-2`$, at the requested dimensions. It computes all columns
$`[z^\bullet]A_d(y+z)`$ for $`y=0,-1,\dots,\lceil(1-d)/2\rceil`$ by one multiplication and one exact
synthetic division per step (division exactness asserted), and searches for a valid $`t`$.
Setting `EVEN=1` also tests even gaps (where Proposition 2.7 is not needed); this negative
control shows the checker can fail.

## Commands and expected output

Python 3 (tested 3.13.18). From this entry's directory:

```
python3 -B checks/tsuchiya_prop27_check.py 3-500
checked d in 3..500 (498 values): failures none  [18.0s]

python3 -B checks/tsuchiya_prop27_check.py 1001 1201 1500 2000
checked d in 1001..2000 (4 values): failures none  [15.6s]

EVEN=1 python3 -B checks/tsuchiya_prop27_check.py 3-40
checked d in 3..40 (38 values): failures {9: [5]}  [0.0s]
```

(Timings vary.) The first line independently reproduces part of Tsuchiya's reported $`d\le1000`$
computation; the second tests a few dimensions beyond it. Neither bridges $`1000<d<d_0`$, since
$`d_0`$ is not explicit.

Script sha256: `4e716802b129122078bcee791080efafccd41cece6adb6d37c40af34db9178e3`.
