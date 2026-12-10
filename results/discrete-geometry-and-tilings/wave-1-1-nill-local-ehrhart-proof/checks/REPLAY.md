# Replay — Wave 1.1 (local $`h^*`$ of wide lattice polytopes)

Role: **SANITY-ONLY.** The theorem is proved by hand in `../PROOF.md`; nothing in the proof
depends on this computation. Added in the December 2026 verification campaign.

## What it checks

`sanity_local_hstar.py` computes $`\ell^*(P;t)`$ directly from the Stanley / Katz–Stapledon
face-sum definition (Definition 7.2 of arXiv:1411.7736), independently of the proof, for

- $`P=m\Delta_d`$ (all face intervals Boolean, so every $`g=1`$), and
- $`P=m[0,1]^d`$, a nonsimplex family (intervals $`[Q,P]`$ Boolean for nonempty $`Q`$;
  $`[\varnothing,P]^*`$ is the face lattice of the $`d`$-cross-polytope, whose toric $`g`$ is its
  simplicial $`g`$-vector),

for $`1\le d\le6`$ and $`1\le m\le80`$ (here $`m`$ is the lattice width). It asserts

1. the box-count formula of PROOF.md §3 equals the definition for $`m\Delta_d`$
   ($`m\in\{d+2,2d+3,10,40\}`$);
2. $`\ell^*\ge0`$ coefficientwise and $`\ell^*_0=0`$ for every case;

and reports $`\max_{m\ge10} m\cdot\max_k|\ell^*_k/V-A_{d,k}/d!|`$ (bounded, consistent with the
sharp $`O(1/w)`$ rate) and the least $`m_0`$ such that, for all $`m_0\le m\le80`$, $`\ell^*`$ has
positive coefficients $`1..d`$ and $`d`$ distinct real roots (0 simple, $`d-1`$ negative; exact
root counting with sympy).

## Command

From this entry's directory:

```
python3 checks/sanity_local_hstar.py
```

Dependencies: Python 3 (tested 3.13.18), sympy (tested 1.14.0). Runtime about 2.3 s on one core.

## Expected output (verbatim)

```
d=1 m*simplex: max_m>=10 of m*|l*/V - A_d/d!| = 1.000; positive & real-rooted for all m >= 2 (tested m<=80)
d=1 m*cube: max_m>=10 of m*|l*/V - A_d/d!| = 1.000; positive & real-rooted for all m >= 2 (tested m<=80)
d=2 m*simplex: max_m>=10 of m*|l*/V - A_d/d!| = 1.488; positive & real-rooted for all m >= 3 (tested m<=80)
d=2 m*cube: max_m>=10 of m*|l*/V - A_d/d!| = 0.994; positive & real-rooted for all m >= 2 (tested m<=80)
d=3 m*simplex: max_m>=10 of m*|l*/V - A_d/d!| = 1.971; positive & real-rooted for all m >= 4 (tested m<=80)
d=3 m*cube: max_m>=10 of m*|l*/V - A_d/d!| = 0.988; positive & real-rooted for all m >= 2 (tested m<=80)
d=4 m*simplex: max_m>=10 of m*|l*/V - A_d/d!| = 2.040; positive & real-rooted for all m >= 5 (tested m<=80)
d=4 m*cube: max_m>=10 of m*|l*/V - A_d/d!| = 0.824; positive & real-rooted for all m >= 2 (tested m<=80)
d=5 m*simplex: max_m>=10 of m*|l*/V - A_d/d!| = 2.679; positive & real-rooted for all m >= 6 (tested m<=80)
d=5 m*cube: max_m>=10 of m*|l*/V - A_d/d!| = 0.906; positive & real-rooted for all m >= 2 (tested m<=80)
d=6 m*simplex: max_m>=10 of m*|l*/V - A_d/d!| = 2.595; positive & real-rooted for all m >= 7 (tested m<=80)
d=6 m*cube: max_m>=10 of m*|l*/V - A_d/d!| = 0.758; positive & real-rooted for all m >= 2 (tested m<=80)
box formula = Stanley/KS definition for simplices (d<=6): OK
ALL OK
```

Output sha256: `7f65ab4feb6b263e84a10d7bcfec36a8d5cea47dfa9e0c580572edcb493af006`.
Script sha256: `824a6e5adbd60c5034f862f955479d7baa8344f66ad0e958ecbf3ca04077c516`.

Scope note: these are two special families in small dimension; they test the definitions,
the box formula and the claimed rate, not the general theorem.
