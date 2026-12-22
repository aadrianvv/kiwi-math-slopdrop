# Makai–Martini antipodal simplex conjecture — STATUS (in progress)

AI-generated research draft, not peer reviewed.

Source (Makai–Martini 1993, p. 187, https://www.renyi.hu/~makai/antipod2.pdf): "One can conjecture that, analogously to the
Danzer–Grünbaum theorem holding for the case k = 0, a k-antipodal set of k-simplices has at most 2^{d-k} elements."

Verdict so far: NOT SOLVED (work just started). Novelty search 22 Dec 2026: only Conjecture III of arXiv:2103.13182 (whole affine
flats) has been settled (Zenodo 25037004, a quotient argument); no solution of the compact/simplex conjecture found.

## Lead (numerical, being certified exactly) — conjecture looks FALSE
Universal numerical search found in R^4 a strictly antipodal family of 2 two-dimensional sets, 4 segments, 1 point:
sum 2^{-codim} = 2/4+4/8+1/16 = 17/16 > 1. Taking products with a square [0,1]^2 and refining (2-dim set -> 4 corners,
segment -> 2 edges, point -> whole square) gives 17 two-dimensional sets of codimension 4 in R^6 (bound 2^{6-2}=16).
Scratch: swarm/makai/u.cpp, `./u 45 1000 .0003 uv.0003 2 2 3 3 3 3 6`. Next: exact rational certificate.
