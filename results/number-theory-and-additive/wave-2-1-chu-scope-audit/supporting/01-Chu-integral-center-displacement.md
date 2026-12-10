# Chu's sum-dominance conjecture: the integral doubled-center displacement case

In the second exception in [Kumar–Mohan–Pandey, Theorem 2](https://math.colgate.edu/~integers/aa58/aa58.pdf),
let X={0,...,n−1}, Y={x+id:0≤i≤m}, with x a strict half-integer and d=p/q>1 in
lowest terms, q odd. If q divides m, then |(X∪Y)+(X∪Y)| ≤ |(X∪Y)−(X∪Y)|.
No restriction on the relative starts or spans is needed for this subcase.

Proof. Scaling by 2q, the mixed sums and differences are odd, and the internal
ones even. Let U=X−X, V=Y−Y, C=Y−X. Translate the sumset by −(n−1).
Its internal part is then U∪(V+t) and its mixed part is C, where
t=2x+md−(n−1). The difference set has internal part U∪V and mixed part
C∪(−C). Central symmetry of C gives −C=C−t, so it suffices to show
`|C∪(C−t)|−|C| ≥ |U∩V|−|U∩(V+t)|.`
For t=0 equality holds. Otherwise t is a nonzero integer. Along each residue
class of the real line modulo |t| occupied by the finite set C, shifting by
−t adds at least one new point. In particular C contains x−X, a string of n
consecutive terms; it occupies min(n,|t|) distinct classes. Meanwhile
`|U∩V|−|U∩(V+t)| = |U∩V|−|(U−t)∩V|
 ≤ min(|U∩V|, |U∖(U−t)|).`
The first entry is at most 2 floor((n−1)/p)+1≤n (the integer elements of V
are multiples of p≥2), and the second at most |t| since U is an interval.
This proves the inequality.

Scope. This covers infinitely many choices of progression lengths in an
explicitly exceptional branch. It does not handle nonintegral t in that
branch or the common-denominator branch. It uses no numerical tests.
Priority not claimed beyond the named 2026 theorem's exceptional conditions.

## Completion of the full half-integer / odd-denominator branch

The divisibility condition q|m can be dropped. Continue from the same
central-symmetry inequality. If t is not an integer, write |t|=a/b in lowest
terms. Since 2x and n−1 are integers, b is the denominator of md and is an
odd divisor of q, so b≥3. The n points of x−X occupy min(n,a) classes modulo
|t|: two integer-spaced points are congruent exactly when their index
difference is divisible by a. Hence the mixed gain is at least min(n,a).

Let K=floor(min(n−1,md)/p). Then |U∩V|=2K+1≤n. The integer points of
V+t are exactly the points in a single residue class modulo p lying in
[t−md,t+md]. In fact, for d=p/q, an integer in V+t has the form t+i p/q
with i≡−m mod q, and all such indices in [−m,m] are allowed. The
intersection interval of [−n+1,n−1] and [t−md,t+md] has length at
least 2Kp−|t| when that expression is positive: overlap length between
two fixed intervals as a function of displacement decreases at speed
at most one. A closed interval of length H≥0 contains at least floor(H/p)
members of any residue class modulo p. Therefore the loss of internal
overlap is at most 1+ceil(|t|/p), as well as at most n (when the
intersection is empty the same upper bound follows from |t|≥2Kp).
If a≥2, 1+ceil(|t|/p)≤1+ceil(a/6)≤a.

If a=1 then |t|=1/b. The number md is nonintegral with denominator b,
so md−Kp is at least 1/b. Consequently [t−md,t+md] contains
[−Kp,Kp], which also lies inside [−n+1,n−1]. There are at least 2K
members of the correct residue class there, for internal loss at most
one. This completes the proof, with no restriction on n, m or which
progression ends first. The remaining named exception is the common-
denominator case gcd(q1,q2)>1, where parity separation need not hold.

## Wider extension: all start denominators not dividing the step denominator

In fact let x be any rational, d=p/q>1 in lowest terms, and suppose
x∉G=(1/q)ℤ, or equivalently that the reduced denominator of x does not
divide q. Use the same sets U,V,C and t. The relevant cosets of G for
U,V,V+t,C,−C are respectively 0,0,2x,x,−x.

If 2x∉G, the three summand sets U,V+t,C in the translated sumset are
pairwise disjoint; on the difference side U∪V, C and −C are disjoint.
The desired difference minus sum count is |C|−|U∩V|≥0, because C contains
a string of n terms and |U∩V|≤n. No approximation is used.

If 2x∈G, mixed and internal are disjoint on each side so the earlier
boundary comparison applies. For t integral the earlier proof works
unchanged. Otherwise let |t|=a/b in lowest terms; b≥2. Since t can be
written as j/q with j integral, integer points of V+t again form a
single residue class modulo p truncated to [t−md,t+md]. For a≥2,
1+ceil(|t|/p)≤1+ceil(a/4)≤a is sufficient. For a=1, use a small
simplification that does not require md nonintegral: [−Kp,Kp] is
contained in U's ambient interval and in [−md,md]. Shifting the
latter interval by t of absolute value <1 can remove at most one
endpoint among the integer points in [−Kp,Kp], and cannot remove both
endpoints, since the shift is in one direction. The remaining points
include a block of at least 2Kp consecutive integers, which contains
at least 2K points in any residue class modulo p. Internal loss is
at most one. This proves the claimed extension.

In the 2026 paper's Denominator Exception (i), only q1|q2 can still
be open after this deduction; Exception (ii) is covered automatically.
This is a narrowing of the remaining family, not a proof of Chu's full
conjecture. Do not ignore the overlap between mixed and internal parts
when x lies in G.
