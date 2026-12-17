# Odd-torus modular nonvanishing for Paley II Hadamard permanents

Research draft for a subfamily of Wang's 1974 nonvanishing question (Minc Problem 5). Let q≡1 mod 4 be an odd prime power with q+1=2ℓ^a and ℓ≥5 an odd prime, a≥1. For the standard Paley II matrix H of order 2(q+1), if ℓ is not 1 or 11 modulo 24 then per(H) is nonzero modulo ℓ. More generally the exact residue after the projective gauge below is −8(u^4+4u²+1) mod ℓ, with u the internal projected orbit sum. No assertion of infinitely many qualifying prime powers. Example q=577, ℓ=17, a=2 gives order 1156, beyond the Lavi all-order and at-most-six-binary-zero scopes. Only this structured subfamily, not all Hadamards or even all Paley II.

## 1. Conference matrix and exact projective gauge

Index by projective lines i of V=F_q² and take a nonzero v_i per line. Put C_(i,j)=χ(det(v_i,v_j)), with the quadratic character χ(0)=0. It is symmetric since χ(−1)=1. With v_x=(x,1) and v_∞=(1,0) this is the usual Paley conference matrix: C_(∞,x)=C_(x,∞)=1 and C_(x,y)=χ(x−y). One has C²=qI. Indeed every squared row norm is q; the ∞-row dot product with a finite row is a character sum zero. For x≠y finite, the finite sum of χ((x−t)(y−t)) is −1: after omitting t=y, divide by the square of y−t and substitute (x−t)/(y−t), which covers F_q except 1. The ∞ term then cancels it. Set
H=[[C+I,C−I],[C−I,−C−I]].
This is the standard Paley II doubling; the displayed C² and symmetry imply HH^T=2(q+1)I. Replacing v_i by a scalar c_i v_i acts on C by simultaneous sign switches S C S, S_(i,i)=χ(c_i), and on H by simultaneous row and column switches by diag(S,S). It does not change the permanent (the product of all switches is 1). Simultaneous reordering also does not change it; arbitrary signed equivalences change only global sign and preserve nonvanishing.

Identify V with F_(q²) over F_q. Let g be multiplication by a field element ζ of order ℓ^a (exists by cyclicity); its determinant is the norm ζ^(q+1)=1. Each nonidentity power g^j has no projective fixed point: if ζ^j v is proportional to a nonzero v over F_q, ζ^j∈F_q^*, while gcd(ℓ,q−1)=1. Thus there are two orbits of size ℓ^a. Choose one v per orbit and choose every other representative literally g^j v. This is consistent as g^(ℓ^a)=1. Now C, I, and H are genuinely invariant under the simultaneous permutation action of the cyclic ℓ-group, with no residual signs.

## 2. A permanent compression modulo ℓ

The ℓ-group acts on permutation terms of per(H) by simultaneous conjugation of the bijection from rows to columns. Every orbit contributes a constant weight times its size, so modulo ℓ only fixed bijections remain. A fixed (equivariant) bijection maps each of the four row orbits bijectively to some column orbit and is determined on that orbit by the image of one representative. For any phase choice the product of matrix entries along this orbit is its representative entry raised to the odd length ℓ^a, hence is the entry itself. For a fixed bijection of row orbits with column orbits, choices of phases on the four independent orbits factor, giving the product of sums of entries in one representative row over the corresponding column orbit. Summing over the orbit bijections yields the 4×4 permanent. More generally the calculation holds for any simultaneously invariant ±1 matrix under a cyclic ℓ-group free on both index sets, with equal odd orbit sizes.

Write D for the 2×2 row orbit sums of C. It is symmetric by equal orbit sizes and double counting pairs from two orbits, and D²=qI by restricting C²=qI to vectors constant on each orbit. Its off-diagonal entry v is odd (sum of ℓ^a signs), hence nonzero; its diagonal entries are even (one zero and ℓ^a−1 signs). The off-diagonal equation v(D_11+D_22)=0 over the integers gives D=[[u,v],[v,−u]] and u²+v²=q. The compressed matrix is H#=[[D+I,D−I],[D−I,−D−I]], since I restricts to the identity on the constants. Reorder its rows and columns by orbit; the diagonal 2×2 blocks are A(u), A(−u), with A(t)=[[t+1,t−1],[t−1,−t−1]], and the cross blocks are v J, J=[[1,1],[1,−1]]. Its permanent is
per(H#)=−16u²+8v²(u²+1).
Indeed the no-cross term is (−4u)(4u); the four-cross term vanishes since per J=0. For the two-cross coefficient, writing U° for the positive cofactor matrix of a 2×2 U, the coefficient is tr(A(u)° J A(−u)° J) by choosing one cross edge each way. Direct multiplication gives J A(u)° J=2 A(−u)°, so the coefficient is twice the sum of squares of the entries of A(−u)°, namely 8(u²+1).

Since q≡−1 mod ℓ, v²≡−1−u², yielding per(H)≡−8(u^4+4u²+1). If it vanishes then u≠0 and (u²+2)²=3, (u+u^(-1))²=−2 in F_ℓ. For ℓ≥5 both 3 and −2 must therefore be quadratic residues. These two supplementary laws give respectively ℓ≡±1 mod 12 and ℓ≡1,3 mod 8, hence jointly ℓ≡1,11 mod 24. This proves sufficient condition and also yields a direct residue test in the other classes.

## 3. Beyond the latest reported Paley I / order ranges

q=577 is prime (test primes ≤23), q+1=2·17², n=1156 has binary 10010000100 with eight zero bits. In this example u²=576, v²=1 by the even/odd representation of q as a sum of squares (577 prime, or direct enumeration of even u≤24). Thus the displayed residue is 7 mod 17. Independently I constructed the exact two orbits with F_(577²)=F_577[√5], ζ=292+287√5; the orbit sizes are 289,289 and D=[[-24,1],[1,24]]. For an exact failure of this particular modulus criterion, q=6961 is prime and equals 2·59²−1, with u²=400,v²=6561 from 6961=20²+81². Here u⁴+4u²+1≡0 mod 59. This means no conclusion on vanishing, not a Wang counterexample. In the covering congruence q=577, the residue proves nonvanishing outside Lavi's universal order cutoff and binary-zero-count conditions; the old Paley I result is not logically a Paley II theorem.

The [Paley-I lift companion](permanent-paley-orbit-lifts.md) gives a separate infinite family of certified constructions.

## 4. Priority

Original Wang 1974, DOI https://doi.org/10.1007/BF02760844. Wanless 2005, small n≤28 and exact-v₂ conjecture: https://users.monash.edu.au/~iwanless/papers/wangconjLAMA.pdf . Chabaud 2018 solves Sylvester matrices for this stronger valuation, https://arxiv.org/abs/1802.08001 . Lavi status and primary Paley I result, plus all orders below 512 and all n with ≤6 zero bits: https://yair-lavi.com/mincs-list/problem-5/index.html . Claimed exact-v₂ counterexample at order 512 (does not claim per=0): https://isitsolved.com/claims/3441 . Search specifically type/second-kind Paley permanent nonvanishing and odd-prime orbit reduction did not find matching results. This is a structurally restricted result using an elementary p-group orbit method (the general orbit-count observation is standard), not full Wang. The original stronger valuation problem is separate.

Closest methodological prior found in extended search: Crnković–Egan–Švob, *Orbit matrices of Hadamard matrices and related codes*, Discrete Math. 341 (2018), https://doras.dcu.ie/31214/ (PDF §§3.1 and 3.3–3.4). They use Paley orbit matrices for codes and study automorphisms, with no permanent computation. Our q=577/order 1156 witness is within the independent ternary orthogonal nonvanishing theorem (n≡1 mod 3). The following explicit order is outside that theorem and every listed Lavi scope. Set q=3³²=1853020188851841, ℓ=(q+1)/2=926510094425921≡17 mod 24, n=2(q+1)=3706040377703684≡2 mod 3, with twenty-six zero bits. The order is not Paley I: n−1=396601·9344505883 and these positive factors are coprime and >1. For an elementary reproducible primality certificate for ℓ, verify the indicated orders by modular exponentiation:
```python
from math import gcd
p0 = 21523361
assert p0-1 == 2**5*5*17*41*193
assert pow(6,p0-1,p0)==1
assert all(pow(6,(p0-1)//t,p0)!=1 for t in (2,5,17,41,193))
p = 926510094425921
assert p-1 == 2**6*5*17*41*193*p0
assert pow(7,p-1,p)==1
assert all(pow(7,(p-1)//t,p)!=1 for t in (2,5,17,41,193,p0))
n = 2*(3**32+1)
assert n-1 == 396601*9344505883 and gcd(396601,9344505883)==1
assert n%3==2 and bin(n)[2:].count("0")==26
```
An element of multiplicative order m−1 modulo m forces m prime, since the elementary totient is strictly smaller for composite m. The exponent tests and small trial primes certify the asserted orders. No need to compute D or a gigantic permanent for this witness.