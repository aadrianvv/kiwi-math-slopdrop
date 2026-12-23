# Exact arithmetic shortcut for the Schäffer certificate (research checkpoint)

**Status:** exact integer polynomial identity independently checked in GMP; not yet a Lean proof of the identity or positivity. The auxiliary list evaluator and homogeneous evaluation lemmas have strict Lean objects. No full-entry badge is warranted.

The previously proposed 61-term polynomial in `r=1−3e₂`, `t=27e₃` (where the e's are elementary symmetric polynomials in the squared normal coordinates) was obtained by rational interpolation. Here we verify the identity without any assumption that spherical invariance or degree produces that basis.

For arbitrary real p,q put D=1+p²+q² and give the orthonormal frame via numerator vectors

```
N = (2p, 2q, 1−p²−q²)
E = (1−p²+q², −2pq, −2p)
G = (−2pq, 1+p²−q², −2q).
```

Dot products are zero and squared lengths are D², directly by expansion. Hence n=N/D and the round-circle position x(θ)=(E cos θ+G sin θ)/D. The normal covers the sphere except one pole; continuity extends the identity there. Let C_k be the Laurent polynomial `(E_k−iG_k) z + (E_k+iG_k) z⁻¹` (the signs may both be reversed without changing either squared modulus); x_k=C_k/(2D). Its normal derivative input is 2N_k/(2D).

Define R=3Σ C_k⁴−(2D)^4, T=27 C₁²C₂²C₃². Their true values divide by 2(2D)^4 and (2D)^6 respectively. Differentiating with normal derivative 2N gives R',T'. Each perturbation term in the original 18-term polynomial has degree 4i+6j≤24. Therefore all Fourier coefficients for F and A are integer pairs after multiplication by M=1000·2⁶·(2D)^24. The exact weighted Fourier sum is the integer numerator L divided by W M², with W=4·12·20·28·36·44 and the original rational Jacobi weights (the same weights as the manuscript). In the candidate polynomial write r(n)=Rn/(2D⁴), t(n)=Tn/D⁶, where Rn=3Σ N_k⁴−D⁴ and Tn=27 N₁²N₂²N₃². Clearing common positive denominator c=lcm(b·2^i) for the candidate coefficient a/b gives an integer polynomial equality. Both sides have total degree at most 96 in p and q.

The program computes a rigorous coefficient ℓ¹-bound, using ℓ¹ of real and imaginary integer coefficients jointly for Laurent polynomials. D≤3, 2D≤6, C_k≤10, 2N_k≤6 in this norm; so R≤91296, T≤27000000, R'≤216000, T'≤97200000. For normal polynomials Rn≤810, Tn≤19683. Triangle and submultiplicativity give the bound implemented in `bound`, taking absolute weights and integer scaled coefficients. Its bit length is 360. Use base B=2³⁶², set p=B, q=B^97. Every distinct monomial of degree at most 96 has a different integer exponent under this substitution. Each coefficient of the difference has absolute value < B/2. If its value is zero, reduction modulo B forces the least coefficient to be zero, and repeated division proves every coefficient is zero.

The exact GMP evaluation printed `packed integer exactly zero: polynomial identity follows` (51.735 s wall on the cloud executor). This supplies a direct polynomial identity check, independent of the interpolation sample. The separate integer homogeneous numerator test has all 625 coefficients positive for each of the three dyadic boxes after subtracting 1/6. Thus, conditional only on the explicit algebraic identification with the original second variation, q>1/6 everywhere; the original weaker 1/16 bound follows. The mathematical bridge is explicit above. Lean-native packing/positivity and actual Fourier-frame identification remain to be checked, and the analytic global girth route remains separate.

Reproduce (GMP development headers and g++):

```
python -c 'import json; print("\n".join(" ".join(map(str,r)) for r in json.load(open("S0002-q-polynomial.json"))))' > S0002-q-polynomial.tsv
g++ -O3 -std=c++17 verify-s0002-packed-identity.cpp -lgmpxx -lgmp -o verify-packed
./verify-packed S0002-q-polynomial.tsv
```

The polynomial JSON also appears verbatim in `verify-s0002-q-bernstein.py`. No `native_decide` or runtime check is being attributed to Lean's kernel.
