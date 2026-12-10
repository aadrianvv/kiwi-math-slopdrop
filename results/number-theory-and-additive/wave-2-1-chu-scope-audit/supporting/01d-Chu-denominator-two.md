# Chu's sum-dominance conjecture: completion for step denominator two

Let X={0,...,L}, Y={x+ip/2:0≤i≤m}, with p≥3 odd,
x a strict half-integer and 0<x<L. Then A=X∪Y is not sum-dominant.
This completes the q=2 part of the only remaining divisor branch.
The short ranges m<2 or n=L+1≤p and the case m even (integral
doubled-center displacement) are proved in 01b and 01c. Assume
m≥3 odd and n≥p+1. Here is a proof for all such m, not a cutoff.

Use U,V,C,B and identity (1) from 01b, and let d=p/2, M=md=kp+d
where m=2k+1. Write e=x+M, s=e−L (both integers), and b=d−x
(integer, b≤(p−1)/2). Since n≥p+1 each of the two fibers of the
mixed set is an interval of consecutive integer-spaced points:
  C0 = [x+d−L,e] ∩ Z;
  C1 = [x−L,e−d] ∩ (1/2+Z).
Define G=|(C∖(−C))∖(U∪V)| and D=|V∩B|−|V∩(B−t)|.
By (1) we must show G≥D.

The terminal interval of B=U\C has no points in V, since it lies
strictly above e>M. The initial interval only contains points of V
in [−kp,x+d−L−1]. The upper endpoint is −kp+s−1. Thus
  D ≤ |V∩B| ≤ max(0,ceil(s/p)).
In particular s≤0 is already settled. Also D≤2K+1, where
K=floor(min(M,L)/p), since V∩U={jp: |j|≤K}.

For s>0, the rightmost integers of C0 strictly above max(L,M) are
outside U,V and −C (the integer fiber of −C ends at L−x−d<L).
They contribute min(s,ceil(x)) points to G, at least one.
If ceil(s/p)≤ceil(x), they already pay for D, since s≥ceil(s/p).

Otherwise let j=ceil(s/p)>ceil(x)≥1. In the noninteger fiber
the shift from −C1 to C1 is the positive integer
δ=(x−L)+(e−d)=s−b. Indeed s≥(j−1)p+1 and b≤(p−1)/2, so δ>0.
The min(n,δ)=h rightmost exposed points there are outside U and
−C, and at most ceil(h/p) belong to V, which has spacing p
within that fiber. They supply at least h−ceil(h/p) further gain.

If h=δ, monotonicity of u−ceil(u/p) in integer u and
δ≥(j−2)p+(p+3)/2 give
  h−ceil(h/p) ≥ (j−2)(p−1)+(p+1)/2 ≥ j, for j≥2 and p≥3.
If h=n, then writing L=up+v with 0≤v<p gives
  h−ceil(h/p)=u(p−1)+v≥2u≥2K.
Together with the one integer gain already found, this pays for
D≤2K+1. This exhausts the half-integer-offset case.

**Scope after 01a–d.** The denominator-divisibility branch from
[Kumar–Mohan–Pandey (2026), Theorem 2](https://math.colgate.edu/~integers/aa58/aa58.pdf)
is now reduced to q≥3, n≥p+1, m≥q and nonintegral t.
This is not a full proof of [Chu (2019)](https://arxiv.org/abs/1903.03533).
