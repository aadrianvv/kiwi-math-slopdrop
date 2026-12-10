# Chu's conjecture: nonintegral doubled-center offset on the shared lattice

**Claim.** Let X={0,...,L}, Y={x+ip/q:0≤i≤m}, with p>q≥3
coprime, x in (1/q)Z and 0<x<L. Then A=X∪Y is not sum-dominant
if t=2x+mp/q−L is nonintegral. Together with 01b–d this closes
the divisor overlap family left by 01a. Allowing integer x in this
lemma makes its reflection step self-contained.

Use the notation of 01b, with
  n=L+1, d=p/q, M=md, e=x+M, K=floor(min(M,L)/p).
By 01b assume m≥q and n≥p+1. If t<0 reflect both progressions about
L/2. Then Y starts at L−e strictly between 0 and L, and the offset
changes sign. Assume t>0. Identity (1) of 01b reduces the proof to
  G = |(C∖(−C))∖(U∪V)| ≥ D = |V∩B|−|V∩(B−t)|.
Here B=U\C, and U,V are symmetric.

## Integer losses

In each residue r of (1/q)Z modulo Z, the mixed fiber is an interval
of size at least n on r+Z. If i_r is the first Y index in that residue
and j_r is the reverse index (number of steps from the end of Y)
of the last, both are in [0,q−1] and the endpoints are
  l_r=x+i_r d−L,  u_r=e−j_r d.
Consecutive Y points of the same residue are p apart, and their
mixed intervals overlap because n≥p+1.

The integer fiber meets U since l_0<x+p−L<p≤L and u_0>0.
Thus B consists of an initial interval of U below l_0 and a terminal
one above u_0. The terminal interval contains at most one V point
since u_0> M−p≥(K−1)p. The initial interval can only contain V
points at or above −Kp, and
  l_0+Kp = t−x+i_0 d−(M−Kp) < t+p.
Counting p-spaced points in this open-ended strip gives
  D ≤ ceil(t/p)+2.                                          (2)

If 0<t<p, this improves to D≤2. Without a terminal interval this
follows directly from l_0+Kp<2p. If the terminal interval is nonempty,
u_0<L, so e−L<j_0 d. Write m=qk+s_m with 0≤s_m<q. As
i_0+j_0 ≡ m (mod q), we have i_0+j_0−s_m∈{0,q}. Since
M−Kp≥s_m d,
  l_0+Kp = e−L+i_0 d−(M−Kp) < (i_0+j_0−s_m)d ≤ p.
There is then at most one initial V point, and one terminal V point.
We will also use D≤|U∩V|=2K+1 for any t.

## Mixed gains: just two possible displacements

Write qx=a∈Z. The right edge of C in residue r lies δ_r above
the right edge of −C in that residue, where
  δ_r = u_r+l_{−r} = t+(i_{−r}−j_r)d.
Here and below right and left refer to the ordinary number line.
The index congruence for opposite residues gives
  i_{−r}−j_r ≡ −m−2a p⁻¹ (mod q).
Since t is nonintegral this congruence is nonzero. Let −w denote it,
1≤w≤q−1. For each value j_r∈[0,q−1] it follows that
  δ_r = δ_+ = t+(q−w)d  if j_r<w,
  δ_r = δ_- = t−wd     if j_r≥w.
These are integers differing by p, and δ_+>0. The reverse indices
j_r are all distinct. If a nonzero residue has δ_r>0 it contributes
h−ceil(h/p) to G, where h=min(n,δ_r): take its h rightmost points
of C. If a nonzero residue has δ_r<0 the same estimate with |δ_r|
uses the h leftmost points of C in residue −r instead. These strips
are outside −C by construction and avoid U since the residue is
nonzero. At most ceil(h/p) strip points lie in V.

## Exceptional positioning of the largest displacement

Suppose δ_+ occurs only in residue zero. Then w=1 and j_0=0,
so i_0=q−1 and m≡q−1 mod q. In particular e is an integer.
This branch uses the following direct argument, valid for any t>0:
put s=e−L, b=d−x. The terminal interval B has no V points (u_0=e>M);
l_0+floor(M/p)p=s, because i_0=q−1 and m≡q−1 mod q.
Thus D≤max(0,ceil(s/p)). If s≤0 we are done. Otherwise the integers
of C strictly above max(L,M) supply min(s,ceil(x)) points to G:
they lie above the integer fiber of −C, whose right endpoint is
L−x−i_0 d<L, and above U and V. If j=ceil(s/p)≤ceil(x), this pays
for D. Otherwise j≥2 and every nonzero residue has displacement
δ_-=t−d=s−b ≥ (j−1)p+1−p/2, since b=d−x<p/2.
Use one such residue. If h=δ_-, its gain is at least
  (j−2)(p−1)+ceil(p/2) ≥ j,
by monotonicity of the integer function h−ceil(h/p) evaluated at
(j−2)p+ceil(p/2)+1. If h=n, then h−ceil(h/p)≥2 floor(L/p)≥2K,
and the already counted integer points supply at least one.
Thus this branch is settled by (1).

A second special position: if δ_-<0 occurs only in residue zero,
w=q−1 and j_0=q−1, hence i_0=0 and m≡q−1 mod q.
Now u_0=x+floor(M/p)p≥Kp, so the terminal interval loses nothing,
and
  l_0+Kp ≤ t−x−(q−1)d = δ_-−x < 0.
The initial interval loses nothing either. Thus D≤0 in this case.

## All other positions

For t≥p, choose a nonzero residue with δ_+ (available by the first
special-position argument). If h=n, write L=vp+z with 0≤z<p and
v≥1. Then h−ceil(h/p)=v(p−1)+z≥2v+1≥2K+1 since p≥4.
If h=δ_+, then h>t+1 and h≥6; for every h≥6 and p≥4 one has
h≥2 ceil(h/p)+2 (bound by ceil(h/4), and check modulo 4).
This supplies at least ceil(t/p)+2, which suffices by (2).

For 0<t<p we only need G≥2. If δ_-≥0 then δ_+≥p and a
nonzero occurrence gives the needed gain. If δ_-<0, the positive
magnitudes δ_+ and −δ_- sum to p≥4. If one is at least 3, use a
nonzero occurrence of it (the only exceptions were settled above).
The strip has h≥3 and h−ceil(h/p)≥2. The remaining possibility is
p=4 with both magnitudes 2. Choose two distinct nonzero residues
(possible since q≥3), each supplying a strip of size two. If the
strips land in the same residue, they occupy opposite ends of that
fiber, so are disjoint because its size is at least n≥5. Each loses
at most one point to V. Thus G≥2 also here.

This proves the claim without relying on a finite search or on the
integer-start case in the literature.
