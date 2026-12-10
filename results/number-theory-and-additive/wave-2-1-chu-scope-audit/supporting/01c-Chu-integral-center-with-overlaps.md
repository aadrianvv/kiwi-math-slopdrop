# Chu's sum-dominance conjecture: all integral doubled-center offsets

Assume X={0,...,L}, Y={x+ip/q:0≤i≤m}, p>q≥2 coprime,
0<x<L, and x is noninteger in (1/q)Z (the remaining divisor branch).
Then the conjectured inequality holds whenever t=2x+mp/q−L is
integral, including when mixed and internal sets intersect. By the
short-quotient note, assume m≥q and n=L+1≥p+1. If t=0 symmetry
gives equality. If t<0 reflect both sets about L/2. The new start
L−(x+mp/q) is strictly between 0 and L, and the new offset is −t.
For q=2 the new start is still a strict half-integer since t integral
implies m even; for q≥3 the proof below also allows an integer start.

## A general mixed-gain and internal-loss bound

Continue with U,V,C,B as in 01b. Write M=mp/q, K=floor(min(M,L)/p),
and G=|(C∖(−C))∖(U∪V)|, equal by negation to the gain in identity (1).
Every residue class modulo 1 is represented in C on the rational
grid (1/q)Z. In each class C is an interval of consecutive integer-spaced
points of size ≥n: the mixed strings from Y points of the same residue
have starts spaced by p, and they merge since n≥p+1. As −C=C−t,
each residue has at least h=min(t,n) consecutive newly exposed points
at the right edge of C. In any nonzero residue U is absent, and V is at
most one point in every p consecutive integer-spaced points. Consequently
G≥(q−1)(h−ceil(h/p)).

The integer fiber of C is [y_first−L,y_last]∩Z, where y_first and y_last
are the first and last integer points of Y. It intersects U: y_last>0
and y_first−L<x+p−L<p≤L. Thus B is the union of an initial interval
and a terminal interval of the integer interval U, possibly empty.
Shifting either interval left by t can lose at most ceil(t/p) multiples
of p from V (only the last t integers of the interval are lost).
Moreover the terminal interval contains at most one point of V:
y_last > x+M−p > (K−1)p. The initial interval contains at most K+1
points of V because its right boundary is <p. Therefore the loss
D=|V∩B|−|V∩(B−t)| satisfies all three bounds
  D ≤ 2 ceil(t/p),
  D ≤ ceil(t/p)+1,
  D ≤ K+2.
Also D≤|U∩V|=2K+1. All estimates are upper bounds, even if D is negative.

## q≥3, and t=1 for all q

If q≥3 and 2≤t≤n, h=t and h≥2 ceil(h/p), since p≥4 (even p≥3 suffices).
The gain bound dominates 2 ceil(t/p). If t>n, write L=kp+s,
0≤s<p. Then h−ceil(h/p)=k(p−1)+s≥2k+1 for p≥4:
k≥1 since n≥p+1. This one-residue bound already dominates 2K+1.

For t=1, if x is not a multiple of d=p/q, no Y point is in V.
Every nonzero residue therefore contributes a point of G (its rightmost
point of C is a point of Y). This covers q≥3 since D≤2.

For t=1 and x=ld a positive integer multiple of d, write m=qk+s,
0≤s<q. As t is integral, s+2l is a multiple of q. Also L=M+2ld−1>M,
so K=k. The first integer Y point is p ceil(l/q) and the last is
at least Kp by the end
index formula (equivalently, y_last=p floor((l+m)/q)). There is no
terminal loss. The first mixed integer is
  y_first−L = −Kp+1 + p ceil(l/q)−(s+2l)d ≤ −Kp+1,
because (s+2l)d≥p ceil(l/q). Thus D≤1. The endpoint e=max C is
outside V (e>M) and outside −C (t>0); if e is noninteger it is
outside U as well. If e is integer then q divides l+m and 2l+m,
hence q divides l; at least the last q points of Y exceed M.
One has nonzero residue and is the rightmost mixed point of its
residue, so remains in G.

## q=2, all remaining cases

Here p≥3 is odd and x=a/2 with a positive odd integer. With integral
t, m is even, so M is a multiple of p. Write b=(p−a)/2. The first
integer mixed point is y_first−L=−M+b+t; its last is y_last=M−b.
For t=1,2, if L<M then the terminal interval has no V points
(y_last>M−p≥Kp). The initial interval loses at most one point
since t<p. If L≥M and b≤0 there is again no terminal loss.
If L≥M and b≥1, the initial interval can contain only the V point
−M (its right endpoint is −M+b+t−1<−M+p), and if so still contains
it after shifting by −t (the endpoint becomes −M+b−1). Thus
D≤1 in all instances. For t=2 the nonzero mixed residue contributes
at least one to G. For t=1 the preceding t=1 arguments give at
least one (whether or not x is a multiple of d).

If 3≤t≤n and p≥5, h−ceil(h/p)≥ceil(h/p)+1: indeed
ceil(h/p)≤ceil(h/5) and h≥2ceil(h/5)+1 for h≥3. For p=3 the same
estimate holds for all h≥3 except h=4 (write h=3k+s with 0≤s≤2).
When p=3 and t=4≤n the terminal interval has no V points: if L<M
use y_last>M−p≥Kp; if L≥M then a≥5 so b<0 and y_last>M.
Thus D≤ceil(4/3)=2, supplied by the nonzero residue.

If t>n, p≥5 works by the preceding h−ceil(h/p)≥2K+1 as before.
If p=3 and n is not 1 modulo 3, the same inequality holds by
writing L=3k+s with s≥1. If n=3k+1 and k≥2, the gain from the
nonzero residue is at least 2k≥k+2≥K+2. The sole case n=4 has
a=1,3,5. At a=1 or 3 the integer interval C contains 0, so B has
at most K negatives and one positive point of V. At a=5 its
terminal interval has no V points, and the initial interval
has at most K+1. Thus D≤2, supplied by the nonzero residue.

Identity (1) now proves the claim. The proof does not cover nonintegral
t when m≥q and n≥p+1. No literature priority is claimed.
