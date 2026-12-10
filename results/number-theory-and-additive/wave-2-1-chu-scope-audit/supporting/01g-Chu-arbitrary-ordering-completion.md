# Chu's conjecture: completion of the ordering and endpoint audit

**Theorem (full proof draft).** If A is a union of any two nonempty finite
arithmetic progressions of integers, then |A+A|≤|A−A|. The argument
here completes the previous notes without relying on a choice of ordering
in the literature. See [Chu (2019), Conjecture 17](https://arxiv.org/abs/1903.03533).
No priority or independent-review claim is made.

Normalize the smaller positive step to 1 (a singleton may be assigned
any positive step), giving X={0,...,L}, Y={x+ip/q:0≤i≤m} with
p/q≥1 in lowest terms, x rational, and L,m≥0 integers. Retain the
exact identity (1) of 01b and set
  n=L+1, d=p/q, M=md, e=x+M, t=x+e−L, K=floor(min(M,L)/p).
As usual G=|(C∖(−C))∖(U∪V)| and D=|V∩B|−|V∩(B−t)|.
Here V∩U={ip:|i|≤K}. Equal offset t=0 means equality by (1).

Reflection x↦L−e interchanges the signs of t. Choose the orientation
t>0. If then x<0, we necessarily have e>L, so the span of Y contains
that of X. Thus only x≥0 and the nested spans x<0< L<e (allow L=0)
need attention. **Do not assume the smaller-step progression starts
first just by relabeling.**

## First reductions, valid independently of ordering

If K=0, then D≤1. If X∩Y≠∅ we have 0∈C and D≤0. Otherwise
e=max C is outside −C since t>0. For x≥0, if x=0 the sets intersect;
otherwise e>M and e∉V. Also e∉U, since an integer 0≤e≤L would be a
point of X∩Y. If x<0, then e>L, so e∉U. If e∈V then x=e−M is
an integer multiple of d, and 0 lies between x and e on Y's step
grid; this puts 0 in X∩Y. Thus e is a point of G in all needed cases.
This covers short progressions and singleton degeneracies whenever
K=0. In particular for the remainder n≥p+1 and m≥q.

If p>q and x∉(1/q)Z, the proof 01-Chu-integral-center-displacement
applies verbatim: its coset and interval proof uses no ordering of
starts or spans. This also applies to p>q=1 with x noninteger.
For equal steps p=q=1 and x noninteger, work modulo Z. The mixed
set C is a consecutive unit string of size n+m and
|U∩V|=2 min(L,m)+1≤n+m. If 2x is nonintegral, the sum sectors
U,C,V+t occupy distinct cosets and the difference sectors U∪V,C,−C
do as well. The excess is |C|−|U∩V|≥0. If 2x is integral, then
t is integral, and mixed versus internal sectors are disjoint on
both sides. The mixed gain min(t,|C|) pays for an internal loss
of at most min(t,|U∩V|), by translating the integer interval U by t.
We are left with x∈(1/q)Z, including x integer when q=1.

## q=1: the integer mixed interval

Here p≥1, n≥p+1, and C=[x−L,e]∩Z (the mixed strings merge).
For x<0<e−L, C contains U, and D≤0. Otherwise x≥0 and only
the initial part B below x−L can contain V points, since e≥M.
The terminal interval of B, if any, has no contribution to |V∩B|
and can only help in |V∩(B−t)|. Thus D≤ceil(t/p)≤t by translating
the initial integer interval. If D>0 then x−L+Kp>0, which implies
x>0 and e−L>0; the initial interval has at most
ceil((x−L+Kp)/p) points of V, hence at most min(x,e−L), since
Kp≤L,M and all these quantities are integers. Also D≤2K+1≤n+M.
The integers in C strictly above L, M and L−x (the last is max −C)
supply exactly min(e−L,x,t,n+M) points to G. Thus G≥D, including
equal steps p=1.

## q≥2, x≥0: remove the strict interior hypothesis

For q≥3 the proof of 01c for integral t and 01e for nonintegral t
works with arbitrary x≥0 as follows. In both, the initial interval
of B below the first integer mixed point always exists as a
possibly empty interval, as does the terminal one above the last.
If the mixed integer interval misses U, the initial interval can
be all of U: its right endpoint is truncated at L. There is no
split in the opposite direction, since the last integer Y point
is positive. The estimates for q≥3 in those notes use only the
endpoint upper bound on the initial interval, the single possible
terminal V point, interval translation, and the total cap 2K+1.
They do not require x<L. In 01c t=1 with x=0, the initial interval
is empty and the last integer Y point is floor(M/p)p≥Kp, so D≤0;
all other t=1 arguments cover x>0. In 01e the exceptional
j_0=0, i_0=q−1 has x≠0; its estimate from integer gain is
unchanged. No loss estimate using l_0<p is needed for q≥3.

For q=2, x a strict half-integer and x<L, use 01c or 01d.
For x≥L in that half-integer class and m odd, 01d uses only x>0
and the displayed fiber endpoints, so is unchanged even if the
initial interval of B is truncated. For x≥L and m even we have
t≥L+M>n, and the noninteger C fiber contributes at least
n−ceil(n/p)≥2K. The highest integer mixed point y_last=e−d
also contributes one: y_last>L,M since x≥L≥p>d and M≥p>d,
and its displacement from the top of the integer −C fiber is t>0.
Thus G≥2K+1. A strict half-integer x cannot equal integer L.

For q=2 and x a nonnegative integer, separate by parity of m:
* If m is even, t is integral, y_first=x and y_last=e≥M. There
  is no loss from the terminal interval. Translating the initial
  interval gives D≤ceil(t/p). For 2≤t≤n, the nonzero residue
  supplies t−ceil(t/p)≥ceil(t/p), since p≥3. For t>n, it supplies
  at least 2K. If x=0 there is no initial loss. If x>0, we have
  e>L (when x≤L this follows from t>n, and when x>L it is
  automatic); the integer endpoint e is outside U,V,−C and gives
  the last point. For t=1, if x is not a multiple of d, the top
  nonzero-residue point e−d is not in V and supplies one. If x
  is a positive integer multiple of d then x≥p and
  y_first−L=1−M−x≤−M, hence no initial loss. Again x=0 loses
  nothing.
* If m is odd, put M=kp+d. The last integer Y point is e−d=x+kp,
  so there is no terminal loss (the largest integer in V is kp).
  The initial cutoff x−L has x−L+kp=t−x−d, so
  D≤max(0,ceil((t−x−d)/p)). Suppose D>0. The nonzero residue
  has upper displacement t+d>2. Put h=min(n,t+d), an integer.
  If h=t+d, it contributes h−ceil(h/p)≥ceil(t/p).
  If h=n it contributes at least 2K, and the integer mixed
  point e−d supplies one more. Indeed e−d>L because t>x+d,
  e−d>kp because D>0 forces x>0 (if x=0 the initial interval
  is empty), and it is past the integer upper end of −C because
  the displacement t−d is positive.

## q≥2, nested spans x<0, e>L

Only the initial and terminal tails of U can belong to B. The first
integer Y point y_first=x+i_0 d<p and the last y_last=e−j_0 d>L−p
give the tails length at most p each; hence D≤2. Write
l_0=y_first−L, u_0=y_last and use the strips in 01e.

For integral t and q≥3, t≥2 gives G≥2 by the nonzero-residue
strips; for t=1 the strip top in each residue is a Y point, so
G≥2 if x is not a multiple of d. If x is a multiple of d, all
integer Y points are multiples of p; their first is ≤0 and their
last is ≥Kp. Thus V∩B is empty.

For integral t and q=2, m is even. If x is integer then the integer
fiber covers U and D≤0. If x is a strict half-integer,
l_0=x+d−L, u_0=e−d. In fact D≤1: if the terminal tail contains
Kp, then x+d>L−Kp+t by substituting e=L+t−x. The initial tail's
right endpoint after a shift by −t is still at least −Kp.
Its left endpoint is −L−t, so it retains the only possible initial
V point −Kp, if that point was there. Without a terminal V point
there can be at most one loss anyway. For t≥2 the nonzero strip
supplies ≥1. For t=1 it supplies ≥1 if x is not a multiple of d;
otherwise integer Y points are multiples of p, and their first
is ≤0 and last ≥Kp, so no losses.

For nonintegral t and q≥3, use the two possible displacements
δ_± and their strips from 01e. If δ_+ occurs only in residue zero
then j_0=0 and i_0=q−1, so e is integer and there is no terminal
loss. Put s=e−L≥1. The top integer of −C is L−y_first, where y_first=x+(q−1)d.
If y_first≤0 the initial loss is zero, so assume y_first>0.
Then all s integers of C above L are outside −C as well as U. If s≥2, at most ceil(s/p) can be in V, giving
at least one to G. If s=1 and e is not a multiple of p, e gives
one to G. If s=1 and e is a multiple of p, then L−Kp=p−1
(since M≥L), while y_first=x+(q−1)d<p−1 because x<0 and d>1.
The initial tail has no V point. In the other special position
δ_-<0 occurring only in residue zero, i_0=0 so there is no
initial V point. The nonzero-residue displacement δ_+=t+d is
an integer ≥2, supplying the one needed point. Otherwise either
one magnitude ≥3 is available in a nonzero residue, giving at
least two, or the two magnitudes are both 2 (p=4), giving two
disjoint nonzero strips as in 01e. If δ_-≥0, a nonzero δ_+≥p
also suffices.

Finally if q=2 and t is nonintegral, m is odd, so exactly one of
x,e is integer. If x is integer, the initial tail is empty and
the nonzero displacement t+d≥2 supplies ≥1. If e is integer,
the terminal tail is empty and the nonzero displacement is t−d.
Magnitude ≥2 supplies ≥1. For |t−d|≤1, e−L=s≥1. If
y_first=x+d≤0, no initial loss; otherwise all s integer points
of C above L are outside −C because its top integer is L−y_first.
For s≥2 at least one avoids V. For s=1 the point e qualifies
unless p divides e; in that case L−Kp=p−1 and y_first=x+d<p−1,
so the initial tail has no V point.

All cases of (1) are covered.
