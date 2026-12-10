# A two-quadric obstruction in dimension five (finite-field model)

**Theorem.** For odd prime powers q > 25, let Q_0 and Q_1 be independent
homogeneous quadrics in six variables over F_q. Any subset S of their
common F_q-projective zeros with no five points on an F_q-projective
plane has O(q^2) points with absolute constant. In particular the
dimension-four trace-pencil construction cannot yield a size Omega(q^3)
five-dimensional finite-field set by taking a subset of a different
two-quadric intersection. This theorem concerns coplanarity over F_q;
it does not rule out integer lifts that destroy finite-field coplanarity.

## 1. Good pencil member for the upper bound

Suppose a nonzero pencil member R is degenerate or nonsingular split.
Let W be its radical and let r be its rank. The zero locus of R has
O(q^4) rational projective points: the elementary degree-two
Schwartz–Zippel bound gives at most 2 q^5 vector zeros, and each
projective point gives q-1 nonzero vectors.

Call a point nonradical if it is outside P(W). If nonradical zeros
exist, there is a totally isotropic vector 3-space meeting the
nonradical set: in a nondegenerate complement to W the Witt index w
is positive; for r=5, w=2 and dim W=1, for r<=4 we have dim W>=2,
and for r=6 split we have w=3. Choose the 3-space inside the sum of
W and a maximal isotropic space of the complement. Its projective
plane has at least q^2 nonradical points. The isometry group of R
is transitive on nonradical projective zeros. Indeed Witt extension
gives transitivity on nonzero isotropic vectors in the nondegenerate
complement, and linear changes (v,w) -> (v,w+L(v)) align the radical
coordinates. Average all images of the chosen plane under this group.
Each contains at most four points of S. Consequently the nonradical
part of S has size at most 4 O(q^4)/q^2 = O(q^2). The radical has
projective dimension at most four because R is not zero. If its
dimension is at least two, average its projective planes; the
ratio of its total size to a plane's size is O(q^2), so again S
has at most O(q^2) points there. For dimension zero or one the
bound is immediate. This argument also handles the case of no
nonradical zeros.

## 2. The remaining pencil has a rigid normal form

Assume every nonzero pencil member is nonsingular and nonsplit.
Let B be the bilinear pairing of Q_0 and define the B-self-adjoint
map T by Q_1(x)=B(Tx,x). The determinant of the pairing for tQ_0-Q_1
equals det(B) f(t), where f is the monic degree-six characteristic
polynomial of T. It has no F_q-root. The quadratic character of all
these determinants is constant, since Witt type is constant in even
dimension. So the quadratic character of f is constant. If f were
not a square, the Weil multiplicative-character bound
|sum_t chi(f(t))| <= 5 sqrt(q) would contradict its absolute value q.
Thus f=g^2 with g an irreducible cubic: g has degree three and no
linear factor.

The minimal polynomial is g or g^2. In the latter case the space
is cyclic (degree of minimal polynomial equals the dimension).
In the cyclic model F_q[t]/(g^2), g(T) has rank three and square zero.
Since g(T) is self-adjoint its image is a totally isotropic vector
3-space for B, contradicting nonsplit type. The minimal polynomial
is therefore g. Put E=F_q[T] ~= F_(q^3), so the original vector
space has dimension two over E. Define the E-valued form b by

```math
\mathrm{Tr}_{E/\mathbb{F}_q}\bigl(c\,b(x,y)\bigr) = B(cx,y)\qquad \text{for all } c\in E.
```

The trace pairing gives existence and uniqueness. All c act
self-adjointly, so b is symmetric and E-bilinear, and it is
nondegenerate since B is. It is anisotropic since an isotropic
E-line for b would be a totally isotropic vector 3-space for B.
Over the odd finite field E a 2D anisotropic quadratic form is
a scalar times the norm from F_(q^6) to E (diagonalize and take
a square root of the nonsquare ratio of its diagonal coefficients
with the sign reversed). Thus in coordinates z in F_(q^6) the
two equations are

```math
\mathrm{Tr}_{E/\mathbb{F}_q}\bigl(a\,N(z)\bigr)=0,\qquad \mathrm{Tr}_{E/\mathbb{F}_q}\bigl(a t\,N(z)\bigr)=0,
```

where a is nonzero and t is the generator T in E. The trace
equations put N(z) in a 1D F_q-space K=k F_q in E.

## 3. Partition into lines

For any nonzero solution z, the set z F_(q^2) gives an entire
projective F_q-line of solutions: the relative norm N(w)=w^(1+q^3)
for w in F_(q^2) is w^(1+q) in F_q. These lines partition the
projective solutions since two multiplicative cosets of
F_(q^2)^* are equal or disjoint. The norm on nonzero elements
has fibers of size q^3+1, so X has q^3+1 projective points, and
its partition has (q^3+1)/(q+1) = q^2-q+1 lines. Each can hold at most
four points of S, because five collinear points also lie on a
plane. Thus |S| <= 4(q^2-q+1) in this case. This finishes the proof.

## Use and limits

The four-dimensional result uses a five-variable (odd-dimensional)
pencil with no rational singular member. This proof shows the
direct six-variable analogue cannot attain the fiber-bound exponent
over finite fields. It is not a general upper bound for Green #74,
not a bound on a set merely lying on real quadrics, and not a
claim that all finite-field methods fail. Higher-degree surfaces or
integer lifts that break modular coplanarity remain viable.

Standard inputs: Witt extension and finite-field quadratic forms,
Weil's quadratic-character bound (e.g. https://fanchung.ucsd.edu/wp/sum.pdf),
and nondegeneracy of finite-field trace pairings. Exact prior
occurrence of this obstruction not established.

## Fiber corollary in all affine dimensions d >= 5

Any no-five-coplanar S in the common zero set of two linearly independent
polynomials of degree at most two on F_q^d has O(q^(d-3)) points. If
their homogeneous quadratic parts are independent, their evaluation
vectors as a pair span F_q^2 (a nonzero quadratic of degree below q
cannot vanish everywhere). Choose two witnesses to this spanning and
put them in a 5D direction U. On every affine coset of U the leading
forms remain independent. Apply the projective theorem after
homogenizing each restriction, and sum over q^(d-5) cosets. If the
homogeneous parts are dependent but not both zero, use a polynomial
basis with one quadratic and one affine linear member. If the latter
is nonzero constant the zero locus is empty. Otherwise take U to
contain a vector where the leading quadratic does not vanish and
one where the linear part does not vanish. Again the restrictions on
each coset are independent. If both members are affine linear, the
intersection is empty or an affine (d-2)-flat, on which a partition
into parallel planes gives the stronger bound 4 q^(d-4).
