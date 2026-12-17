# Explicit pp NAE gadgets for rooted and rerooted phylogeny, including repeated representatives

17 December 2026. Auxiliary lemma for the named finite-height induction. It clarifies two presentation seams in the printed preprint proofs of [Bodirsky–Jonsson–Van Pham, arXiv:1503.07310, Propositions 7 and 8](https://arxiv.org/pdf/1503.07310#page=40). The published authors supply the underlying poly-time/hardness dichotomies and the NAE witness pattern. The addition below is a direct proof on all representative tuples, including repeated arguments and actual pp equality of the interpreted bits.

## 1. Rooted construction

Let (L;C) be the countable homogeneous binary branching leaf structure. Write C(x;y,z) for x the outgroup. Let N_d(x,y,z) hold when the three arguments are distinct and the middle argument is not the outgroup, i.e. C(x;y,z) or C(z;x,y). It suffices that C and N_d be pp-definable; if N is given use C-derived inequalities to obtain N_d, and if only N_d is given use BJP Lemma 1 to derive C. Choose distinct constants b,c. The domain D(x)=N_d(b,x,c) is the union of the two open side cones D_0={x≠b,c:C(c;b,x)} and D_1={x≠b,c:C(b;x,c)} of b,c. The map bit(x)=i for x in D_i will be our interpretation map.

The key extra pp predicate is
```
Clone(x,x') := D(x) ∧ D(x') ∧ C(b;x,x') ∧ C(c;x,x').
```
Any Clone pair is same-bit: if the bits differed, one anchor shares the side of x and the other shares the side of x', and neither can outgroup both x,x'. Conversely each x has arbitrarily many Clone representatives: given any finite list of forbidden values, attach a fresh leaf to the finite rooted tree close enough to x that the new leaf is a sibling of x in that finite extension. The Fraïssé extension property realizes it. It has the same bit as x, and both anchors are outgroups to the sibling pair.

Let W(x',y',z';u,v) be the conjunction
```
N_d(x',u,y') ∧ N_d(u,v,z') ∧ N_d(u,b,v) ∧ N_d(u,c,v).
```
Define NAE*(x,y,z) by existentially choosing x',y',z',u,v, requiring Clone(x,x'), Clone(y,y'), Clone(z,z'), and W. This is the BJP witness pattern applied to fresh local clones; using it directly on x,y,z would make its first strict atom fail if x=y.

Soundness: if the three inputs have one common bit, their clones are in its cone as well. The first conjunct forces u into that cone (outside it, u is the forbidden middle outgroup), and the second forces v into it by the same logic. Then the opposite anchor is the forbidden middle outgroup for the third or fourth conjunct. Completeness: choose the three clones mutually distinct. For a mixed-bit triple at least one of x',y' has bit opposite z'. Choose u fresh and sufficiently close to that endpoint. If x',y' have the same bit, being close to a selected endpoint makes that endpoint and u a cherry relative to the other, so u is not outgroup; if they differ, u is again not outgroup. Choose v fresh and sufficiently close to z', guaranteeing N_d(u,v,z'). Now u,v lie on opposite sides, hence either anchor belongs to one of their sides and is not the outgroup to the two; both final conjuncts hold. All required fresh witnesses exist simultaneously by the finite extension property. This proves the exact bit pullback of NAE, even when x=y or another repetition occurs.

Equality of bits is genuinely pp:
```
EqBit(x,y) := D(x) ∧ D(y) ∧ ∃t[D(t) ∧ NAE*(x,x,t) ∧ NAE*(y,y,t)].
```
Thus this is a literal one-dimensional pp interpretation of Boolean NAE with b,c, not just a reduction for 3-uniform instances. A fourth chosen value is not required for Boolean NAE itself. If K_3 is desired, pin one named representative of bit 1 (or choose it by the pp test D(x)∧C(b;c,x)). On Boolean copies, the ternary domain "exactly one 1" is NAE(x_1,x_2,x_3) and all pairwise clauses NAE(x_i,x_j,1). The edge relation is three clauses NAE(x_i,y_i,1); interpreted equality of codes is EqBit coordinatewise. This gives the literal K_3 interpretation including repeated graph vertices.

## 2. Rerooted strict quartets

Let Q_d be the strict four-leaf resolution predicate, named on four pairwise distinct leaves. Fix a new anchor a and pp-restrict to L\{a} by ∃y,z Q_d(a,x;y,z), available for every x≠a by the binary tree extension property. For x,y,z distinct in this domain set C_d^a(x;y,z)=Q_d(a,x;y,z). Recover full C^a by
```
C^a(x;y,z) := ∃w [C_d^a(x;y,w) ∧ C_d^a(x;z,w)].
```
As in the usual rooted formula this tests that y,z are in the same offshoot relative x, and handles y=z while rejecting x=y or x=z. It is the C-structure obtained by rerooting at a, proved in [BJP, arXiv:1408.2554v2, Lemma 14 and its proof](https://arxiv.org/pdf/1408.2554v2#page=10).

The **old atomic strict quartet** restricted to L\{a} is the unrooted Q_d of C^a. Precisely, the rooted definition would appear to require
```
[C_d^a(z;x,y) ∧ C_d^a(t;x,y)] ∨ [C_d^a(x;z,t) ∧ C_d^a(y;z,t)].
```
On four distinct retained leaves it is equivalent to old Q_d(x,y;z,t) by the two D-consequences of [BJP, arXiv:1408.2554v2, Lemma 12](https://arxiv.org/pdf/1408.2554v2#page=10): each conjunctive term forces the split, and a true split places a on at least one enlarged side. On repeated leaves the old strict quartet is false, so interpret Q_d by itself, not by the displayed disjunction. Every variable in the rerooted language is restricted to the pp domain.

Now take the rooted scalar expansion with full C^a and inherited Q_d. The split relation of Q_d is nonaffine: it contains 0000 and singleton vectors 1000,0010, by rooting a finite resolved quartet along the indicated pendant edge, but not their exclusive-or 1010 because that is the incompatible split xz;yt. [BJP, arXiv:1503.07310 Lemma 21](https://arxiv.org/pdf/1503.07310#page=20) therefore yields pp-defined N on this scalar structure, and imposing all three rooted disequalities yields N_d. Carry out §1 with two further distinct anchors b,c in the rerooted domain. We get literal pp NAE, hence literal pp K_3, with these finitely many constants. No join or disjunction of pp predicates has been used.

The use of constants for CSP hardness is routine in every model-complete core here: replace all pinned constants by a shared variable tuple and conjoin its actual pp orbit. Every solution with that orbit can be moved to the designated constants via an automorphism. This removal does not by itself assert a parameter-free pp *interpretation*; the advertised unnamed classification may still use Steel's strict quartet NP-completeness directly.
