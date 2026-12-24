# Exact orders on countable cancellative semigroups

> **Research draft.** Not independently reviewed. No claim of priority or formal verification.

We extend [the pair-sum result for cancellative semigroups](cancellative-semigroups.md) and [the higher-order group theorem](HIGHER-ORDERS.md). Throughout \(X\) is a nonempty countable cancellative abelian semigroup and \(h\ge2\). We count unordered multisets of exactly \(h\) terms, allowing repetition. Call \(X\) universal at order \(h\) if every function to \(\mathbb N_0\cup\{\infty\}\) with finitely many zeros is such a representation function. A perfect basis has constant count one.

**Theorem.**

1. If \(X\) has no identity, then universality, existence of a perfect basis, and \(X=X+X\) are equivalent. In particular the criterion does not depend on \(h\).
2. If \(X\) has an identity with unit group \(U\), then \(X\) is universal if and only if \(U\) is universal. When \(U\) is infinite, \(X\) has a perfect basis if and only if \(U\) does.

For an infinite \(U\), the order-two criteria are in [the countable pair theorem](PROOF.md). For \(h\ge3\), universality and perfection are both equivalent to
\[
 |jU|=\infty\quad(1\le j\le h),\qquad
 \text{not}\big(h\text{ is even and }|(h+1)U|=2\big),
\]
where \(jU\) denotes the image of multiplication by \(j\). A finite \(U\) is never universal; we make no perfection assertion in that case.

## No identity

Embed \(X\) in its group of differences \(G\) as in the pair-sum result. There is no 0 in \(X\). Clearly universality implies perfection, and perfection implies \(X=X+X\) by grouping summands. Suppose \(X=X+X\). Put \(D_s=\{x\in X:s-x\in X\}\). For every positive integer \(m\),
\[
 \{mx:x\in D_s\}\quad\text{is infinite for every }s\in X. \tag{1}
\]
Indeed, if not, choose \(s\) minimizing its finite cardinality, necessarily positive. For \(s=u+v\) with \(u,v\in X\) we have \(D_u\subseteq D_s\) and \(D_u+v\subseteq D_s\). Minimality implies \(mD_u=mD_s\), so the finite nonempty set \(mD_s\) is preserved by translation by \(mv\). A positive multiple of \(v\) is 0, impossible.

We perform the insertion construction of [the higher-order theorem, Sections 2 and 4](HIGHER-ORDERS.md), now **forbidding all nonconstant pattern differences**, including the exceptional ones. This also applies when \(h=2\), without using the pattern lemma. More explicitly, at each stage \(A\) is finite with unique multiset sums of each length \(k<h\). We need \(h\) fresh points \(y_i\) summing to the target \(t\). For every pair of patterns of length at most \(k\) in the \(h\) new points with nonconstant difference \(d\), exclude \(d\cdot y\) from the corresponding finite set of differences of old sums. This separates sums of length \(k\le h\), including the length-one requirements. For each nonconstant new pattern of an \(h\)-sum, also exclude its total with the old part from the old \(h\)-sums, \(t\), and the zeros of the profile. Equal patterns involving new points use uniqueness of old sums of length less than \(h\). A nonzero constant difference can only compare the all-ones pattern with an old \(h\)-sum at \(t\); this is intended.

To meet all these finite exclusions, set \(r_0=t\) and successively choose
\[
 y_i\in D_{r_{i-1}},\quad r_i=r_{i-1}-y_i\in X\quad (1\le i<h),\qquad y_h=r_{h-1}.
\]
Each form becomes \(d_h t+\sum_{i<h}(d_i-d_h)y_i\). At the last index \(i<h\) with \(d_i\ne d_h\), impose its finite exclusions. They can all be met simultaneously: take a common multiple \(m\) of the absolute nonzero coefficients involved. Each forbidden value excludes at most one value of \(my_i\), and (1) applies to \(D_{r_{i-1}}\). This completes the insertion. Visiting every target infinitely often and inserting only when its count is deficient realizes the profile.

## With an identity

Embed \(X\) in \(G\) as before and write \(U=X\cap(-X)\). Any sum belonging to \(U\) has all summands in \(U\), so the necessary conditions follow by restriction. In particular a finite unit group cannot give universality. We now assume \(U\) is infinite. Universality for \(h=2\) is in [the pair result](cancellative-semigroups.md). For \(h\ge3\), universality of \(U\) is equivalent to perfection of \(U\), so it suffices to prove universality of \(X\). At the end we handle the sole remaining order-two perfection case.

Let \(N=h+1\), \(H=NU\). Fix \(f\) and, at a step with finite old \(A\), a target \(t\) whose count is deficient. Keep uniqueness of all shorter sums, using the ordinary exclusions of [Section 2](HIGHER-ORDERS.md), and keep \(A\) distinct modulo \(H\) if \(H\) is finite. We will prescribe cosets of \(U\) for the new labels, always so that these cosets sum to the class of \(t\). Every element of a coset used belongs to \(X\), since \(X+U=X\). Selecting a tuple of coset representatives of sum \(t\), the free parameter group for varying the tuple is \(U^{h-1}\), with the last point fixed by the sum. All nonconstant ordinary forms have infinite image, by the dilation conditions on \(U\); finite forbidden sets in \(G\) are allowed. The only possible double side sums thus come from
\[
 Ny_i=t+a,\quad a\in A,\qquad
 h y_i=a+\sum_{j\ne i}y_j. \tag{2}
\]
They must be confined to sites where \(f(h y_i)\ge2\).

### Nontrivial \(H\)

When \(t\) is a unit, choose only units. Then (2) requires \(a\in U\); the unit-group insertion applies unchanged. More explicitly, use the choices of Sections 4.1 and 4.2 of the higher-order theorem for \(|H|\ge3\) and \(|H|=2\), respectively. In the latter case \(h\) is odd; use the same fixed density limit point in the two unit fibers throughout. At **all** stages, including nonunit targets, exclude unit labels in \(F=\{u\in U:f(hu)\ge2\}\) belonging to a fiber of zero limiting density.

When \(t\) is a nonunit, take \(h-1\) units followed by a point of \(t+U\). For the unit coordinates (2) is impossible. For the last coordinate it suffices that
\[
 Ny_h-Nt\notin A-ht.
\]
If \(H\) is infinite, this is one more ordinary finite exclusion on a form of infinite image. If \(H\) is finite, at most one element of \(H\) lies in \(A-ht\). Choose another value \(c\in H\), possible since \(H\) is nontrivial. Prescribe \(Ny_i\) for \(i<h\) to have sum \(-c\); then \(Ny_h-Nt=c\). The restrictions on the parameters have finite index, so ordinary exclusions are still possible. For \(|H|=2\), sampling the unit parameters independently from the chosen fibers in finite subgroups of \(U\) also meets the zero-density invariant: all ordinary exclusions have vanishing probability, as in [Section 3](HIGHER-ORDERS.md). Thus no new double side sum arises at a nonunit-target stage.

### Trivial \(H\): choosing the cosets

Write \(Q=X/U\), a submonoid of \(G/U\). No nonzero \(q\in Q\) is torsion: a positive multiple of a representative would be a unit, making that representative a unit. On \(Q^*=Q\setminus\{0\}\) we need a set \(P\) such that
\[
 q\notin P\quad\Longleftrightarrow\quad q=hp\ \text{for some }p\in P
 \qquad(q\in Q^*). \tag{3}
\]

Here is a proof not requiring injectivity of multiplication by \(h\). Draw arrows \(p\to hp\); every vertex has one outgoing edge and there are no directed cycles by nontorsion. Start with all vertices unassigned. Assign a vertex **out** if it has a predecessor already **in**, and **in** if all its predecessors are already **out** (including no predecessors). Repeat at successor ordinals, taking unions at limits, until no further assignment is possible. This terminates since every nonstationary step assigns a new vertex. The assignments are consistent: an **in** vertex has all its predecessors **out**, and an **out** vertex has a fixed **in** witness. At termination each remaining vertex has no **in** predecessor and at least one remaining predecessor. The underlying undirected graph on the remaining vertices is a forest: a finite undirected cycle would force each vertex of the cycle to direct its only outgoing edge along the cycle, giving a directed cycle. Bipartition each remaining tree and assign alternating **in** and **out**. Each newly **out** vertex has a newly **in** predecessor. The **in** vertices give (3).

Use only labels in \(U\) and in cosets \(p\in P\). For every such coset, including the zero coset, choose a representative \(b_p\in X\) with \(b_0=0\) and define
\[
 f_p(s)=f(hb_p+s)\quad(s\in U),\qquad F_p=\{u\in U:f_p(hu)\ge2\}.
\]
Apply [Section 4.3](HIGHER-ORDERS.md) on \(U\) with this \(f_p\) to fix a set \(L_p\subseteq U\) of allowed offsets. We record exactly the properties used:

* \(L_p\) occupies a positive proportion along arbitrarily large finite subgroups of \(U\).
* For any \(s\in U\), a positive proportion of tuples of sum \(s\) along arbitrarily large finite subgroups have all offsets in \(L_p\). If \(-s\in L_p\cap F_p\), a positive proportion can in addition have all offsets in \(F_p\).

Here and below, a strict majority means a proportion at least \(1/2+\epsilon\) for some fixed \(\epsilon>0\). Indeed if \(F_p\) is a strict majority along arbitrarily large subgroups or gives positive proportions of \(h\)-tuples at every fixed shift, take \(L_p=U\): restricting to \(F_p\) is then necessary only at an insertion with an old exceptional label. In the case where the complement of \(F_p\) is a strict majority along arbitrarily large subgroups, one may take this complement as \(L_p\). In the index-two case it is \((F_p\cap C)\cup((U\setminus F_p)\setminus C)\), with \(C\) the coset there. The additional condition then implies \(s\in C\); since \(h\) is odd we may require every offset to be in \(C\), losing only a constant factor. The properties follow also for the zero coset.

For a target \(t\) with class \(hp\), \(p\in P\) (or \(t\in U,\ p=0\)), choose all labels \(b_p+u_i\) in this coset, with \(u_i\in L_p\) and \(\sum u_i=s=t-hb_p\). Equation (2) can only use \(a=Nb_p-t=b_p-s\). If such an \(a\) is old, \(ha=t\) because \(NU=0\), so the deficient target has \(f(t)\ge2\). Therefore \(-s\in L_p\cap F_p\) and we can demand \(u_i\in F_p\) for every \(i\). In either case the positive proportions above beat the ordinary exclusions, by finite subgroup sampling in \(U\). This handles every target outside \(P\).

For a target \(t\) in a class \(p\in P\), use \(h-1\) units and one new point of \(b_p+L_p\). Equation (2) is impossible for a unit coordinate, and for the last coordinate it would require an old label in class \(hp\), excluded by (3). We must still ensure that the \(h-1\) unit offsets belong to \(L_0\). Here \(L_0\) is either \(U\), or has density tending to one, or has density at least \(1/2+\epsilon\) along arbitrarily large finite subgroups, for some \(\epsilon>0\). Thus every fixed sum of \(h-1\ge2\) unit offsets can be attained in \(L_0\) with positive proportion along arbitrarily large finite subgroups: use the strict-majority intersection bound of Section 4.3 with \(h-1\) in place of \(h\).

To avoid requiring simultaneous density information for \(L_0,L_p\), choose the nonunit point \(y_h\in b_p+L_p\) **first**. For an ordinary exclusion on \(d\cdot y\), if all \(d_i\) for \(i<h\) are congruent to \(c\) modulo \(N\), then the form equals \(ct+(d_h-c)y_h\), since the first \(h-1\) labels are units killed by \(N\). The coefficient \(d_h-c\) is nonzero modulo \(N\), as otherwise \(g(d)\) would exceed \(h\). Hence its image on \(U\) is infinite by the dilation conditions. Finite subgroup sampling therefore allows \(y_h\) to satisfy all such exclusions, since \(L_p\) has positive proportion along arbitrarily large subgroups. Fix this \(y_h\). Every remaining exclusion then has infinite image on the tuples of \(h-1\) units with sum \(t-y_h\): two of their coefficients differ by a nonzero residue modulo \(N\), permitting opposite shifts in those two coordinates. Sampling now meets these remaining exclusions with all unit labels in \(L_0\). This finishes the construction.

### Order two and perfection when \(3U=\{0\}\)

By the pair-sum criterion this is the only infinite-unit case not already handled by universality. Use (3) with \(h=2\). At each unrepresented target \(t\), if its class is \(2p\), \(p\in P\), take two new labels from class \(p\); for \(t\in U\) use the zero class in the same way. If the class is \(p\in P\), use one unit and one label of class \(p\).

With \(y_1+y_2=t\), varying the first point by a unit and the second oppositely avoids all ordinary pair exclusions, including \(4y_1\ne2t\), since multiplication by \(1,2,4\) has infinite image on \(U\). The remaining collisions would require \(3y_i=t+a\) for some old \(a\in A\). With both labels in the class of \(b_p\), this gives \(a=3b_p-t\), hence \(2a=t\) since \(2b_p-t\in U\). But \(t\) was not represented. With the two labels in different classes, the unit coordinate cannot give this collision, while the other would require an old label in class \(2p\), forbidden by (3). Thus each insertion preserves uniqueness. Visiting all targets proves existence of a perfect basis. \(\square\)
