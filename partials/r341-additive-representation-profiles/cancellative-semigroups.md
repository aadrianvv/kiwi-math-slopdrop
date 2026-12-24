# The cancellative semigroup case of Nathanson’s Problem 15

> **Research draft.** Not independently reviewed. No claim of priority or formal verification.

This note extends [the pair-sum theorem](PROOF.md) to all countable cancellative abelian semigroups. The question in [Nathanson, *Inverse Problems for Representation Functions in Additive Number Theory*, Problem 15, p. 113 (2008)](https://www.theoryofnumbers.com/melnathanson/pdfs/nath2008-124.pdf#page=25) also allows noncancellative semigroups. We make no classification claim for those.

Let \(X\) be a nonempty countable abelian semigroup satisfying cancellation. Say \(X\) is universal if every \(f:X\to\mathbb N_0\cup\{\infty\}\) with finitely many zeros is the representation function of some \(A\subseteq X\), counting unordered pairs with repetition allowed. Such an \(A\) is automatically an asymptotic basis in the sense required.

**Theorem.** There is the following dichotomy.

* If \(X\) has an identity, then \(X\) is universal if and only if its group of units \(U\) satisfies
  \[
  |2U|=\infty,\qquad |3U|\ge3,\qquad
  4U\ne\{0\}\text{ or }U[2]=2U.
  \]
* If \(X\) has no identity, then \(X\) is universal if and only if each \(t\in X\) has infinitely many decompositions \(t=x+y\) in \(X\).

Here \(jU\) is the image of multiplication by \(j\) and \(U[2]\) its doubling kernel. In the first condition, \(|2U|=\infty\) means that \(2U\) is infinite.

## Proof

Use the embedding of a cancellative abelian semigroup in its group of differences \(G\). For completeness, on \(X^2\) take the equivalence relation \((a,b)\sim(c,d)\) if \(a+d=b+c\); transitivity follows by cancellation. The classes form an abelian group under componentwise addition, with identity \([(a,a)]\) and inverse given by reversing the coordinates. The map \(x\mapsto[(x+w,w)]\) is an injective homomorphism independent of the choice of \(w\in X\). Thus \(X\) has an identity exactly when \(0\in X\); in that case its units are \(U=X\cap(-X)\).

For an insertion at \(t\), put \(D_t=\{u\in X:t-u\in X\}\), with subtraction taken in \(G\). Given the old finite set \(A\), write \(D=(A+A)\cup\{t\}\cup f^{-1}(0)\). As in the pair-sum theorem one can increase the count at \(t\) by exactly one, adding only fresh, distinct side sums outside \(D\), by inserting \(u,v=t-u\) if one can choose \(u\in D_t\) satisfying
\[
 u\notin B_1,\qquad 2u\notin B_2,\qquad
 3u\notin (t+A)\cup(2t-A),\qquad 4u\ne 2t, \tag{1}
\]
where one may take
\[
 B_1=A\cup(t-A)\cup(D-A)\cup(t+A-D),\qquad
 B_2=\{t\}\cup D\cup(2t-D)\cup(t+A-A).
\]
Indeed the new side sums are \(2u,2v,u+A,v+A\). The first two exclusions give distinct new points, keep the side sums outside \(D\), and separate the two translates. Cancellation separates each double from its own translate. The tripling exclusion separates each double from the opposite translate, and the quadrupling exclusion separates the doubles.

Visit every target infinitely often, performing an insertion whenever the prescribed count has not yet been reached. The finite-stage upper bounds are preserved, and all required representations are obtained in the union. It remains to justify the choices.

### No identity

Necessity follows by asking for the constant infinite profile. Suppose each \(D_t\) is infinite. We claim \(12D_t=\{12u:u\in D_t\}\) is infinite for every \(t\). If not, choose \(t\) minimizing its finite cardinality, which is positive. Write \(t=u+v\) with \(u,v\in X\). Since \(D_u\subseteq D_t\), minimality gives \(12D_u=12D_t\). But \(D_u+v\subseteq D_t\); hence
\[
 12D_t+12v=12D_u+12v\subseteq12D_t.
\]
A nonempty finite set in a group cannot be preserved by translation by an element of infinite order. Therefore \(12v\) is torsion, so some positive multiple of \(v\) is 0. This puts \(0\) in \(X\), a contradiction. The claim follows. Since \(1,2,3,4\) divide 12, every forbidden value in (1) rules out at most one value of \(12u\). This finishes the construction.

### Identity present

If \(x+y\in U\) with \(x,y\in X\), then both are units, since \(-x=y-(x+y)\in X\) and analogously for \(y\). Any prescribed profile on \(U\) with finitely many zeros can be extended by 1 off \(U\), so universality on \(X\) implies universality on \(U\). A finite \(U\) cannot represent the constant infinite profile. For infinite \(U\), necessity follows from the countable pair-sum theorem.

Conversely, assume the three conditions on \(U\). Since \(U\subseteq D_t\) for every \(t\), we may restrict \(u\) in (1) to \(U\), while \(v=t-u\) need not be a unit. The forbidden sets in \(G\) may simply be intersected with the relevant images of \(U\). We spell out two issues introduced by the nonunit elements.

* If \(3U\) is finite, keep **all** of \(A\) distinct modulo \(3U\) in \(G\). Each of \(t+A\) and \(2t-A\) meets \(3U\) in at most one element, leaving a choice \(3u=c\in3U\). The fiber in \(U\) is infinite, with doubling and quadrupling injective on it. Besides (1), require \(u,v\notin A+3U\) and \(2u\notin t+3U\) to retain the invariant. These remove only finitely many possibilities on the fiber.
* If \(4U=\{0\}\) and \(2t=0\), then \(t\) is a unit. By \(U[2]=2U\), the fiber \(2u=t\) in \(U\) is infinite. Insert just one \(u\) from this fiber outside \(A\cup(D-A)\); its double hits \(t\), and its other sums are distinct and avoid \(D\).

Otherwise the remaining cases are exactly the fiber choices in [the countable proof](PROOF.md). If \(4U\) is finite and \(4u=c\ne2t\) is available, tripling is injective on this fiber and doubling has infinite image there since \(2U\) is infinite. If \(3U,4U\) are infinite, group the finitely many \(u,2u,4u\) exclusions into a finite set of forbidden quadruples. When \(U[3]\) is infinite, choose a tripling fiber outside the forbidden triples; quadrupling is injective there. When \(U[3]\) is finite, excluding finitely many triples removes only finitely many points and one uses infinite \(4U\). This proves sufficiency. \(\square\)
