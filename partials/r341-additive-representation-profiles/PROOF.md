# Prescribing pair-sum counts in countably infinite abelian groups

> **Research draft.** Not independently reviewed. No claim of priority or formal verification.

A proposed solution of the **abelian group case** of [Nathanson, *Inverse Problems for Representation Functions in Additive Number Theory*, Problem 15, p. 113 (2008)](https://www.theoryofnumbers.com/melnathanson/pdfs/nath2008-124.pdf#page=25). We also give a counterexample to the perfect-basis assertion in [Konyagin and Lev, *The Erdős–Turán Problem in Infinite Groups*, Theorem 1(i)](https://arxiv.org/pdf/0901.1649#page=2) and correct it for countable groups.

## Statement

Let \(G\) be a countably infinite abelian group. Write \(jG=\{jx:x\in G\}\) for the dilation, not the iterated sumset, and \(G[j]=\{x:jx=0\}\). For \(A\subseteq G\), let \(r_A(t)\) count **unordered pairs allowing repetition** from \(A\) with sum \(t\). A perfect basis means \(r_A\equiv 1\). Call \(G\) universal if every \(f:G\to\mathbb N_0\cup\{\infty\}\) with finitely many zeros equals \(r_A\) for some \(A\).

**Theorem.** The following conditions are necessary and sufficient for universality:

1. \(2G\) is infinite;
2. \(|3G|\ge 3\);
3. either \(4G\ne\{0\}\) or \(G[2]=2G\).

For the existence of a perfect basis the criterion is the same except that condition 2 is replaced by \(|3G|\ne 2\).

The two questions thus differ precisely for groups of exponent three. There, even prescribing only *finite, strictly positive* counts can fail.

[Nathanson’s earlier theorem](https://arxiv.org/pdf/math/0211204) gives universality for infinite \(12G\), and treats restricted pairs separately. Our construction uses the pair insertion and small-\(3G\) coset idea of Konyagin and Lev. The group case does not settle Problem 15 for general abelian semigroups or classify the individual attainable profiles on each nonuniversal group.

## An omitted obstruction to a perfect basis

Take
\[
  G=\left(\bigoplus_{j\ge 1}\mathbb Z/4\mathbb Z\right)\oplus\mathbb Z/2\mathbb Z,
  \qquad t=(0,1).
\]
Here \(|2G|=|G|=\aleph_0\). The group contains elements of order four, so it is not the sum of an exponent-three group and a group of order two. But \(t\notin 2G\). A basis must represent \(t=x+y\) with **distinct** \(x,y\). Since \(2t=0\) and \(4G=\{0\}\), we have \(2y=-2x=2x\). The different pairs \((x,x)\) and \((y,y)\) collide.

This contradicts Theorem 1(i) under the convention in [the authors’ text, pp. 1–2](https://math.haifa.ac.il/seva/Papers/ErTur.pdf#page=1), also used in the [published chapter summary](https://link.springer.com/chapter/10.1007/978-0-387-68361-4_14). The proof’s [conditions (a)–(e), p. 6](https://arxiv.org/pdf/0901.1649#page=6) omit the collision of the **two new doubles**. There is no contradiction to the weaker goal of bounded representation counts. This argument works whenever \(4G=\{0\}\) and \(t\in G[2]\setminus 2G\), proving necessity of condition 3 in both statements.

## The other obstructions

A basis of \(G\) is infinite, and doubling is injective on a perfect basis. Hence finite \(2G\) precludes even a perfect basis.

If \(|3G|=2\), let \(e\) be its nonzero element. Then \(6G=0\), \(3e=e\), and \(G=G[3]\oplus\langle e\rangle\) by writing \(x=(x-3x)+3x\). As in Konyagin–Lev, translate a supposed perfect basis to contain 0 (translation shifts the target by twice the translating element). Write \(e=x+y\) with \(3x=0,\ 3y=e\), swapping the summands if necessary. Then \(2y=3y-y=e-y=x\), so \((y,y)\) and \((x,0)\) are distinct pairs with the same sum.

Suppose \(3G=\{0\}\). View \(G\) as \(\bigoplus_{j\ge1}\mathbb F_3\) and let \(L\) consist of nonzero vectors whose last nonzero coordinate is 1. For \(a\in L\) write \(j(a)\) for that coordinate’s index. Prescribe
\[
 f(-a)=\begin{cases}
 3^{j(a)}+1,&a\in L,\\
 1,&a\notin L.
 \end{cases}
\]
Suppose \(r_A=f\). If \(a\in A\cap L\), consider \(x+y=-a\) with \(x,y\in A\). Apart from \(x=y=a\), the three elements \(x,y,a\) are pairwise distinct. Now \(a+x=-y=2y\) has at least two representations, and so does \(a+y=-x=2x\). Therefore \(x,y\in L\). Such summands cannot have a nonzero coordinate beyond \(j(a)\): at the last such coordinate the sum would be 1 or 2. Thus at most \(3^{j(a)}\) choices for \(x\) are possible, including the diagonal, and \(y\) is determined. This contradicts the prescription.

Consequently \(A\) contains no member of \(L\). But two elements outside \(L\) also cannot cancel at their last nonzero coordinate, since the nonzero entries there are 2. For any \(a\in L\), every representation of \(-a\) therefore still has both summands supported on the first \(j(a)\) coordinates, giving the same contradiction. This proves nonuniversality.

In contrast, Konyagin–Lev’s exponent-three perfect basis works: the algebraic closure \(K\) of \(\mathbb F_3\) is countably infinite, so \(K^2\) is isomorphic to \(G\) as an additive group. The graph \(\{(x,x^2):x\in K\}\) is perfect. For target \((s,t)\), the two input values are the unordered roots of \(X^2-sX+(s^2-t)/2\), counting a repeated root as a diagonal pair.

## Construction for all remaining groups

Suppose conditions 1–3 hold. Given \(f\), start with the empty set and visit each target infinitely often. At a stage let \(A\) be the current finite set with \(r_A\le f\) and \(t\) the target. If \(r_A(t)=f(t)\), do nothing. Otherwise we increase \(r_A(t)\) by exactly one and introduce only pairwise distinct new side sums, all outside
\[
   D=(A+A)\cup f^{-1}(0)\cup\{t\}.
\]
Here \(A+A\) is the ordinary sumset. This maintains \(r_A\le f\). The union then works: every pair enters at a finite stage, and each target is either filled to its prescribed finite count or receives arbitrarily many representations.

**Two-point insertion.** For \(u\in G\), put \(v=t-u\). Require \(u,v\) distinct and outside \(A\). The side sums are
\[
  2u,\quad 2v,\quad u+A,\quad v+A.
\]
To secure the requirements it suffices to avoid finitely many prescribed values for \(u\) and \(2u\), and to impose
\[
 3u\notin (t+A)\cup(2t-A),\qquad 4u\ne 2t. \tag{1}
\]
Indeed, excluding \(u,v\in A\) and requiring \(u+A,v+A\) disjoint from \(D\) forbids finitely many \(u\). For \(2u\) exclude \(t\), the sets \(D,2t-D\), and \(t+A-A\), to keep the doubles out of \(D\) and the translates disjoint. A double cannot meet its own translate since its generating element is new. The first condition in (1) excludes collisions of either double with the opposite translate. The second separates the two doubles.

We now verify that a suitable insertion exists in every case.

* **Both \(3G\) and \(4G\) infinite.** Encode the finite forbidden sets for \(u,2u\) and the restriction \(4u\ne 2t\) by a finite forbidden set \(E\) for \(4u\), multiplying the respective values by 4 and 2. Let \(B=(t+A)\cup(2t-A)\). We need \(4u\notin E\) and \(3u\notin B\). This is the coprime \(4,3\) variant of Konyagin–Lev’s Lemma 2: if \(G[3]\) is infinite, choose any fiber of tripling with image outside \(B\). Quadrupling is injective on this infinite fiber, so avoid \(E\). If \(G[3]\) is finite, only finitely many \(u\) have \(3u\in B\); avoid their quadruples together with \(E\) using infinite \(4G\).

* **Finite \(3G\), of size at least 3.** Maintain the additional invariant that the elements of \(A\) have distinct classes modulo \(3G\). Consequently each of \(t+A\) and \(2t-A\) meets \(3G\) in at most one element. Choose \(c\in 3G\) outside these two sets. The fiber \(3u=c\) is infinite and both doubling and quadrupling are injective on it (differences lie in \(G[3]\)). Besides the previous finite exclusions, avoid \(u,v\in A+3G\) and \(2u\in t+3G\), all finite exclusions for \(u,2u\). This preserves the invariant and (1) can be met.

* **Finite nontrivial \(4G\).** Choose \(c\in 4G\) different from \(2t\). On the fiber \(4u=c\), tripling is injective because \(G[3]\cap G[4]=\{0\}\). Doubling has infinite image there: \(G\) is the union of finitely many translates of \(G[4]\), so finite \(2(G[4])\) would make \(2G\) finite. Thus the finite exclusions on \(u,3u\) remove only finitely many points and one can still avoid all forbidden values for \(2u\).

* **\(4G=\{0\}\).** If \(2t\ne0\), the same fiber argument works with \(c=0\). Otherwise \(t\in G[2]=2G\). Use **one** new element \(u\) with \(2u=t\). The fiber is a coset of the infinite group \(G[2]\); avoid \(A\cup(D-A)\). The new double hits \(t\) once, and the sums \(u+A\) are distinct and outside \(D\).

These cases exhaust the possibilities. In particular finite \(3G\) and finite \(4G\) cannot occur together in an infinite group, since \(x=4x-3x\). The construction proves universality and completes both classifications. \(\square\)

## Companions

The [general-cardinal case](INFINITE-GROUPS.md) and [higher orders](HIGHER-ORDERS.md) treat infinite abelian groups. For countable cancellative semigroups see the [pair](cancellative-semigroups.md) and [exact-order](cancellative-orders.md) arguments. The [finite checks](check_higher.py) are supplementary only.
