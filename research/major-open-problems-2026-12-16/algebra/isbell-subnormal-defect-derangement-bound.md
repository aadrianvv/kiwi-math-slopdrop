# A sharp fixed-point bound for bounded subnormal defect

Research manuscript, 18 December 2026. This extends the bounded-class Isbell estimate from normal Sylow subgroups to arbitrary Sylow subgroups, in a quantitative subnormal-defect form. It does not solve Isbell without a group-structural restriction.

## 1. The fixed-point union bound

Let \(G\) be a finite group and let the point stabilizer \(H\) in its coset action have a subnormal chain
\[
 H=H_0\trianglelefteq H_1\trianglelefteq\cdots\trianglelefteq H_c=G,\qquad c\ge1.
\]
Then the fraction of elements fixing at least one point satisfies
\[
 \Pr_{g\in G}\{\operatorname{Fix}_{G/H}(g)\ne\varnothing\}
 \le \min_{1\le j\le c}[H_j:H_{j-1}]^{-1}
 \le [G:H]^{-1/c}.
\tag{1}
\]
Indeed any element fixing a point belongs to a \(G\)-conjugate of \(H\), hence to a conjugate of \(H_{j-1}\). Because \(H_j\) normalizes \(H_{j-1}\), the latter subgroup has at most \([G:H_j]\) conjugates. Their union has size at most \([G:H_j]|H_{j-1}|\), giving the first inequality for every \(j\). The product of the chain indices is \([G:H]\), giving the second.

If \(G\) is nilpotent of class at most \(c\), this applies to every \(H\): for its upper central series \(1=Z_0,\ldots,Z_c=G\), we have \(HZ_{j-1}\trianglelefteq HZ_j\), since \(Z_j/Z_{j-1}\) is central in \(G/Z_{j-1}\). Repeated terms cause no difficulty. More generally, if a possibly intransitive finite action has orbit lengths \(n_j\) and orbit-stabilizer subnormal defects at most \(c_j\ge1\), the proportion of derangements is at least
\[
 1-\sum_j n_j^{-1/c_j}.
\tag{2}
\]
The sharper first bound in (1) can be used orbit by orbit. Faithfulness is not needed in (1) or (2).

## 2. Positive Isbell conclusion with a bounded-class Sylow subgroup

Suppose \(G\) is an arbitrary transitive permutation group of degree \(p^a b\), \(p\nmid b\), and its Sylow \(p\)-subgroup \(P\) has nilpotency class at most \(c\). The stabilizer \(P_\omega\) of any point has order at most the \(p\)-part of \(|G_\omega|\), namely \(|P|/p^a\). Thus all \(P\)-orbits have length at least \(p^a\), and at most \(b\) of them occur. Applying (2) inside \(P\) shows that a uniform element of \(P\) is a derangement with probability at least
\[
 1-b p^{-a/c}.
\tag{3}
\]
In particular \(p^a>b^c\) guarantees a derangement of \(p\)-power order. Bounded subnormal defect of the \(P\)-stabilizers suffices without assuming bounded class of \(P\). Also, a subgroup \(Q\le P\) of class at most \(c\) and index \(p^d\) gives the direct variant \(1-bp^d p^{-(a-d)/c}\) for uniform elements of \(Q\) when \(d\le a\), by the same orbit–stabilizer bounds. No primitivity, solubility of \(G\), or normality of \(P\) or \(Q\) is needed.

## 3. Sharpness of the single-orbit exponent at every fixed prime

For each fixed \(p,c\) and variable \(q=p^e\), take \(P=\operatorname{UT}_{c+1}(\mathbb F_q)\), the upper unitriangular group, acting on column vectors with last coordinate one. This is a faithful transitive action on \(n=q^c\) vectors because the last column provides all translations on the first \(c\) coordinates, and an affine map fixing all such vectors is the identity. The group has class \(c\): commutators push the nonzero superdiagonal depth additively, and the successive commutators of \(1+E_{i,i+1}\) yield \(1+E_{1,c+1}\).

Write a uniform matrix as \(x\mapsto Ux+v\) on \(\mathbb F_q^c\), with \(U\) uniform upper unitriangular and \(v\) independent uniform. For every \(U\), the image of \(U-I\) is contained in the last-coordinate-zero hyperplane, so having a fixed point requires \(v_c=0\). If all \(c-1\) first-superdiagonal entries of \(U\) are nonzero, the block on rows \(1,\ldots,c-1\), columns \(2,\ldots,c\) of \(U-I\) is triangular with nonzero diagonal. The image is then the entire hyperplane. Consequently, including the abelian case \(c=1\),
\[
 q^{-1}(1-q^{-1})^{c-1}
 \le \Pr\{\text{some fixed point}\}
 \le q^{-1},
\]
so the fraction is \(n^{-1/c}(1+o(1))\). This gives a direct sharpness example for the exponent and asymptotic unit coefficient in (1), for each fixed prime and every \(q=p^e\). Sharpness on a subsequence also follows from Spiga's normal-Sylow cyclic-cover examples cited below. The minimum subnormal defect for these stabilizers is exactly \(c\) for all sufficiently large \(q\), since a shorter chain would contradict (1). Single-orbit sharpness alone does not assert sharpness for the transitive Isbell threshold (3).

## 4. Exact literature scope

Isbell posed the \(p=2\) transitive question in 1960; Cameron–Frankl–Kantor formulated the general prime extension in 1989. [Harper, November 2026, §2.4, Conjecture 2.13](https://arxiv.org/pdf/2611.21894#page=23) states the exact question and reports it open; it records the primitive case (Halpenny) and small \(b\) cases (Bereczky). [Cameron's permutation-group Problem 1](https://webspace.maths.qmul.ac.uk/p.j.cameron/pgprob.html) asks the stronger multiple-orbit \(p\)-group question without a class bound. The unrestricted version of that stronger assertion is already false, by [Crestani–Spiga 2010](https://boa.unimib.it/handle/10281/22105) and [Spiga 2013 in characteristic three](https://research-repository.uwa.edu.au/en/publications/permutation-3-groups-with-no-fixed-point-free-elements/), as explicitly distinguished by Harper. No unrestricted positivity is asserted here. The closest exact antecedent is [Spiga's 2004 thesis, Chapter IV, §2, Propositions 26–27, pp. 91–92](https://symomega.files.wordpress.com/2010/02/pablosthesis.pdf#page=91): Proposition 26 already proves the abelian Sylow case, and Proposition 27 proves the same inequality \(p^a<b^c\) under absence of a derangement when the Sylow \(p\)-subgroup is **normal**. In Chapter IV, §1, Proposition 25 and Corollary 10 (pp. 89–90), Spiga's cyclic-cover examples also attain the sharp growth power for each fixed class \(c\), by setting \(k=c<n\) with sufficiently large prime \(n\ne p\). These examples imply sharpness of the single-orbit power along a subsequence, since their conjugate Sylow stabilizers have equal fixer density and their union covers the Sylow subgroup. The new scopes here are the uniform fixer bound for arbitrary subnormal defect and the nonnormal Sylow extension. The proof neither needs nor substitutes for earlier work on primitive groups or the [Ellis–Harper linear variant, Theorem 12](https://arxiv.org/pdf/2408.16064#page=4). We found no exact statement of the arbitrary-defect quantitative bound or of the nonnormal class-\(c\ge2\) extension in the bounded prior search.
