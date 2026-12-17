# Exactly five reducts of the generic twisted poset

**Theorem.** Let \(R=P(3)\) be the generic twisted poset in Cherlin's list of homogeneous oriented graphs. It has exactly five parameter-free first-order reducts up to interdefinability on its own domain. In closed-overgroup notation they are
\[
 \Gamma=\operatorname{Aut}(R),\quad
 \Gamma^\pm,\quad
 T=\operatorname{Aut}(\delta R),\quad
 T^\pm,\quad \operatorname{Sym}(X).
\]
Here \(R\) will denote the signed arrow function; superscript \(\pm\) allows a simultaneous reversal of all its values, or of all the ternary values in the case of \(T\). In particular, this is a different five-group list from the one for the ordinary generic poset.

This is a research proof, not a peer-review or priority certification. Together with the [separate catalogue argument](thomas-oriented-catalogue.md) it gives the Thomas finiteness assertion for countable homogeneous **oriented** graphs, not graphs allowing two-cycles or unrestricted homogeneous structures. We use the ordinary generic-poset reduct and endomorphism classifications, and adapt the uniform-poset lifting argument for a transitive free expansion. Here one cannot simply assume singleton colors can be varied freely through an anchored match. The color compression and Latin-table arguments, and the obstruction in §3, address that issue.

## 1. Coordinates and preliminaries

All arithmetic on arrow values is in \(\mathbb F_3=\{0,1,-1\}\) unless specified otherwise. If \(d\) is a strict poset, write \(d_{xy}=1,-1,0\) according as \(x<y,\ y<x,\ x\perp y\) on distinct points. For a vertex function \(c\) put \((\partial c)_{xy}=c_x-c_y\). For any skew function \(R\), put
\[
 (\delta R)_{xyz}=R_{xy}+R_{yz}+R_{zx}.
\]

Take the countable generic poset with three independent dense colors \(c_x\in\mathbb F_3\) (the limit of all finite colored posets). The signed arrows of the twisted poset are
\[
 R=d+\partial c .
\]
This is exactly [Pawliuk–Sokić, §3.3](https://arxiv.org/pdf/1712.09461#page=19): a positive value is an arrow from the first point to the second. We use homogeneity of \(P(3)\), as stated there. A **chart** of a finite \(R\)-diagram is any such presentation \(d,c\). Every chart is realized in the colored limit. Consequently a prescribed \(R\)-extension of a diagram can be realized over *any given chart* of that diagram, by homogeneity of the twisted structure; the additional points then acquire some colors and poset relations. A global shift of the colors does not change \(R\).

We record two elementary facts.
* At a point \(z\), the untwisted order on the other points
\[
 d^z_{xy}=R_{xy}-R_{xz}+R_{yz}=(\delta R)_{xyz}
\]
is a poset. Indeed cancel the colors and rotate the order by the partition into strict predecessors, incomparables and strict successors of \(z\). In the notation of [Pach–Pinsker–Pluhár–Pongrácz–Szabó, Definition 29](https://arxiv.org/pdf/1111.7109#page=15) this is a rotation: it leaves each part unchanged, puts all successors below all predecessors and interchanges comparison and incomparability across each neighboring pair of parts, reversing the available comparison. Alternatively perform the two filter turns described next. The converse is immediate: if the displayed \(d^z\) is a poset, take \(z\) isolated in that order, give it color zero and use colors \(R_{xz}\) elsewhere. In particular every signed triple is legal.
* For a filter (upward closed set) \(U\), \(d+\partial 1_U\) is again a poset: between the lower and upper sets, an old comparison becomes incomparable and an old incomparable pair becomes ordered with the upper-set point below. Transitivity across the cut follows from the ideal/filter property. In the preceding bullet one may turn the successors of \(z\), then the union of the incomparables and successors, with \(z\) omitted throughout. The chart change \(d\mapsto d+\partial 1_U,\ c\mapsto c-1_U\) preserves the signed diagram.

On \(X\) the underlying uncolored \(d\) is the generic poset and \(\delta R=\delta d\). By [Pach et al., Theorems 1–2 and Lemma 31](https://arxiv.org/abs/1111.7109), \(T\) is their Turn and \(T^\pm\) their Max. Indeed \(\delta d\) reads precisely the three cyclic triple types: zero on an antichain or a fork, positive on an increasing chain or one isolated positive comparison in cyclic order, negative on the reversals. Thus every proper closed overgroup of the ordinary poset automorphism group preserves \(\delta d\) up to a single global sign. A finite effect of such a group has the form
\[
 d'_{xy}=\varepsilon d_{xy}+t_x-t_y,\qquad \varepsilon\in\{1,-1\},                         \tag{1}
\]
since a skew difference with zero cyclic sums is a gradient, by fixing one point.

Let \(G\ge\Gamma\) be closed. Write \(\sim\) on labeled signed diagrams for equivalence of their injective enumerations under \(G\), well-defined by homogeneity. This commutes with simultaneous relabeling and restriction. It has two-way extension: an equivalent pair can be extended along any prescribed extension on either side by applying a witnessing permutation or its inverse. Diagrams through all sizes determine the closed group. When referring to pure posets, we take \(R=d\), i.e. a constant-color chart.

### Ramsey convention

We use arbitrary auxiliary linear extensions \(\prec\) of the input poset. Finite linearly extended posets are Ramsey ([Pach et al., §4](https://arxiv.org/pdf/1111.7109#page=6)); adding finitely many free unary colors preserves this. For example blow up each vertex of an uncolored witness into an antichain of all the colors in a fixed order, using the old comparisons between blocks. Each uncolored test embedding selects the prescribed colors at its images. Homogenize these selections and then choose the target colors. Joint embeddings and amalgams of linearly extended colored posets are obtained by transitive closure over the overlap and any compatible interleaving of linear extensions. An order path through the opposite side between points of one side can be replaced by an old comparison on the overlap.

We will use coherent maps on finite tests with fixed anchors \(A\). Given a prescribed match of the signed anchor diagrams, fix the entire colored, linearly extended input on \(A\). On each finite input over it one can choose an equivalent output extending the prescribed match, with choices commuting with restrictions retaining \(A\). Here and below coherence means after identifying copies by their input coordinates, not choosing a single prescribed permutation on the infinite limit. To see the claim first jointly embed any finite list of tests over the anchors. Take a simultaneous ordinary Ramsey witness homogenizing their types including the positions of all anchors, with this joint embedding as target. At each copy of \(A\) in the witness choose one output on the entire witness extending the match there; color each test embedding by the corresponding output restricted to the test, using its specified anchor positions. Include the required restrictions as tests. On the common target the colors are homogeneous for each marked type, so the resulting assignments obtained over its common anchor copy commute with restrictions. Compactness of the product of finite output choices gives all tests. Using separate colorings for distinct choices of anchor positions is harmless. The same argument works if the allowed outputs have extra restrictions, provided whole-witness outputs always exist over the specified anchors. In the unanchored case it suffices to homogenize the output labels on singletons and pairs whenever these determine the diagrams.

## 2. Compression to pure posets

A **passive table** is a rule on all colored, linearly extended posets producing equivalent signed diagrams, specified for \(x\prec y\) by
\[
 R'_{xy}=F_{ij}(p),\qquad i=c_x,\quad j=c_y,\quad p=d_{xy}\in\{0,1\}.                     \tag{2}
\]
For example, in a coherent anchored map take any one positional profile over the anchors: its prescribed predecessors, successors and linear-extension gap, with no restriction on its color. Replacing a representative by an arbitrary colored, linearly extended block with the same external relations shows that this profile contains all tests; restrictions give (2).

Insert an extra dummy of color \(t\), incomparable to the whole test and last in \(\prec\). Untwisting the output by this dummy represents the output on the original test with colors \(i\mapsto F_{it}(0)\) and poset \(R'-\partial(F_{\cdot t}(0))\). Placing it first instead gives colors \(i\mapsto-F_{ti}(0)\). Equivalence on the test holds by restriction. If a column or row of \(F(0)\) is noninjective, this gives a rule taking at most two passes to replace every diagram by an equivalent pure poset. Indeed one pass uses at most two colors, and by a global shift these can be put on a colliding pair for the next pass. Translations of three colors act transitively on unordered pairs. A fresh linear extension may be chosen at each pass.

We prove that **if every signed diagram is equivalent to some pure poset, then \(G=\operatorname{Sym}(X)\) or \(G\le T^\pm\)**. In fact the apparent alternative ternary invariant of this compression is impossible.

By the unanchored Ramsey convention take a natural choice \(C(d,c,\prec)\) of equivalent pure posets, given on pairs by a table as in (2). For any one color \(i\), its effect is identity, reversal, antichain or a total chain in one of the two directions of \(\prec\). Indeed if incomparables give a strict direction then on three ordered vertices with only the extreme pair comparable, transitivity forces that same direction on comparisons. In a chain or antichain case every pure poset becomes equivalent to the antichain, by using the same auxiliary order for the two inputs. The hypothesis then gives the full symmetric group. Assume from now on that \(G\) is proper; on color \(i\) the pure-poset action of \(C\) has sign \(s_i\in\{1,-1\}\).

The restriction of \(\sim\) to pure posets has extension. Given pure \(D\sim D'\) and a pure extension of \(D\), extend first as signed diagrams. Chart the resulting extension on the output side with constant color \(i\) on \(D'\), as allowed by §1. Apply \(C\); the result restricts to \(s_iD'\). When \(s_i=-1\), negate the whole output, allowed because then every pure poset is equivalent to its reverse. This proves extension, and the inverse direction is the same. Hence the restricted relation is the orbit system of a closed overgroup \(H\) of the automorphism group of the ordinary generic poset. Indeed take all permutations respecting the equivalences on every tuple; each equivalent tuple pair extends to such a permutation by back-and-forth, using extension and the poset's homogeneous one-point property. If \(H\) were the full symmetric group then so would \(G\) be; therefore \(H\le\mathrm{Max}\).

The signs \(s_i\) coincide. Test three disjoint three-chains, one per color, and shift every color by 1. The input signed diagram is unchanged, so the two pure outputs are \(H\)-equivalent. Their cyclic sums agree up to a common sign. On each chain this sign is \(s_{i+1}/s_i\); the three ratios multiply to 1 and hence all equal 1. Negate \(C\) if necessary, so all signs are positive.

We now have a well-defined natural alternating triple value
\[
 q(R)=\delta C(d,c,\prec).
\]
Indeed two charts and linear extensions of the same signed diagram give \(H\)-equivalent pure outputs, hence the same cyclic sums up to sign. To fix the sign, enlarge the two tests by replacing the same one vertex by a chain of three copies, keeping one as the original vertex and using its color, external relations and a consecutive auxiliary block in each chart. Both enlarged signed inputs are the same, and both outputs give positive cyclic sum on the new chain, fixing the sign. By restriction \(q\) is independent of every choice and commutes with all relabelings. For equivalent signed tuples \(q\) agrees up to a single common sign. It equals \(\delta R\) on pure posets.

## 3. The four-point obstruction

Write \(t\) for the **integer** sum of the three signed arrow values taken cyclically. The triple is a pure poset exactly when \(|t|\le1\); the other patterns are directed paths and cyclic triangles, up to labeling. Thus \(q\) is \(t\) modulo three for \(|t|\le1\), is \(t+\alpha\) for \(t=2\), \(t+\beta\) for \(t=3\), and changes sign under reversal of the tuple.

On vertices \(0,1,2,3\) use the pair order \(01,02,03,12,13,23\). The signed diagram
\[
 (0,1,-1,0,1,1)
\]
is legal: untwisting at 3 gives the order \((-1,0,0)\) in pair order \(01,02,12\). The sums \(t\) on \(012,013,123,023\) are respectively \(-1,2,0,3\). Since \(q\) is a cyclic coboundary,
\(q_{012}=q_{013}+q_{123}-q_{023}\), hence \(\alpha=\beta\). The choice \(\alpha=-1\) would give \(q_{013},q_{023},q_{123}=1,-1,0\), not a poset on \(0,1,2\), impossible by untwisting \(C\) at 3.

Suppose \(\alpha=1\). Consider
\[
 R_0=(-1,-1,0,0,1,-1).
\]
Its untwisting at 3 is \((0,1,1)\), so it too is legal. Its four \(q\)-values vanish. There is **no** further vertex \(z\) giving the six \(q_{ijz}\), in the above pair order, as
\[
 s=(1,0,1,-1,0,1).
\]
Indeed put \(y_i=R_{iz}\) as integers. Then \(q_{01z}=1\) requires \(-1+y_1-y_0=1\), since the only integer totals giving \(+1\) are \(1,3\). So \(y_1=1,\ y_0=-1\). The values \(q_{03z}=1,\ q_{12z}=-1\) force \(y_3=y_2=0\), contradicting \(q_{23z}=1\).

On the other hand, enlarge \(R_0\) by a monochromatic three-chain in a chart, disjoint from the other vertices, and apply \(C\) to this test. On the appended chain \(q\) and the cyclic sums of the output are positive. On the first four vertices the pure output \(D\) has \(\delta D=0\). Consequently \(D_{ij}=\ell_j-\ell_i\) with \(\ell_i\in\{0,1\}\): its order is an antichain or two complete layers, since a gradient poset cannot use all three phase values (they would induce a cyclic triangle). Write \(s_{ij}=u_j-u_i\) for \(u=(0,1,0,1)\). Extend \(D\) by \(z\) with \(D_{iz}=u_i-\ell_i\). This is a poset, since the predecessors of \(z\) are lower-layer points and its successors upper-layer points. It gives the required cyclic sums \(s_{ij}\). Amalgamate with the rest of the pure output over the four points. By two-way extension pull this pure extension back to the enlarged signed input; the appended chain fixes the common comparison sign as positive. This would give the impossible \(q\)-extension of \(R_0\).

Thus \(\alpha=\beta=0\). Then \(q=\delta R\), so every \(G\)-match respects \(\delta R\) up to simultaneous sign. On the infinite set the sign is fixed for any given permutation by one triple of nonzero sum, by adjoining it to each test. This proves the assertion in §2.

## 4. Latin tables

For the rest of the proof leading to \(G\le T^\pm\) suppose \(G\) proper and not every signed diagram is equivalent to a pure poset. For every passive table (2) Section 2 implies that \(F(0)\) is a Latin square, thus
\[
 F_{ij}(0)=a i+bj+c,\qquad a,b\in\{1,-1\}.
\]
Indeed after normalizing its first row and column, the \(3\times3\) Latin square is unique; all permutations of the three symbols are affine. Untwist the output by a last incomparable dummy of fixed color \(t\), as in §2. The resulting order table \(E\) satisfies \(E_{ij}(0)=(a+b)j+c\). If this is nonzero for some \(j\), then \(E_{ij}(1)=E_{ij}(0)\) for every \(i\): use an increasing auxiliary triple of colors \(i,j,j\) whose only comparison is from first to last. The two consecutive output comparisons force the extreme one. Hence \(F_{ij}(1)=F_{ij}(0)\) for every \(i\) at this \(j\). Any one cover comparison of an input chart could then be deleted without changing equivalence: shift colors so its upper endpoint has color \(j\), and use a common linear extension for before and after the deletion. Both tables give identical outputs. Repeated deletion reduces to an antichain chart. On such a chart, turn any filter (any subset) and then delete all comparisons again. This subtracts 1 from an arbitrary subset of colors. All tuples thus reach the zero diagram, contrary to properness.

Consequently \(b=-a,\ c=0\), and
\[
 F_{ij}(0)=a(i-j),\qquad F_{ij}(1)=a(i-j)+B_{ij}.
\]
Here \(E(0)=0,\ E(1)=B\). All nonzero entries of a given row of \(B\) have a common sign: opposite signs would map a pair of incomparable successors of one point to comparable ones by transitivity. Dually this holds for columns. Also \(B_{ij}=B_{jk}=s\ne0\) implies \(B_{ik}=s\) by using a chain.

Call a gap \(r\in\mathbb F_3\) surviving if there exist a chart and a cover \(x<y\), \(c_x-c_y=r\), for which deleting just this comparison makes an inequivalent signed diagram. Some gap survives, by the preceding antichain argument. We have two rules:
1. If \(r\) survives then so does \(-r-1\). In both witness charts turn the filter \(\uparrow y\), which is the same in both. The old comparison and incomparability become, respectively, incomparability and \(y<x\). The color gap in the new oriented comparison is \(-r-1\). It is a cover because deleting it leaves a poset.
2. If \(r\) survives then for **every** \(i-j=r\) we have \(B_{ij}\ne0\) and \(a B_{ij}r\) survives. Shift colors to realize \(i,j\) in the witness, use the same auxiliary extension for both charts, and apply the table. The output charts with colors \(a c\) differ only in that one order comparison. They must be inequivalent. Its oriented gap is \(a B_{ij}r\).

If 0 or \(-1\) survives then both do. All entries on those two cyclic diagonals are nonzero, and the row and column signs propagate around their connected incidence cycle. Chains supply every remaining entry with the same sign. Otherwise 1 is the only surviving gap, so \(B_{i,i-1}=a\) for all \(i\). Again chains force all entries with that same sign. We have obtained
\[
                 F_{ij}(p)=s p+a(i-j),\qquad s\in\{1,-1\}.                    \tag{3}
\]

If \(s=-a\), apply the table to two charts of the same input related by the turn of a filter \(U\). The outputs are
\(s d+\partial(ac)\) and \(s d+\partial(ac)+(s-a)\partial 1_U\). They are equivalent. Here \(s-a\ne0\), and \(ac\) is arbitrary. Thus on every fixed order \(s d\) one may add arbitrary multiples of each such filter indicator to the colors without affecting equivalence. If \(s=-1\) these are ideals in the displayed order, which works just as well. Differences of nested filters (or ideals) isolate each singleton. Every diagram becomes equivalent to a pure poset, excluded. Therefore **every passive table is either \(R\) or \(-R\)** on its entire domain.

## 5. From individual profiles to arbitrary matches

### 5.1. Uniform changes of order

On a copy \(P\) of the ordinary generic poset consider the injections \(f:P\to P\) satisfying the following uniformity condition: for every finite \(S\subset P\) and every coloring \(c\) of \(S\), some \(c'\) gives
\[
 d|_S+\partial c\ \sim\ (f^*d)|_S+\partial c'.
\]
These form a closed transformation monoid \(\mathcal U\) containing \(\operatorname{Aut}(P)\): in composing two changes use the first output colors as the second input colors. It is the endomorphism monoid of a reduct of \(P\), by taking as relations all forward orbits \(\mathcal U a\) of finite tuples. They are invariant under \(\operatorname{Aut}(P)\), hence definable, and preserving them means agreeing with a member of the monoid on every finite tuple.

By [Kompatscher–Pham, Proposition 21](https://arxiv.org/pdf/1603.00082#page=10), either this monoid contains a constant or maps to a chain or antichain, or it is the closure in \(P^P\) of one of the ordinary groups contained in Max. The full symmetric group in their list belongs to the collapse alternatives here: its transformation closure contains every injection, in particular both kinds of collapse. For a finite-signature reading, include disequality and apply the proposition to increasing finite lists of the displayed relations. If chain or antichain injections occur cofinally, diagonalize their induced orders on each finite set and realize the limiting order in \(P\); the resulting injection lies in every preceding monoid by homogeneity, postcomposition by automorphisms and closure. Otherwise the decreasing sequence of monoids is eventually in a finite list and stabilizes. Constants are impossible.

A collapse to a chain would give equivalent outputs with chain charts on all colored posets simultaneously in the Ramsey convention: embed each finite witness poset into \(P\) and use uniformity. Homogenizing the output signed pairs yields a passive table always having chain charts, because each test output is obtained by restriction from such a witness. But both tables in §4 preserve \(\delta R\) up to sign, and an antichain triple has zero sum while a chain triple has nonzero sum. The antichain collapse is excluded the same way. Hence every finite uniform order effect comes from Max, in particular satisfying (1).

### 5.2. Exterior comparison independence

Fix any anchored match \(A\sim A'\), any colored input chart and linear extension on \(A\), and a coherent anchored map from §1. Realize the anchored input order in a countable generic linearly extended poset, with exterior \(V\) the complement of the finite anchor set. The underlying posets on \(V\) and on \(V\cup\{a\}\) for any one \(a\in A\) are generic. Indeed one-point poset extensions admit compatible linear extensions and the new point has arbitrarily many copies. Any finite joint input can also be enriched by a comparable twin of an exterior point, immediately before or after it, copying all exterior comparisons; this is just replacing one point by a chain of length two.

In each finite input insert a last dummy \(z\) incomparable to everything and of fixed color. On the other vertices untwist the chosen signed output by its value at \(z\), obtaining a poset \(Q\); its choices agree on restriction retaining the anchors by coherence. For a fixed exterior positional profile \(p\) over \(A\), the passive signed output on its vertices is \(\varepsilon_p R\) by §4, using coherence to omit the dummy. The comparison to the dummy depends only on the profile and the color. Thus within that profile
\[
 Q_{xy}=\varepsilon_p d_{xy}+v(c_x)-v(c_y)
\]
for a fixed function \(v\). This must be a poset on every colored block. Hence \(v\) is constant: on an increasing three-chain of colors \(i,j,i\) any nonzero \(v(i)-v(j)\) gives consecutive values zero and \(-\varepsilon_p\) in some order but extreme value \(\varepsilon_p\), impossible.

It follows that all comparisons in \(Q\) are independent of exterior colors. For exterior \(x\) and any other \(y\), insert a comparable twin \(x'\) of \(x\) of a fixed color. The value \(Q_{x'y}\) is independent of \(c_x\) and the side on which the twin was inserted, by the restriction omitting \(x\). The comparison of \(x,x'\) can be made strict in either direction by the within-profile rule. Consequently \(Q_{xy}=Q_{x'y}\): if the latter is strict choose the side forcing it by transitivity, and if incomparable use both sides to rule out either strict direction. Repeat for \(y\) when exterior as well. Anchor-anchor comparisons already have the required independence by restriction.

On \(V\), and also on each \(V\cup\{a\}\), this \(Q\) is a uniform order effect. Indeed the countable output order embeds in the generic poset. On any finite subset all input colors may be prescribed, shifting them together if needed to give the single retained anchor its fixed color. Add the remaining anchors, apply the coherent map with the dummy, and restrict. The output has precisely the order \(Q\) in its chart by the independence just proved. We never varied two assigned anchor colors independently.

### 5.3. Probe correction

Choose a finite \(S\subset V\) with an increasing three-chain, a predecessor and a successor of each anchor, an intermediate point for each comparable anchor pair, and for each incomparable pair \(a,b\) a predecessor of \(a\) incomparable with \(b\) and a predecessor of \(b\) incomparable with \(a\). These probes exist by the ordinary generic extension property.

On \(S\) use the inverse of a Max effect realizing \(Q|_S\), to restore the initial order there. More explicitly, choose \(w\in\mathrm{Max}\) realizing \(Q|_S\) as the induced order on the images of the given labeled \(S\); realize all of \(Q|_{S\cup A}\) extending those images by homogeneity, then apply \(w^{-1}\). This is only an order calculation, not a purported \(G\)-move. On each \(S\cup\{a\}\) the corrected order is still a Max effect by §5.2, homogeneity and composition. It agrees with the input on \(S\), so its sign in (1) is positive by the three-chain there, and on all pairs from \(a\) to \(S\) the difference from \(d\) is a single constant. This constant must be zero: the comparisons from \(a\) to its predecessor and successor are \((-1,1)\); adding \(1\) or \(-1\) gives \((0,-1)\) or \((1,0)\), violating transitivity with the unchanged order of the probes.

The probes now force the correct order on every anchor pair, by transitivity for comparable pairs and by the two predecessor tests for incomparables. Thus \(Q|_A\) is a Max effect on the input order. Its cyclic sums are exactly those of \(A'\), since the dummy normalization adds only a gradient. We conclude that every match respects \(\delta R\) up to sign, globally fixed for each permutation as in §3. Together with the compression case this proves that **every proper \(G\) lies in \(T^\pm\)**.

## 6. The interval inside \(T\)

We need the following elementary colored-poset fact. Let a closed permutation group \(K\) on a countable generic poset with a finite free palette contain all color-preserving poset automorphisms and preserve the underlying order. Then either \(K\) is the full uncolored order group, or there is a partition of the palette into at least two cells such that each \(K\)-permutation permutes the corresponding vertex sets.

Here are details. In tuple equivalence at fixed order consider all color functions that can be simultaneously applied to arbitrary finite tests while retaining equivalence. They form a finite monoid. Take an idempotent \(P\) of minimum image size, by taking a power of a minimum-rank function, and write \(U\) for its image. On inputs colored in \(U\) all such allowable global maps \(U\to U\) are permutations, since precomposing with \(P\) would otherwise reduce the rank. They form a group \(L\). The original equivalence is recovered by applying \(P\) to both inputs separately, and for \(U\)-colored tests extension still works by applying \(P\) to the extended output. On \(U\), identify colors \(i,j\) when the substitution \(i\mapsto j\) at just one designated vertex is possible in every finite context. This is an equivalence relation, invariant under \(L\) by applying a global permutation and its inverse.

For any anchored match on \(U\)-colored inputs with unchanged order, obtain a coherent extension as in §1, preserving that order with outputs colored in \(U\). At each passive positional profile \(p\) let \(f_p\) be its map on colors. It lies in \(L\): a block in one profile supports any test. All \(f_p\) induce the same permutation on the cells just defined. To see this, write a profile as \((D_p,U_p,g_p)\), the anchors below and above the new point and its linear-extension gap. Connect profiles by deleting the entire lower set, deleting the entire upper set, or changing the gap when both are empty, and by the reverse operations. This is a connected graph of legal profiles. For adjacent profiles ordered as \(q,p\) with
\[
 D_q\subseteq D_p,\qquad U_p\subseteq U_q,\qquad g_q\le g_p,
\]
we have \(U_q\cap D_p=\varnothing\). Any ideal/filter cut of any finite poset may assign \(q\) to the ideal and \(p\) to the filter: comparisons across the cut respect the inclusions, and no comparison is forced between them through an anchor. Place the ideal first if the gaps agree. Thus by restriction to the passive vertices, \(f_q^{-1}f_p\) is allowable on any filter alone. Its inverse is allowable there too by finite order. Using \(\uparrow x\) and \(\uparrow x\setminus\{x\}\) isolates a singleton, proving the assertion along every edge.

For completeness the anchor colors themselves obey this common cell permutation. In any extension over the anchors, regard the whole test instead as passive relative to a fresh copy of the input anchors, each original anchor an incomparable twin of the corresponding fresh one, in a fixed consecutive gap immediately before it. This simultaneous duplication is a legal linearly extended poset. The ordinary passive points retain their previous profiles, and the original anchors now have fixed twin profiles. Restricting the coherent output to this passive copy shows that the corresponding product of profile permutations is allowable on this whole test for **every** assignment of its colors. Therefore its inverse is allowable. Apply it to the original coherent output: all previously passive colors are restored, and each anchor's new color is its prescribed output color acted on by the inverse of its twin permutation. For a particular anchor this corrected color is equivalent to its input color by a one-point substitution in every context: amalgamate that context with the original anchors over just that point, use the preceding operation and restrict back. Thus the original anchor match induces the common permutation on cells.

Pull these cells back to the full palette under \(P\). If there is only one cell then all color assignments at fixed order are equivalent by independent substitutions, so \(K\) is the uncolored order group by closedness. Otherwise the partition is as asserted, since on any finite set the induced cell map is a permutation from a fixed finite list; hence this holds simultaneously on all vertices.

Now take \(\Gamma\le G\le T\). Fix \(z\). On the other vertices use the order \(d^z\) and colors \(R_{xz}\). This is a generic three-colored poset: by the converse construction in §1 every finite such diagram is possible over \(z\), and its one-point extensions hold over any realization by homogeneity. The point stabilizer \(\Gamma_z\) is its full colored order group, and \(T_z\) is its full uncolored order group, since cyclic sums on triples containing \(z\) determine all of them by the coboundary identity. If \(G_z=T_z\), transitivity of \(\Gamma\) gives \(G=T\).

Otherwise the preceding fact supplies two or three cells of \(\{0,1,-1\}\). The same partition works at every \(z\) by transitivity of \(\Gamma\). For any \(g\in G\) write \(R'_{xy}=R_{gx,gy}\); by postcomposing with a member of \(\Gamma\) sending \(gz\) back to \(z\), the cells at \(z\) are permuted uniformly.

* With three cells, \(R'_{xz}=a_z R_{xz}+b_z\), where \(a_z=\pm1\). On every nonedge \(b_z=-b_x\) by skew symmetry. Every point belongs to an independent triple, so \(b_z=0\). On arrows \(a_z=a_x\); the arrow graph is even strongly connected because every signed triple is legal. The common sign is positive since \(G\le T\) and some triple has nonzero sum.
* With two cells, write \(\alpha\) for the singleton color. The indicator of \(R_{xz}=\alpha\) flips by one bit \(b_z\) independent of \(x\). For \(\alpha=0\) the bits agree on every pair. A global flip would send an independent four-set to a tournament with every triple cyclic, since the sums must be zero. This is impossible: at some vertex two incident arrows have the same direction relative to it, giving a transitive triple. For \(\alpha=1\), on an arrow \(x\to z\) we must have \(b_x\le b_z\), else both output directions are arrows. Strong connectivity makes the bits constant, and a global flip would create both arrows on a nonedge. The same result follows for \(\alpha=-1\) by reversal. Thus in all cases the singleton indicator is unchanged.
  
  For nonzero \(\alpha\) this already preserves \(R\). For \(\alpha=0\) it preserves nonedges; every arrow lies in a triple with just this single arrow, so the unchanged cyclic sum on that triple forces its direction as well.

Therefore \(G=\Gamma\) or \(G=T\) in this interval.

## 7. Conclusion

In \(T^\pm\) the subgroup \(T\) is normal of index two. For a proper closed overgroup \(G\) of \(\Gamma\), the intersection \(G\cap T\) is either \(T\), giving \(T\) or \(T^\pm\), or \(\Gamma\), in which case \(G\) normalizes \(\Gamma\). A normalizer permutes the three off-diagonal ordered pair orbits, fixing the sole self-converse one, the nonedges. It thus preserves \(R\) or reverses it globally, giving just \(\Gamma\) or \(\Gamma^\pm\).

These four groups and the full symmetric group are distinct. Global reversal exists by the isomorphism of the generic colored order with its dual having colors negated. It reverses a nonzero cyclic sum. The pure order group inside \(T\) can change a pair's signed value by moving it to a pair with the same order and different colors, even changing a nonedge to an arrow. Finally \(T^\pm\) cannot send a zero-sum triple to one of nonzero sum. All groups are closed; a simultaneous sign is a finite union of closed conditions. The standard closed-group correspondence for countable homogeneous structures in a finite relational language gives the stated reduct count.
