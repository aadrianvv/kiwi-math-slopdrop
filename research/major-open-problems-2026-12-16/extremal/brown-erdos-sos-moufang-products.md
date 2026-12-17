# Brown–Erdős–Sós beyond groups: Moufang loop tables

Research draft, 17 December 2026. Independent proof audit passed; final priority checking remains separate. A uniform theorem for genuinely nonassociative table classes. This does not resolve the general quasigroup or 3-uniform hypergraph conjecture.

A loop is a quasigroup with identity. Tables below have three independently named sorts (rows, columns, symbols). A choice of $k$ distinct cells uses $|A|+|B|+|P|$ vertices when its row, column and symbol sets are $A,B,P$. All results are therefore valid in the usual untagged convention whenever those $k$ cells correspond to distinct triples.

For an integer $c\ge0$, let $\mathcal M_0$ consist of finite groups and finite simple Moufang loops. Recursively let $\mathcal M_{c+1}$ consist of finite Moufang loops $Q$ such that $Q/\operatorname{Nuc}(Q)$ belongs to $\mathcal M_c$, where the nucleus is the set of elements associating in every position and is an associative normal subloop of a Moufang loop. Thus all centrally nilpotent Moufang loops of bounded class qualify after boundedly many steps: the center is in the nucleus and quotients cannot increase central nilpotence class; at each nonsingleton step quotienting by the nucleus reduces that bound at least as much as quotienting by the center.

**Theorem.** For every fixed $c$, $0<\delta\le1$ and integer $k\ge3$ there is $N(c,\delta,k)$ such that if $Q$ is any finite direct product of members of $\mathcal M_c$ with $|Q|\ge N(c,\delta,k)$, then every set of at least $\delta|Q|^2$ selected cells of its multiplication table contains $k$ distinct cells on at most
\[
                       \min\{k+3,\,8\sqrt{k}\}
\]
tagged vertices. The number of factors, their orders, characteristics, nilpotence types and simple types need not be uniform. The conclusion also holds for any isotopic quasigroup, since the three tagging sets are bijected separately. In particular it holds for every finite simple Moufang loop and their arbitrary finite products as well as products of arbitrary bounded-class centrally nilpotent Moufang loops. No claim concerns arbitrary nonsplit extensions by nonnuclear subloops or unbounded nuclear depth.

## 1. Two density transfers and the group input

We use Nenadov–Sudakov–Tyomkyn, [*Proof of the Brown–Erdős–Sós conjecture in groups*, Theorem 1.3](https://arxiv.org/abs/1902.07614), published Math. Proc. Cambridge Philos. Soc. **169** (2020), 323–333. The group theorem applies in the tagged convention: replace a group $G$ by $G\times C_3$, place rows over coordinate $1$, columns over $2$ and symbols over $0$, and keep only the original selected cells on those slices. The density is $\delta/9$, all unordered triples are distinct, and the three slices are disjoint. Thus the original theorem gives exactly the tagged bound quoted above. Their own coset-grid proof also explicitly counts the sum of the three set sizes.

**Nuclear grid.** If the nucleus $D=\operatorname{Nuc}(Q)$ has order at least the group threshold for density $\delta$, partition the table into blocks of the form $\ell D\times D r$. For all $a,b\in D$,
\[
                 (\ell a)(br)=((\ell a)b)r=(\ell(ab))r .
\]
Each equality uses one of the indicated factors in the nucleus, so neither ordinary associativity of the ambient loop nor independent-coset isotopy is being assumed. The bijections in the row, column and symbol sorts identify this block exactly with the table of the group $D$. Some block has selected density at least $\delta$.

**Small-fiber quotient.** Let $\pi:Q\to Q'$ be a surjective loop homomorphism, with all fibers of size $m$ (as for quotient by a normal subloop). Arbitrarily give the elements in each fiber labels $1,\ldots,m$. Partition the selected cells by the triple of labels of their row, column and symbol. One of the $m^3$ classes contains at least $\delta |Q|^2/m^3=(\delta/m)|Q'|^2$ cells. In that class each projected row, projected column and projected symbol lifts to a single actual element in its respective sort. In particular projection is injective on the cells of the class and preserves all repeated incidences within each sort. The projected selected cells form an honestly selected subset of the table of $Q'$, and a target configuration there lifts without increasing its number of vertices. Labels match only within each sort; no relation between the label chosen for a row and the label chosen for a column is required.

Consequently, a uniform result for $\mathcal M_c$ implies it for $\mathcal M_{c+1}$. Indeed set $B$ to be an integer group threshold at density $\delta$ and parameter $k$. If $|D|\ge B$, use the nuclear grid. Otherwise the quotient keeps density at least $\delta/B$ and has order at least $|Q|/B$, so it is large enough once $|Q|$ exceeds the corresponding threshold multiplied by $B$. Induction uses only a fixed number of steps. A finite simple group already falls under the group input.

## 2. Finite simple nonassociative factors

The classification of finite simple Moufang loops is due to [Liebeck, 1987](https://doi.org/10.1017/S0305004100067025): the nonassociative ones are the Paige loops $P(q)=\operatorname{PSOct}(\mathbb F_q)$. A Paige loop is isomorphic to all its loop isotopes; see [Hall, *Locally Finite Simple Moufang Loops*, Proposition 2.1](https://users.math.msu.edu/users/halljo/research/turkey.pdf). We use the latter only for Paige loops, not for arbitrary Moufang loops.

For any loop $Q$ isomorphic to all its loop isotopes, its autotopism group is transitive on the set of ordered row–column pairs. Here is the full argument. Given $(a,b)\in Q^2$, put
\[
                      x\circ y=(x/b)\cdot(a\backslash y)
\]
using right and left division in $Q$. This is a loop with identity $a b$. A loop isomorphism $\gamma:Q\to (Q,\circ)$ therefore sends $1$ to $a b$. Put $\alpha(x)=\gamma(x)/b$ and $\beta(y)=a\backslash\gamma(y)$. The triple is an autotopism, since $\alpha(x)\cdot\beta(y)=\gamma(xy)$. It sends $(1,1)$ to $(a,b)$ as claimed. Independent row and column actions here derive from isotopy-isomorphy, not merely from the simultaneous Moufang translations.

The Paige loop $P(q)$ contains a subgroup isomorphic to $(\mathbb F_q,+)$. In the norm-one split-octonion Zorn matrices, fix a nonzero vector $e\in\mathbb F_q^3$ and take
\[
                    \begin{pmatrix}1&te\\0&1\end{pmatrix},
                           \qquad t\in\mathbb F_q .
\]
Their norms are one and the product adds the parameters because the cross product of proportional vectors vanishes. Modulo the scalar center $\{\pm I\}$ these elements remain distinct: in odd characteristic none of their negatives has diagonal entries $1$, and in characteristic two the sign quotient is trivial. The field size $q$ tends to infinity as $|P(q)|$ does, for example $|P(q)|\le q^8$ from the matrix coordinates.

Let $D$ be this subgroup, and average the image of its row–column grid $D^2$ under a uniform random autotopism of $P(q)$. The image of each fixed cell is uniform on the entire loop table by transitivity, so the expected selected count in the image is at least $\delta|D|^2$. The image table remains an exact three-sorted isotope of the group table on $D$. Apply the group theorem there once $q$ is sufficiently large. This proves the base class $\mathcal M_0$, and §1 gives every factor class $\mathcal M_c$. More generally this averaging proof applies uniformly to any family of finite loops isomorphic to all their loop isotopes whose largest associative subloop size tends to infinity with their order.

## 3. Arbitrarily many factors

Let $B=B(c,\delta,k)$ be a factor threshold from §§1–2. If a factor $Q_i$ has order at least $B$, fix the row and column coordinates in the other factors so that the resulting $Q_i$ table has density at least $\delta$, by averaging. Their output coordinates are then fixed too. This gives the conclusion at once.

Otherwise, after deleting trivial factors all factor sizes lie in a fixed finite set $2,\ldots,B-1$. There are finitely many loop isomorphism types of those orders. When the total product order tends to infinity, some one type $L$ must occur arbitrarily often, uniformly in the product. Fix all rows and columns in the other factors as before. In $L^m$, regard a selected cell as a word of length $m$ over the alphabet $L\times L$, the two letters being row and column in that coordinate. Choose $d$ so that $2^d$ exceeds the group threshold at density one and parameter $k$. The multidimensional density Hales–Jewett theorem (as stated for example in Theorem 2.2 of the cited group paper) gives, for $m$ large enough, a $d$-dimensional combinatorial subspace contained in the selected words. In each nonempty variable block all coordinates use the same freely chosen pair $(a_i,b_i)$. A row depends only on the chosen $a_i$, a column only on the $b_i$, and their product symbol in every such block is the repeated $a_i b_i$. The fixed-coordinate products are fixed. Thus each of the three maps from $L^d$ is injective (each variable block is nonempty), and this subspace gives an exact tagged multiplication table of $L^d$ with every cell selected.

A nonidentity element of the Moufang loop $L$ generates an ordinary finite cyclic group, by power associativity. Take a subgroup $C_p$ in it for a prime $p$. Then the fully selected table of $L^d$ includes that of $C_p^d$, of order $p^d\ge2^d$. Apply the group theorem at density one. The Hales–Jewett thresholds can be maximized over the finitely many possible alphabet sizes, so this proves a uniform threshold for all products, not just for a product sequence with a fixed repeated type.

## Scope and prior

The general Brown–Erdős–Sós problem is from Brown, Erdős and Sós (1973); Solymosi's [finite-group (7,4) theorem](https://arxiv.org/abs/1309.0133) discusses the equivalent quasigroup formulation. The full finite-group result of Nenadov–Sudakov–Tyomkyn (and independently Long) is imported unchanged. The overlap in the associative case, and the fact the product argument uses the same standard density Hales–Jewett theorem as the group proof, are explicit. The new nonassociative content is three-sorted density transfer by Paige autotopisms, nuclear-quotient induction, and uniform arbitrary products of those factor families. Targeted searches for Brown–Erdős–Sós on Moufang, finite simple Paige, or nuclear/central-loop classes found the group theorem, but no exact nonassociative statement above; priority is provisional.

The exact remaining obstacle to extending this to all finite Moufang loops is not classification of finite simple loops: the unproved step would be a density-preserving passage for arbitrary large nonnuclear extension kernels (or a proof that sufficiently large suitable associative grids cover all relevant table sectors). Mere diassociativity, or existence of a single associative subgroup in a loop not isomorphic to all its isotopes, does not justify the independently translated coset grids used for groups.
