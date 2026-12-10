# The sender family of a lifted penultimate cell is Boolean

This proves the Boolean property used in the [penultimate theorem](../proofs/penultimate.md). The [specialization lemma](specialization.md) supplies the interior-cell description.

Fix a connected matroid M, proper receiving flat H with connected M/H of positive top coefficient, and the rank-preserving extension S of N=M|H by a mark p for the full-loss Higgs cut against B=E−H. Take any **interior zero-interface cell with nonzero top contribution** in the specialization subdivision of N^+, of form S|(G+p) ⊕ R where R is an exterior face of N/G. Call an exterior component of R positive if its size excess is positive. For a subset T of these components, write P_T for their union and L_T=H−P_T.

An appendable set T means that L_T is a flat, belongs to the receiver cut, its equality is active on the given cell, and N/L_T is exactly the direct sum of the selected exterior components, with their cell matroids. The empty set is appendable (L_empty=H). For nonempty T, these are exactly the decompositions of the given cell as a lift of a local zero-interface cell of (N|L_T)^+ in the same cut. Indeed the equality at L_T splits the relevant face of N/G into its restriction and contraction, and its restriction gives a face of (N|L_T)/G. Its strict exterior rank inequalities are inherited from the cell in N^+, so it is an interior local specialization cell. Conversely appendable lifts have these properties by construction. The participating group in M/L_T has the appended positive components and the outside component B; full loss against B shows they split off as separate factors.

**Lemma.** The appendable sets are exactly all subsets of one maximal set T_max.

**Downward closure.** Starting with appendable T, adjoin to L_T the components in T−U to obtain L_U for a subset U. A union of components of N/L_T is a flat, so L_U is a flat in N; it lies in the cut by upward closure. Its equality holds at the given face since the component ranks add, and the quotient by it has exactly the remaining components in U.

**Union closure.** Let T_1,T_2 be appendable, with flats L_1,L_2. The active-cut lattice property for an interior cell in the single-element specialization implies L_1,L_2 are a modular pair, with intersection J and union Q active flats in the cut. For completeness, with a_F=x(F+p)−r_N(F) and at a relative interior point of the ambient polytope, x_p<1 and each coordinate is positive. If J were not in the cut, the modular-cut axiom forces rank defect at least one, whereas the ambient rank inequality gives $`a_J \le x_p < 1`$ (note the common maximum is nonnegative because the full active label has score $`0`$). The equality $`a_{L_1}+a_{L_2}=a_J+a_{L_1\cup L_2}-\text{rank\_defect}`$ would contradict the common maximum; closure of the union can only increase the affine score. If J is in the cut, that equality forces defect zero and both new labels active, and positivity of coordinates makes the union itself a flat. (Use the equality also when one label is H.)

Work now in N/J. Let X=L_1−J, Y=L_2−J, Z=H−Q. Modularity gives r(X∪Y)=r(X)+r(Y). By the same modularity, the restriction to X is unchanged after contracting Y, and vice versa. Hence X and Y carry their specified component matroids, since these are already the components assigned by the two sender quotients. The matroid on Z after contracting X or Y is the same direct sum of selected common components, say of rank z, and remains so after contracting X∪Y: the two known sender quotients split Z from the other components. Consequently in N/J,

```math
r(X\cup Z)=r(X)+z,\qquad r(Y\cup Z)=r(Y)+z,\qquad r(X\cup Y\cup Z)=r(X)+r(Y)+z.
```

Submodularity gives $`r(Z)\le z`$, and contraction gives $`r(Z)\ge z`$, hence $`r(Z)=z`$. (Throughout, keep explicit component signs on signed path inputs rather than dropping them silently.) Thus the restriction to Z is already the prescribed matroid on Z (a strong quotient of equal rank is an identity), and all three parts split by rank additivity. Consequently J=L_(T1∪T2) is appendable. Finite downward and union closure prove the lemma.
