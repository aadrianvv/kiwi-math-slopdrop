# The five-pair inequality goes beyond the Kinser family

The [subspace bound](LINEAR.md) at $r=5$ is not a consequence of the polymatroid axioms together with **all** [Kinser inequalities, Theorem 1](https://arxiv.org/abs/0905.1519) applied to unions of the ten variables, of arbitrary arity and allowing repetitions. This includes the Ingleton inequalities. Here we consider only these substitutions. We do not exclude proofs using auxiliary variables such as intersections, or deductions from other known families of rank inequalities.

Use the same rank construction as in the final section of the linear note, replacing 22 by 26 and using this deficiency table.
$$
 d=\begin{pmatrix}
 26&13&4&1&0&0\\
 13&8&3&1&0&0\\
 4&3&2&1&0&0\\
 1&1&1&0&0&0\\
 0&0&0&0&0&0\\
 0&0&0&0&0&0
 \end{pmatrix}.
$$
Thus any set containing a pair $X_i,Y_i$ has rank 26. Otherwise subtract the entry for its numbers of first and second variables from 26. All singleton ranks are 13 and each aligned pair has full rank. The sum of the cross mutual informations is $20\cdot8=160$, violating the proposed bound $6\cdot26=156$ for realizable ranks.

Here are the details of an exhaustive integer verification that this rank function is a polymatroid satisfying all the indicated inequalities. The accompanying [kincheck.py](kincheck.py) is part of this finite proof and requires Python and NumPy. It first verifies the elementary monotonicity and submodularity conditions on all $2^{10}$ sets. To check unbounded arities, write $I(A;B\mid C)=h(AC)+h(BC)-h(C)-h(ABC)$, with juxtaposition denoting union. Let $A,B$ be the first two arguments of a Kinser inequality of arity $n\ge4$ and let $T_3,\ldots,T_n$ be its remaining arguments. Expanding his (2), its right side minus its left side equals
$$
 I(A;B)-I(B;T_3)+I(T_3;T_n\mid A)
 +\sum_{i=4}^n I(B;T_{i-1}\mid T_i).
$$
For each fixed $B$ form the complete directed graph of subsets with arc weight $I(B;T\mid U)$ from $T$ to $U$. These weights are nonnegative, with zero loops. Thus over all arities and intermediate arguments, the last sum is minimized by the shortest path distance from $T_3$ to $T_n$. The script computes these distances by Floyd–Warshall and tests the resulting slack for every $A,T_3,T_n$. Every subset of rank 26 can be replaced by the full set in all expressions. For $B$ of smaller rank it suffices to test one representative per unordered pair of counts by symmetry under simultaneous permutations of the five indices and interchange of the two sides. There are ten cases including the full set. All ten minimum slacks equal zero. All computations use signed 64-bit integers, with every rank at most 26 and every distance bounded by its direct arc weight.
