# Cameron’s sharp height-growth inequality for level-uniform rooted trees

**Source and scope.** [Peter Cameron’s Problem 2](https://cameroncounts.github.io/web/QM/oldprob.html) asks about \(f(k,n)\), the number of isomorphism types of rooted trees with \(n\) leaves all exactly at depth \(k\). The fixed-\(k\) divergence is already Peter Johnson’s result, reported on the problem page and in Cameron’s [*On the probability of connectedness*, Discrete Math. 167/168 (1997), Theorem 2.7](https://doi.org/10.1016/S0012-365X(96)00226-9), with the depth index shifted by one. Johnson’s lower bound is \(p(\lceil n^{1/k}\rceil)/k\) in the problem-page notation. The additional question on Cameron’s problem page is whether the uniform finite bound \(1+(n-1)/k\) holds. It does, and is strict for \(n\ge4\). The date 1997 is the cited motivation and publication of the asymptotic result, not a verified date for the sharper web question. The proof uses the ordinary multichain/zeta-polynomial encoding, cf. [Stanley, *Enumerative Combinatorics* I, §3.12](https://math.mit.edu/~rstan/ec/ec1.pdf#page=333), but not any new asymptotic enumeration.

**Theorem.** For every \(n,k\ge1\),
\[
f(k+1,n)\ \ge\ \frac{k+n-1}{k}\, f(k,n),
\]
with equality precisely for \(n=1,2,3\). The coefficient \(n-1\) of \(1/k\) cannot be improved uniformly in \(k\), even for one fixed \(n\): in fact \(f(k+1,n)/f(k,n)=1+(n-1)/k+O_n(k^{-2})\) as \(k\to\infty\).

## 1. Rank-word comparison for orbit multichains

Let \(P\) be any finite bounded graded poset of rank \(r\), with least and greatest elements of ranks \(0,r\), and let \(\Gamma\) act by poset automorphisms. Let \(F_P(k)\) count \(\Gamma\)-orbits of sequences \(\hat0=x_0\le x_1\le\cdots\le x_k=\hat1\). For an interior rank set \(I\subseteq\{1,\ldots,r-1\}\), write \(H(I)\) for the number of orbits of strict flags with those interior ranks and both endpoints. If \(I\subseteq J\), forgetting the ranks \(J\setminus I\) gives a surjective orbit map: extend a representative of any \(I\)-flag to a saturated chain by filling the intervals, then retain the ranks in \(J\). In particular \(H(I)\le H(J)\).

The rank increments of a \(k\)-step chain form a weak composition of \(r\) into \(k\) parts, encoded by a word of \(r\) stars and \(k-1\) bars. The interior ranks that actually occur are the distinct cumulative star counts at the bars with values strictly between \(0\) and \(r\). Denote their set by \(I(w)\). For a fixed word \(w\), repeating or deleting repetitions at the prescribed positions gives a bijection between the orbits it encodes and the \(H(I(w))\) strict flag orbits. Thus
\[
\frac{F_P(k)}{\binom{k+r-1}{r}}=\mathbb E\,H(I(W_k)),
\]
where \(W_k\) is a uniform word of that composition type.

Couple \(W_k\) and \(W_{k+1}\) by inserting one new bar in one of the \(k+r\) slots of \(W_k\), chosen uniformly. The output word is uniform: every word with \(k\) bars has precisely \(k\) preimages as a word with a specified insertion slot, by marking which bar was inserted and deleting it. Old bars keep their cumulative star counts, so \(I(W_k)\subseteq I(W_{k+1})\) always. The normalized orbit count is therefore nondecreasing, or equivalently
\[
F_P(k+1)\ge\frac{k+r}{k}\,F_P(k).
\tag{1}
\]
The argument is also an injection from \(k+r\) marked copies of the old orbit set to \(k\) marked copies of the new one: choose a lift of each flag if the new bar adds a rank, and mark that bar. Deleting the marked bar recovers both the original orbit and insertion slot.

## 2. Trees and sharpness

Use the partition lattice of \([n]\) with refinement order, rank \(n-\#\text{blocks}\), and \(\Gamma=S_n\). Label a tree’s leaves by \([n]\). Grouping labels with a common ancestor at depth \(j\), for \(j=k,k-1,\ldots,0\), gives the bounded \(k\)-step multichain. Conversely, use the blocks on each level as vertices and join blocks by inclusion on consecutive levels, retaining distinct vertices when a block is repeated across levels. In particular unary vertices cause no loss of data. Isomorphism of the unlabeled rooted trees is precisely equality of the leaf-label relabeling orbits. Hence \(f(k,n)=F_P(k)\), and (1) with \(r=n-1\) is Cameron’s inequality.

For \(n\ge4\) a flag with just interior rank \(2\) has at least two types: one part of size \(3\), or two of size \(2\), with all other parts singletons. The all-bars-first word has \(H(I)=1\), but specifically inserting a bar after the second star gives \(H(I)\ge2\). This event has positive probability for every \(k\), so (1) is strict. For \(n=1,2,3\), all allowed rank sets have a unique flag orbit, as is seen directly in partition lattices of rank at most two; the counts are \(1,k,\binom{k+1}{2}\), respectively.

Finally, for \(n\ge2\), separating a multichain into its strict flag and its \(i\) step positions shows
\[
F_P(k)=\sum_{i=1}^r c_i\binom{k}{i},
\]
where \(c_i\) is the number of orbits of strict flags with \(i\) transitions. The coefficient \(c_r>0\) because a saturated chain exists. Thus \(f(k,n)\) is a polynomial in \(k\) of degree \(n-1\) and positive leading coefficient, yielding the indicated fixed-\(n\) ratio asymptotic. The \(n=1\) case is constant.
