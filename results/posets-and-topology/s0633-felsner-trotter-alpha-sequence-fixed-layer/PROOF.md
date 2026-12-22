# Exact fixed-layer alpha-sequence length: Felsner–Trotter Problem 2.2 (1995)

**Research draft, 19 December 2026.** [Felsner–Trotter, *Colorings of diagrams of interval orders and \(\alpha\)-sequences of sets*, Discrete Math. 144 (1995), printed pp.26–27, Problem 2.2](https://trotter.math.gatech.edu/papers/96.pdf#page=5) asks for the true maximal length \(t(n,k)\) of a fixed-\(k\) \(\alpha\)-sequence. For \(1\le k\le n\), the answer in their intended distinct-term convention is
\[
 t(n,k)=\binom{n-1}{k}+1.
\]
If one interprets the displayed restriction \(C_j\nsubseteq C_{i-1}\cup C_i\) only for \(1<i<j\) and allows a repeated first term, the exact maximum is instead \(\binom{n-1}{k}+2\). The authors’ Lemma 2.1 gives the first lower bound and states tightness for \(k=2,n-1\); the text's latter assertion and its §3 cardinality argument use the distinct-term convention. Both versions are covered below. This solves the fixed-layer problem only, not Problem 3.2 on variable-size sequences attaining the conjectured length, nor the order-preserving Hamiltonian path conjecture. Targeted searches did not locate this exact application to Problem 2.2. The upper bound is also a direct consequence of [Frankl's 1982 skew set-pairs theorem](https://doi.org/10.1016/S0195-6698(82)80025-5): use \(A_i=C_i\) and \(B_i=[n]\setminus(C_i\cup\{a_i\})\) in reverse index order, with \(a_i\) as below. The diagonal pairs are disjoint, and the required off-diagonal intersections are exactly the \(\alpha\)-condition. Their sizes \(k\) and \(n-k-1\) give the same binomial bound when both are positive; the degenerate cases and the self-contained simplicial argument are covered below.

**Upper bound.** Let \(C_1,\ldots,C_t\) be distinct \(k\)-subsets of \([n]\) with \(C_j\nsubseteq C_{i-1}\cup C_i\) for \(2\le i<j\le t\). If \(t=1\) there is nothing to show. For \(i=2,\ldots,t\) choose any \(a_i\in C_{i-1}\setminus C_i\) and put \(U_i=C_i\cup\{a_i\}\). In the vector space over \(\mathbb F_2\) with basis all \(k\)-subsets, let \(\partial U\) be the sum of all \(k\)-subsets of a \((k+1)\)-set \(U\). The column \(\partial U_i\) has entry 1 at \(C_i\) and entry 0 at each \(C_j\) with \(j>i\), since \(U_i\subseteq C_{i-1}\cup C_i\). Restricting to rows \(C_2,\ldots,C_t\) gives a triangular matrix with diagonal 1; therefore the \(t-1\) columns are linearly independent.

Fix \(v\in[n]\). All these boundary vectors lie in the span of the \(\binom{n-1}{k}\) vectors \(\partial(U)\) for \((k+1)\)-sets \(U\) containing \(v\): for \(v\notin U\),
\[
 \partial U=\sum_{u\in U}\partial\bigl((U\setminus\{u\})\cup\{v\}\bigr).
\]
Indeed each \(k\)-face of \(U\) occurs once on the right, and each face containing \(v\) occurs twice. The spanning vectors are independent by projection to the coordinates of the \(k\)-sets not containing \(v\). Thus the rank is exactly \(\binom{n-1}{k}\), and \(t-1\) cannot exceed it.

**Attainment.** This is [Felsner–Trotter’s Lemma 2.1, printed p.26](https://trotter.math.gatech.edu/papers/96.pdf#page=4), which even makes each consecutive union have size \(k+1\). For completeness, use all the singletons at \(k=1\) and use only \([n]\) at \(k=n\). Otherwise, inductively take extremal \(k\)-sets \(A_1,\ldots,A_s\) and \((k-1)\)-sets \(B_1,\ldots,B_q\) on \([n-1]\) with this consecutive-union property. Relabel the \(B\)'s so that \(B_1\cup B_2=A_s\). List
\[
 A_1,\ldots,A_s,\ B_2\cup\{n\},\, B_3\cup\{n\},\ldots,B_q\cup\{n\}.
\]
A transition entirely within the \(A\)'s cannot contain a later \(B\)-term with \(n\); constraints within each list are inherited. At the join, the union is \(B_1\cup B_2\cup\{n\}\), where the \(B\)-constraint applies. The consecutive-union property persists, and \(s+q-1=\binom{n-1}{k}+1\).

**First-term convention.** Under the restriction quantified only over \(2\le i<j\le t\), any repeated pair must be \(C_1=C_2\): equality between positions \(p<q\) is forbidden by taking \(i=p\) if \(p\ge2\), and by taking \(i=2\) if \(p=1<2<q\). Dropping one copy gives a distinct valid sequence, whereas duplicating its initial \(k\)-set preserves the restriction because all subsequent \(k\)-sets are distinct. Hence the literal repeated-term maximum is exactly one greater, including \(k=n\). One may equivalently use \(C_0=\varnothing\) and impose the restriction also for \(i=1\) to recover the intended distinct convention.
