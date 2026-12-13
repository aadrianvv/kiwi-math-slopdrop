# Verifying a supplied entire face vector in codimension two

*Research draft, 13 December 2026. For independent review.*

**Theorem.** Under deterministic polynomial-time many-one reductions, the following problems are $\mathsf C_{=}\mathsf P$-complete.

1. Given a graph and a polynomial with binary integer coefficients, is this its independence polynomial?
2. Given the facet list of a pure simplicial complex of codimension two and a proposed binary $f$-vector, is this its $f$-vector?

Hardness holds even if the target is guaranteed realizable by another instance of the same size, and every coefficient except one is guaranteed correct. The reduction can supply that other instance as well. In particular it also proves the same hardness for verifying the total number of faces, the problem posed by Kaibel and Pfetsch [1]. The graph used here is **not** bipartite. The separate bipartite results for verifying a total or comparing two enumerators make different assertions.

The central construction places constraints in permutable positions on a cycle. Every proper selection of positions breaks the cycle into paths whose counts are independent of whether the constraints hold. Only the complete cycle tests satisfaction.

## 1. Predicates on triples

Fix an input to any language in $\mathsf C_{=}\mathsf P$. Its membership condition is $f=g$ for the accepting-witness counts of two polynomial-time Boolean predicates. Take witnesses of a common length $L$, requiring any padding bits to be zero. Build a polynomial-size circuit with fan-in at most two on a selector bit $s$ and $L$ other bits. For $s=0$ it computes the first predicate; for $s=1$ it computes the negation of the second, negating **after** the padding test. The number of accepting inputs is

$$
A=2^L+f-g.
$$

Introduce a variable for each input and gate output. Along with the gate relations, impose the output-one condition. Any fixed constants and, if necessary, dummy variables to ensure $n\ge4$ variables in all are fixed by unary constraints. Every relation uses at most three variables. Since a circuit has a unique internal evaluation, there are exactly $A$ satisfying assignments to all $n$ variables.

Put $b=\binom n3$. There is one **role** for every three-element subset of the variables. Assign each constraint to a containing triple and take the conjunction of all constraints assigned to each triple, using the tautology for an empty conjunction. This produces $b$ predicates $P_R$ on triples. There is also a reference system on the same variables, obtained by changing the output-one test to $s=0$ and leaving all gate relations in place. Its number of solutions is $2^L$. By assigning the test to a triple containing both the output and $s$, the systems differ in at most one role.

## 2. A graph encoding only one unknown coefficient

Place $b$ position cliques in cyclic order. Each vertex of each clique specifies a role $R$, an assignment $a$ of bits to its three variables, and a transition from a bit $u$ to a bit $v$. The number of **distinct** vertices for this choice of $R,a,u,v$ is the $(u,v)$ entry of

$$
M(R,a)=
\begin{cases}
2I_2,& P_R(a)\text{ is true},\\
J_2,& P_R(a)\text{ is false},
\end{cases}
$$

where $J_2$ is the all-ones matrix. Either matrix has entry sum four. Thus there are $32b$ vertices per clique and $N=32b^2$ vertices in the graph $G$.

Between different cliques forbid a pair of vertices by an edge in any of these cases:

* their roles are the same;
* their assignments disagree on any shared variable;
* the positions are consecutive in cyclic order and the outgoing bit at the earlier position differs from the incoming bit at the next position (including the wraparound).

No other edges are used. Write $a_k$ for the number of independent sets of size $k$. Plainly $a_0=1$ and $a_k=0$ for $k>b$.

**Proper subsets.** Let $0<k<b$. A set $S$ of $k$ chosen positions consists of $r$ runs in the cycle. Choose $k$ distinct roles as a set $\mathcal U$ and assign them bijectively to the chosen positions in $k!$ ways. Consistent local assignments are precisely the $2^{|\bigcup\mathcal U|}$ assignments to the union of the roles. Even a failed constraint is permitted locally; it changes the transition matrix, not the availability of a local assignment.

For any fixed such assignments, a run of length $\ell$ admits exactly $2^{\ell+1}$ choices of transitions including multiplicities: there are two initial bits and each successive row of either matrix sums to two. Different runs have independent boundary bits. Thus $S$ gives a factor $2^{k+r}$, independent of all predicate values. In particular, role choices and run counts separate, giving the explicit formula

$$
a_k=k!
\left(\sum_{r=1}^{\min(k,b-k)}
  \frac br \binom{k-1}{r-1}\binom{b-k-1}{r-1}2^{k+r}\right)
\left(\sum_{u=0}^n \binom nu 2^u
  \sum_{v=0}^u(-1)^{u-v}\binom uv\binom{\binom v3}{k}\right). \tag{1}
$$

Indeed, mark one of the $r$ run starts. There are $b$ possible marks and two positive compositions into $r$ parts for the lengths of the runs and gaps, respectively; unmark by dividing by $r$. For the other factor, choose a union of size $u$ and use inclusion-exclusion on missing elements to count $k$-subsets of its triples with exactly that union.

**Full cycle.** Now all roles occur once, in any of $b!$ orders. Their compatible assignments are in bijection with assignments on all $n$ variables. The number of transition choices is the trace of the product of the $b$ matrices in cyclic order. If every test passes this trace is $2^{b+1}$. If at least one fails, it is $2^b$, since $J_2^2=2J_2$ and $\operatorname{tr}J_2=2$. Consequently

$$
a_b=b!\,2^b(2^n+A). \tag{2}
$$

In particular the independence number is exactly $b$, known in advance.

All coefficients of the reference graph can be output in polynomial time using (1) and (2) with $A=2^L$. Every binomial coefficient, factorial, power of two and intermediate sum has polynomial bit length; the indices are polynomially bounded in $n$. The graph itself has polynomial size. For the two graphs the independence-polynomial difference is exactly

$$
p_G(x)-p_{\mathrm{ref}}(x)=b!\,2^b(f-g)x^b. \tag{3}
$$

This proves hardness for a supplied polynomial, even under the stated promises.

## 3. Passing to facets

Use as facets the sets $V(G)\setminus\{u,v\}$ over all edges $uv$ of $G$. They are distinct, of cardinality $N-2$, and every vertex occurs since an edge in another position clique avoids it. Thus the complex $\Delta$ is pure of codimension two. A subset is a nonface precisely when it meets every edge, or equivalently when its complement is independent. The face enumerator is therefore

$$
H_\Delta(x)=\sum_{F\in\Delta}x^{|F|}
=(1+x)^N-x^N p_G(1/x).
$$

The reference vector is computed by the same coefficient transform. By (3), the difference is $-b!\,2^b(f-g)x^{N-b}$, affecting only cardinality $N-b$ (dimension $N-b-1$). The convention of omitting the empty face does not matter. In particular, specializing to $x=1$ gives the same hardness for a supplied total.

For membership, reject malformed targets and coefficients outside the trivial bounds $[0,2^N]$. Evaluate the enumerator at $D=2^{N+1}$. There is no carry between coefficients, so equality of the whole vector is equivalent to agreement with the binary integer given by the reference evaluation. This evaluation of the graph or complex is a witness count: guess the subset, test independence or containment in a listed facet, and allow $N+1$ free bits per selected vertex while fixing the other auxiliary bits to zero. A supplied integer of polynomial bit length is itself a witness count, by guessing integers below it. This proves membership in $\mathsf C_{=}\mathsf P$. $\square$

## Finite check

The accompanying script [verify-role-cycle.py](verify-role-cycle.py) builds the actual 512-vertex graphs on four variables and enumerates every independent set by a bitmask search, with no transfer formula used in that search. It compares all coefficients with (1)–(2) for two extreme tests, three small circuits, and twelve seeded systems of random local predicates. In all 17 cases the coefficients up to degree three are $(1,512,12288,24576)$, and the degree-four coefficient is $6144+384A$. These checks supplement, rather than replace, the proof.

## Reference

1. V. Kaibel and M. E. Pfetsch, [*Some Algorithmic Problems in Polytope Theory*, Problem 32](https://arxiv.org/pdf/math/0202204#page=19), 2002; [online catalogue, Problem 33](https://www2.mathematik.tu-darmstadt.de/~pfetsch/apropo/f_vector_of_simplicial_complexes.html). The source asks about **total** verification. Supplied full-vector verification with one undecided rank is an extension.
