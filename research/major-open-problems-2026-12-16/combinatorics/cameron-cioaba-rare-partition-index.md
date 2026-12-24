# How often a graph has nontrivial partition index

**Theorem.** Almost all graphs have partition index one, both among labeled graphs and among isomorphism classes. More precisely, fix a prime \(p\) and let \(n\to\infty\) through integers whose least prime divisor is \(p\). For the uniform random \(n\)-vertex graph \(G\), writing \(v=\nu_p(n)\), one has
\[
 \Pr\{\pi(G)>1\}=
 \begin{cases}
 2^{-(n-1)}\bigl(1-2^{-v}+O(n^{-1/3})\bigr),&p=2,\\[2pt]
 (p-1)p^{-n}\bigl(1-p^{-v}+O_p(n^{-1/3})\bigr),&p>2.
 \end{cases}                                                     \tag{1}
\]
The same formulas hold for the uniform random unlabeled graph. Except for a probability exponentially smaller than the scale in (1), the index, if nontrivial, is \(p\). In the unrestricted all-\(n\) assertion, the exceptional probability tends to zero exponentially. At a prime order \(n>2\), the exceptions are exactly the nonempty complete bipartite graphs \(K_{a,n-a}\) and their complements for even \(a\) with \(2\le a<n\) and \(\nu_2(a)<\nu_2(n-1)\); each has index two. In particular there are no exceptions at prime orders \(n\equiv3\bmod4\).

**Prior and scope.** [Cameron–Cioabă, *A Graph Partition Problem*, AMM 122 (2015), 972–983, printed p. 977](https://bpb-us-w2.wpmucdn.com/sites.udel.edu/dist/d/5653/files/2017/02/15AMM-1c81aee.pdf#page=6), following the 2014 preprint, asks for a simple formula for the partition modulus, and separately whether almost all graphs have index one. [Del Valle–Dukes, *Balancing permuted copies of multigraphs and integer matrices*, JCTA 198 (2023), 105756](https://doi.org/10.1016/j.jcta.2023.105756) answered the first part (also pointing to Wilson–Wong); their determinant-free lattice criterion is the deterministic input below. The current [arXiv v3](https://arxiv.org/pdf/2201.00897v3) does not state the random result. Our argument proves the second part and the structured exceptional rates. We do not compute the first occurrence of a decomposition, settle the Hoffman–Singleton packing problem, or give a uniform sharp probability when the least prime divisor grows with \(n\). The empty graph is excluded from partition-index statements and can be ignored probabilistically.

## 1. The degree congruence and its exceptions

Put \(N=\binom n2\), \(e=e(G)>0\), \(d_i=\deg_G(i)\), \(g=\gcd_i d_i\), and \(h=\gcd_{i,j}(d_i-d_j)\), where \(h=0\) means regularity. The elementary divisibility conditions on a putative decomposition of \(mK_n\) are
\[
 t=mN/e\ \in\mathbb Z,\qquad g\mid m(n-1).
\]
Their least positive \(m\) is \(m_1\). The partition modulus \(m_0\), the eventual period of positive decompositions, also equals the least positive \(m\) for which \(mK_n\) is an **integer signed** sum of relabelings of \(G\). Indeed the sum of all permutations of \(G\) gives a positive multiple \(cK_n\). Adding a sufficiently large multiple of this representation makes all signed coefficients nonnegative, so \(m+Lc\) and \(Lc\) are both achievable. Their difference establishes equality of the gcd of positive decompositions and the least signed value. Then \(\pi(G)=m_0/m_1\).

For a graph which is neither a cut nor a complement of a cut, the exact signed conditions are
\[
 t\in\mathbb Z,\qquad m(n-1)\equiv t d_1\pmod h,                 \tag{2}
\]
with the congruence interpreted as equality when \(h=0\). This is the primitive-graph case of del Valle–Dukes, Theorem 1.1 / §3.5. The brief lattice proof also explains why only this case is needed probabilistically. Write \(f\) for the edge vector and \(D\) for the unsigned degree map. The image under \(D\) of the integer relabeling span is \(\mathbb Z d+h\{z\in\mathbb Z^n:\sum z_i=0\}\): transpositions give the differences \(d_i-d_j\) times coordinate differences, and permutations of the coordinates put these on any pair. For four distinct indices the operator \((1-(ab))(1-(cd))\) on \(f\) gives
\[
 (f_{ac}+f_{bd}-f_{ad}-f_{bc})\,(e_{ac}+e_{bd}-e_{ad}-e_{bc}).
\]
The four-edge switches on the right generate \(\ker D\) over the integers. To see this, fix vertex \(n\). Modulo switches every edge \(e_{ij}\) with \(i,j<n\) equals \(e_{in}+e_{jn}+e_{12}-e_{1n}-e_{2n}\): first compare pairs sharing an endpoint using a switch with \(n\), then connect all pairs in \([n-1]\) by shared endpoints. The images under \(D\) of the \(n-1\) star edges and \(e_{12}\) are independent, proving the assertion.

If every coefficient \(f_{ac}+f_{bd}-f_{ad}-f_{bc}\) is even, all triangles have the same edge-count parity, since triangles sharing an edge differ by a four-cycle. Thus \(f_{ij}\equiv z_i+z_j+c\bmod2\) for a common \(c\) (fix one vertex to solve for \(z_i\)); since \(f\) is simple, it is a cut or a complement of a cut. Otherwise some switch coefficient is \(\pm1\), so the relabeling span contains all of \(\ker D\). This proves (2). A regular graph in this case has \(\pi=1\), since \(te=mN\) already enforces the common degrees. The complete graph also has index one.

For a nonregular graph satisfying (2), if \(t_1=m_1N/e\), then
\[
 \pi(G)=\frac{h}{\gcd(h,m_1(n-1)-t_1d_1)},\qquad
 \pi(G)\mid \gcd(h,n).                                          \tag{3}
\]
The latter follows by summing the common residue of all degrees and using \(2e\,t_1=mn(n-1)\) with \(m=m_1\).

For the probabilistic main case \(h=p\), let \(r\) be the common residue of the \(d_i\) modulo \(p\). If \(r=0\) then \(g=p\), and the congruence is already imposed by \(m_1\). If \(r\ne0\), then \(g=1\) and \(m_1=e/\gcd(e,N)\). When \(p\mid n\), (2) fails at \(m_1\) exactly when
\[
                      2e\not\equiv nr\pmod {p^{v+1}}.           \tag{4}
\]
For odd \(p\), \(\nu_p(N)=v\), and the congruence in (2) at \(m_1\) is equivalent to \(\nu_p(2e-nr)>\min(\nu_p(e),v)\) because \(p\nmid n-1\). Since \(r\) is a unit, differing valuations \(\nu_p(e)\) and \(v\) cannot satisfy it; if equal, it is precisely the complement of (4). For \(p=2\), \(r=1\) and \(\nu_2(N)=v-1\); (2) holds precisely when \(e/\gcd(e,N)\) and \(N/\gcd(e,N)\) are both odd, namely when \(e\equiv n/2\bmod 2^v\). This is again the complement of (4). In either case the failure multiplies \(m_1\) by exactly \(p\).

## 2. Other degree moduli are negligible

For a fixed \(p\ge2\) there is an integer \(b=b(p)\) and a number \(\eta_p<1/p\) such that for \(B\sim{\rm Bin}(b,1/2)\),
\[
                    \sup_{q\ge p+1}\max_x\Pr(B\equiv x\bmod q)\le\eta_p.
\]
In fact, for any unimodal integer mass function \(\rho\), the mass of a residue modulo \(q\) is at most \(1/q+2\max_k\rho(k)\): on each length-\(q\) block starting at a representative in that residue, bound its first atom by its mean plus the total variation on the block, and sum. The maximal binomial atom tends to zero as \(b\to\infty\).

Reserve \(b\) vertices and expose edges within the other \(n-b\). Their remaining degree increments are independent copies of \(B\). Therefore the chance that all \(n\) degrees are congruent modulo any \(q\in[p+1,n]\) is at most \(n^2\eta_p^{\,n-b}\), exponentially smaller than \(p^{-n}\). This bound also holds if arbitrary fixed offsets are added to the degrees. Cuts and their complements have probability at most \(2^{n-N}\), negligible. By (3), when \(p\) is the least prime factor of \(n\), any remaining exception has \(h=p\); the event \(h=0\) is covered by the congruence error anyway. Thus up to this exponentially small error it is enough to sum over nonzero \(r\) the event of all degrees congruent to \(r\bmod p\) and (4).

Without fixing the least prime factor, reserve just one vertex. For any \(q\ge2\), one fair Bernoulli increment hits a fixed residue with probability at most \(1/2\), so the chance of a nonunit positive \(h\) is \(O(n^2 2^{-n})\). With the cut bound and (2), this proves the unrestricted all-\(n\) assertion for labeled graphs.

## 3. Conditional edge-count residues

Here and below \(p\) is fixed. For \(p=2\) and even \(n\), the all-odd degree event has probability \(2^{-(n-1)}\): the independent edge bits map linearly and surjectively onto the even-sum parity vectors (the star edges already realize all such vectors). Conditional on all degrees odd, use \(\lfloor n/3\rfloor\) vertex-disjoint triangles. Complementing the three edges of any triangle preserves all degree parities and changes its edge count by \(\pm1\) or \(\pm3\). Given an orbit under these switches and the other edges, the switches are independent fair choices. In particular for every power of two \(M\le n^{1/3}\), the edge count is conditionally uniform modulo \(M\) up to \(O(\exp(-c n^{1/3}))\) in each residue. Indeed, each nonzero Fourier frequency modulo \(M\) contributes a product of factors with absolute value at most \(\cos(\pi/M)\). If \(2^v>n^{1/3}\), use the largest such power not exceeding \(n^{1/3}\) to bound the probability of the required finer residue by \(O(n^{-1/3})\). The probability of the complement of (4), conditional on all degrees odd, is consequently \(2^{-v}+O(n^{-1/3})\).

For odd \(p\), we first need a uniform degree law. Delete from \(K_n\) any deterministic graph of bounded maximum degree. For independent fair Bernoulli edges on the remaining pairs, the entire degree vector modulo \(p\) is uniform with relative error \(O_p(e^{-c_p n})\), uniformly in the target vector, where the constants also depend on the deletion degree bound. To prove this, let \(\zeta=e^{2\pi i/p}\). For each nonzero Fourier vector \(u\in\mathbb F_p^n\), write \(s=|\operatorname{supp} u|\). The character expectation is the product of \((1+\zeta^{u_i+u_j})/2\) over retained pairs. If \(s\le n/2\), at least \(s(n-s)-O(s)\) nonzero-sum pairs join its support to its complement. If \(s>n/2\), there are at most \(s^2/4\) zero-sum pairs within the support: their classes pair distinct opposite nonzero labels. Hence at least \(\binom s2-s^2/4-O(s)\) retained pairs there have nonzero sum. In both cases there are at least \(c n s\), so summing the absolute Fourier errors is bounded by \((1+(p-1)\cos(\pi/p)^{c n})^n-1=O_p(e^{-c_p n})\). This proves the relative, not only absolute, estimate.

Now use \(\lfloor n/(p+1)\rfloor\) vertex-disjoint blocks of size \(p+1\). The law of the internal block edges conditional on all \(d_i=r\bmod p\) differs from its unconditioned law by a uniform likelihood factor \(1+O_p(e^{-c_p n})\), by applying the preceding paragraph to the remaining edges for every internal configuration. Consequently with conditional probability \(1-O_p(e^{-c_p n})\), at least \(c'_p n\) blocks are empty or full. Switching either of these two states to the other preserves all degree residues and changes \(e/p\) by \((p+1)/2\), a unit modulo \(p\); here \(e/p\) is integral because \(2e\equiv nr\equiv0\bmod p\). Conditional on the good blocks, the rest of the edges, and the degree event, these choices are independent and fair, as the degree event is invariant under each switch. The same Fourier damping as for triangles makes \(e/p\) conditionally uniform modulo a \(p\)-power \(M\le n^{1/3}\) up to \(O_p(\exp(-c_p n^{1/3}))\). For larger \(p^v\) use the largest smaller power as before. Thus the probability of \(2e\equiv nr\bmod p^{v+1}\), conditional on the degree event, is \(p^{-v}+O_p(n^{-1/3})\), uniformly in \(v\) and \(r\).

Each of the \(p-1\) nonzero common residues in the odd case has probability \(p^{-n}(1+O_p(e^{-c_p n}))\). Combining the conditional estimates, the congruence (4) and §2 proves (1) in the labeled model.

## 4. Unlabeled transfer at the rare-event scale

Burnside gives the unlabeled proportion of a permutation-invariant event by dividing \(\sum_{\sigma\in S_n}\Pr(G\text{ is }\sigma\text{-invariant and lies in the event})\) by \(\sum_\sigma\Pr(G\text{ is }\sigma\text{-invariant})\), probabilities in the labeled model. A permutation moving \(s\) vertices fixes at most \(\binom{n-s}2+s/2\) unordered pairs. The other pair orbits have size at least two, so its invariance probability is at most \(2^{-sn/6}\) for all sufficiently large \(n\). There are at most \(n^s\) such permutations. Thus the denominator is \(1+o(1)\), and the all-\(n\) exponential rarity of the numerator follows from the labeled bound by summing the same exponential invariance error.

For the sharp statement with fixed \(p\), fix \(K>6\log_2 p+12\). Permutations moving \(s\ge K\) contribute \(o(p^{-n})\) by the same estimate. For \(2\le s<K\), condition on invariance and on all edges meeting the moved vertices. The graph on the \(n-s\) fixed vertices is still unrestricted and independent, and the exposed degrees add fixed offsets. The probability of the required degree congruence on those fixed vertices is \(O_p(p^{-(n-s)})\): for modulus \(p\) use the uniform law of §3 (the parity law for \(p=2\)), and for any larger modulus use the independent reserve estimate of §2. Any non-cut, non-complement index exception must meet one of these congruence events. Hence the sum over these permutations is \(o(p^{-n})\) as well. The total cut or complement contribution is bounded by \(n!2^{n-N}=o(p^{-n})\). This proves that the numerator agrees with the labeled probability to the accuracy of (1).

## 5. Exact prime-order exception set

At prime order \(n>2\), every nonregular graph outside cuts and their complements has \(1\le h<n\), so (3) gives index one. Take the nontrivial cut \(K_{a,b}\), \(a+b=n\). Every signed sum of cuts has even triangle parity, so a signed \(mK_n\) must have \(m\) even. Conversely the degree constraint is automatic when \(t=mN/(ab)\) is integral: \(h=|a-b|\) is prime to \(n\), and the summed congruence used in (3) applies. For \(a,b\ge2\), a switch of coefficient \(2\) shows that twice the kernel of \(D\) is in the relabeling span. To use it, choose a signed combination \(y\) with the target degrees. If \(c_i\) is the signed count of cut sides of size \(a\) containing vertex \(i\), its degree vector is \(a t\,{\bf1}+(b-a)c\). Its constant degrees and \(a\ne b\) force all \(c_i\) equal. Its edge coordinates are \(c_i+c_j\) modulo two and therefore all even. For even \(m\), \(m{\bf1}-y\) belongs to twice the degree kernel, giving the signed decomposition. For a star, even \(m\) is already necessary and sufficient by taking all \(n\) centered stars at multiplicity two.

Since \(\gcd(a,b)=1\), the cut's elementary \(m_1\) is \(ab/\gcd(ab,N)\). Its index is two precisely when this number is odd. For the complement, write \(e'=N-ab\). Complementing any signed decomposition multiplies its modulus by \(e'/ab\), proving that relation for the least signed moduli. It also multiplies the elementary \(m_1\) by \(e'/ab\): the complementary gcd of degrees divides \(n-2\) and is prime to \(n\), so the degree condition follows from its edge-count integrality. Thus both indices agree. Uniquely designate the even side by \(a\); the oddness condition is exactly \(\nu_2(a)\le \nu_2(N)=\nu_2(n-1)-1\), or equivalently \(\nu_2(a)<\nu_2(n-1)\). This gives the announced list. For completeness the exceptional **labeled** count is \(2\sum_a\binom n a\) over the indicated even \(a\), and the **unlabeled** count is twice the number of those \(a\).

This use of complementation is important if reading the displayed exception (1.2) of del Valle–Dukes literally: the modulus for the complement need not be even (e.g. \(K_8\cup K_1\) has modulus \(7\) by the nine delete-one cliques). Their §3.5 explicitly treats the two-clique case by complementation. The random proof uses only their primitive case, with the cut classes discarded at negligible cost.
