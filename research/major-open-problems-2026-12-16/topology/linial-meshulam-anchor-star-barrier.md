# Anchored edge-star supports cannot detect odd torsion in dimension three

**Theorem.** Fix \(c\ge15/4\). There is a constant \(\delta_c>0\) such that, writing \(k=\lfloor\delta_c n\rfloor\), the following holds. With high probability in \(Y_3(n,c/n)\), simultaneously for every odd prime \(p\) and every \(A\subseteq[n]\) of size at most \(k\), no \(\mathbb F_p\) 2-cocycle supported on triangles having **at least two vertices in \(A\)** detects any integral torsion class.

A supported cochain can use an entire connected component of a sparse random link, so this is not just a finite-motif obstruction. It does not handle arbitrary heavy stars mixed with triangles having at most one anchored vertex. The proof compresses the support modulo actual integral cocycles, then uses the [edge-codegree lower bound](linial-meshulam-sparse-support-barrier.md). Sections 1–3 prove the intermediate sublinear case by total support, and §4 proves the full linear anchor allowance by maximum codegree.

## 1. Independent link graphs and exact cochain removal

For either the intermediate or linear result it suffices to handle sets \(A\) of the specified maximum size \(k\), since a putative support for a smaller set is also allowed for every enlargement. The cases \(k=0,1\) are vacuous. Fix \(A\) and put \(N=n-k\). For a pair \(e=\{a,b\}\subseteq A\) the link graph \(L_e\) on \([n]\setminus A\) includes \(uv\) iff \(abuv\) is a present tetrahedron. These link graphs are independent \(G(N,c/n)\) graphs: the tetrahedra deciding them have exactly two anchor vertices and belong to disjoint sets for distinct \(e\).

For each \(e\), let \(U_e\subseteq[n]\setminus A\) be the vertices \(v\) occurring in some present tetrahedron \(T\cup\{v\}\) with \(T\subseteq A\), \(|T|=3\), and \(e\subset T\). These root sets are determined by the exactly-three-anchor tetrahedra, independently of all link graphs. If \(M_A\) is the number of such tetrahedra, then \(\sum_e|U_e|\le3M_A\).

Let \(q\) be a cocycle as in the theorem. Order each pair \(e=[a,b]\), and use \(q_e(v)=q([a,b,v])\) on outside vertices. The cocycle equation on the oriented tetrahedron \([a,b,u,v]\) is \(q_e(v)-q_e(u)=0\), since the other two triangular facets have only one anchor. Thus \(q_e\) is constant on every component of \(L_e\).

For each \(e\) subtract the mod-\(p\) reduction of an **integral coboundary** \(\delta b_e\), with \(b_e\) an integer 1-cochain supported on the oriented edge \(e\), to set the value on one largest component of \(L_e\) to zero. This changes outside triangles for this pair only, and may also change core triangles within \(A\), without introducing any disallowed supports. Arbitrary integer representatives can be used. Break ties for the largest component deterministically.

If a non-largest component \(C\) of \(L_e\) does not meet \(U_e\), the integer 2-cochain \(u_{e,C}\) of value one on \([a,b,v]\), \(v\in C\), and zero on other triangles is an **actual integral cocycle of the sampled complex**, not necessarily a coboundary. A present tetrahedron with two anchor vertices \(e\) has both or neither of its outside vertices in \(C\); one with three anchors containing \(e\) has its outside vertex outside \(C\) by the root test. All other tetrahedra have no facet in this support. Subtract an integer multiple modulo \(p\) to zero \(q_e\) on that component. Coboundaries vanish on all cycles, and arbitrary integral cocycles evaluate to zero on integral torsion, so the two kinds of subtraction preserve the detected value for every integral torsion class.

The resulting cocycle has support contained in the core triangles and the triangles \([a,b,v]\) where \(v\) is in a non-largest component of \(L_e\) meeting \(U_e\). Let \(Z_e\) count such vertices. Its support is at most \(\binom{k}{3}+\sum_e Z_e\).

## 2. A root-union bound in a supercritical link

We use a uniform elementary estimate. In \(G(N,\lambda/N)\) with \(\lambda\ge3.7\) fixed or in a fixed bounded range, for any deterministic root set \(U\) of size \(r\), let \(Z\) count vertices in non-largest components meeting \(U\). There are absolute \(\theta>0,C_0<\infty\) such that, for large \(N\),
\[
             \mathbb E e^{\theta Z}\le C_0 2^r,              \tag{1}
\]
and the expectation equals one if \(r=0\). Here \(\lambda=cN/n\ge3.7\) eventually.

First, the probability of a non-largest component of size at least \(N/10\) is \(e^{-\Omega(N)}\) uniformly. Such a component has size \(w\le N/2\) and no crossing edges. For \(x=w/N\in[.1,.5]\), the union bound after \(\binom Nw\le(e/x)^w\) gives the summand
\[
             \exp[-w(\lambda(1-x)-1+\log x)] .
\]
The bracket is concave in \(x\) and at both endpoints exceeds .02 for \(\lambda\ge3.7\), so the sum is \(O(e^{-.001N})\).

For a union of components on \(w\) vertices, all meeting \(U\), select one distinct root per component. For \(b\ge1\) selected roots there are at most \(\binom rb\binom{N-b}{w-b}\) vertex choices. Orient a spanning tree of each component towards its root. There are at most \(w^{w-b}\) parent assignments, each valid forest requiring \(w-b\) independent edges and no edges from the union to its complement. Thus the expected number of these certificates is at most
\[
 \binom rb\binom{N-b}{w-b}w^{w-b}
                 (\lambda/N)^{w-b}\exp[-\lambda w(1-w/N)]
 \ \le\
 \binom rb(e\lambda)^w\exp[-\lambda w(1-w/N)] .
\]
The bound uses \((w/(w-b))^{w-b}\le e^b\) and \(\lambda\ge1\); the \(b=w\) case is interpreted directly. Sum over \(b\). For \(w\le N/5\) the resulting bound is \(2^r e^{-\gamma w}\) for a fixed \(\gamma>0\), since \(1+\log\lambda-.8\lambda<-.6\) throughout \(\lambda\ge3.7\).

On the event that every non-largest component has fewer than \(N/10\) vertices, whenever their root-hit union has size at least \(t\le\lfloor N/10\rfloor\) one can accumulate components until its size \(w\) is between \(t\) and \(t+N/10\). The previous bound summed over \(w\) gives \(O(2^r e^{-\gamma t})\). For \(t>\lfloor N/10\rfloor\) use the bound at that floor, together with the exceptional large-cut probability, and \(t\le N\). Decreasing the exponent, this bounds \(\Pr(Z\ge t)\) for all \(t\) by \(C2^r e^{-\gamma_1 t}\) with a fixed \(\gamma_1>0\). Summing the tail at any \(0<\theta<\gamma_1\) proves (1).

## 3. Uniformity for sublinear anchor sets

For this intermediate case take \(k=o(n^{1/3})\). For any fixed \(A\), \(M_A\) is binomial of mean at most \(c k^3/6\). Its exponential moment at parameter one is at most \(\exp[(e-1)c k^3/6]\). Thus
\[
                  M_A\ \le\ C_c k^3+4k\log n
\]
except with probability at most \(n^{-4k}\), with \(C_c\) fixed. Condition now on the entire collection of exactly-three-anchor tetrahedra. Then each \(U_e\) is fixed, the \(L_e\) are independent, and (1) yields
\[
 \mathbb E\!\left[\exp\!\left(\theta\sum_e Z_e\right)
           \,\middle|\, \text{exactly-three-anchor data}\right]
     \le \prod_{e:r_e>0} C_0\,2^{r_e}
     \le (2C_0)^{3M_A},\qquad r_e=|U_e|.
\]
Consequently \(\sum_e Z_e\le C(M_A+k\log n)\) except with conditional probability at most \(n^{-4k}\), with \(C\) independent of \(A\). Union over \(\binom nk\le n^k\) choices gives both bounds at once, allowing \(A\) to be selected after observing the complex.

The transformed cocycle of §1 then has support \(O_c(k^3+k\log n)=o(n)\). The sparse-support theorem rules out any such odd detector, since any edge codegree is at most the total support size and hence eventually at most \(n/100\). No extra probability is spent over coefficient fields, cocycles, or torsion classes. The rooted-forest estimate and the integral cochain reduction hold without a condition on which prime is being tested.

**Exact remaining gap.** For a general support there can be triangles with only one anchor vertex. On \(abuv\) they put nonzero terms into \(q_e(v)-q_e(u)\), so \(q_e\) need not be constant on \(L_e\)-components. Nothing here licenses removing them, treating their induced contaminated link edges as independent, or applying the root-union moment bound after adversarial link deletion. That is the next barrier to using this method for unrestricted odd torsion at all supercritical \(c\).


## 4. Stronger linear anchor allowance

The conclusion actually holds uniformly for all \(|A|\le\delta_c n\) with some **fixed** \(\delta_c>0\) for each fixed \(c\ge15/4\). It is enough to bound the maximum remaining edge codegree, not the total support. Choose \(0<\delta_c<1/200\) so small that
\[
            c\delta_c+H(\delta_c)<\theta/200,\qquad
            H(x)=-x\log x-(1-x)\log(1-x),
\]
where \(\theta>0\) is from (1). This choice also guarantees \(\lambda=c(n-\lfloor\delta_c n\rfloor)/n\ge3.7\) for large \(n\).

Fix \(A\) of size \(k=\lfloor\delta_c n\rfloor\) and \(e\subset A\). Let \(M_e\) count the present exactly-three-anchor tetrahedra through \(e\). It is binomial of mean \((k-2)(n-k)c/n\le ck\), and \(|U_e|\le M_e\). The unconditioned link bound now reads
\[
          \mathbb E e^{\theta Z_e}\le C_0\,\mathbb E 2^{M_e}
                                      \le C_0 e^{ck}.
\]
Thus Markov's inequality and a union bound over at most \(n^2\binom nk\le n^2\exp[n H(\delta_c)]\) pairs \((A,e)\) give \(Z_e\le n/200\) for all anchored pairs in all such \(A\), with high probability. No independence across different \(A\)'s or different pairs is needed. By enlargement this suffices for smaller anchor sets as well.

After the integral cochain removals of §1, an edge inside \(A\) has support codegree at most \(k-2+Z_e<n/100\); an edge with exactly one anchor has at most \(k-1<n/100\), since a third vertex must be an anchor; an edge with neither has zero. Apply the sparse-support theorem directly. This proves the asserted linear anchor allowance without proving that the resulting total support is sublinear. The same restriction to triangles with at least two anchored vertices remains essential.
