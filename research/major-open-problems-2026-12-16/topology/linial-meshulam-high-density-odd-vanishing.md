# Odd torsion vanishes at large fixed density in random dimensions two and three

**Theorem.** Fix \(d\in\{2,3\}\) and \(c\ge200\). In the independent-face Linial–Meshulam complex \(Y=Y_d(n,c/n)\), with high probability the torsion subgroup of \(H_{d-1}(Y;\mathbb Z)\) is a 2-group. This is simultaneous over **all** odd primes, not just each fixed coefficient field. It is not a torsion-free theorem: the existing supercritical positive results give abundant nonzero 2-torsion in dimension three in the same regime. The conclusion concerns fixed density independent of \(n\), not the onset window or the largest torsion group in a birth process.

The new step after the local obstruction is a certificate for every support size: a present connected witness tree, a present rational basis on its support, and a cone-normalized forbidden set. The basis gives a uniform local count of possible odd-prime values, without a prior bound on which prime must be detected.

## 1. Minimal detectors have three simultaneous properties

If \(H_{d-1}(Y;\mathbb Z)\) has odd \(p\)-torsion, there is an \(\mathbb F_p\) \((d-1)\)-cocycle evaluating nontrivially on an integral torsion class \(z\). Indeed the torsion is the same as the torsion of \(\operatorname{coker}\partial_d\) on the full \((d-1)\)-chain group: its quotient by homology embeds in the free \((d-2)\)-chain group and is free. The finite abelian structure theorem supplies a map of this cokernel to \(\mathbb F_p\) nonzero on some torsion element. Fix one such \(z\), and choose \(q\) minimizing its support size among the detecting cocycles (nonzero evaluation on \(z\)). Orient the full skeleton once. Write \(S=\operatorname{supp}q\), \(s=|S|\).

**Present connectedness.** Connect support facets when some present top simplex contains both. The restriction of \(q\) to any component is still a cocycle: every present top simplex meets at most one component. Since some component would have nonzero evaluation on \(z\), minimality makes this graph connected.

**Rational row independence.** The top boundary restricted to rows \(S\) of the present complex has full row rank \(s\) over \(\mathbb Q\). Otherwise a nonzero primitive integral left-null vector on those rows is an integral cocycle with at least one nonzero coordinate modulo \(p\). It evaluates to zero on integral torsion. Subtract an \(\mathbb F_p\) multiple to zero a \(q\)-coordinate, with support still in \(S\) and its evaluation unchanged.

**Cone normalization.** Write \(B(q)\) for the set of all potential top simplices where \(\delta q\ne0\), evaluated in the complete \(d\)-skeleton. For every vertex \(u\), inserting \(u\) in the first position of a cochain defines the cone homotopy \(\iota_u\) (zero on repetitions), with \(\delta\iota_u q+\iota_u\delta q=q\) by the alternating boundary formula. Thus \(q\) and \(\iota_u\delta q\) differ by a coboundary even on the full skeleton. Restricting to \(Y\), the difference evaluates to zero on every cycle, so minimality implies \(s\le|\operatorname{supp}\iota_u\delta q|=|\{\sigma\in B(q):u\in\sigma\}|\). Sum over \(u\) to get
\[
                        |B(q)|\ \ge\ ns/(d+1).                 \tag{1}
\]
Every simplex in \(B(q)\) is absent. This familiar coisoperimetric estimate applies here simultaneously with the two more restrictive minimal-detector properties.

## 2. A uniformly field-independent large-support first moment

Connectedness supplies a present witness tree rooted at one support facet. Explore the observed support-incidence graph by adding a top simplex only when it discovers at least one new support facet; attach the witness beneath one already discovered parent support facet and its newly discovered facets beneath it. Each witness simplex is used at most once and has between one and \(d\) child support facets. There are \(s\) support nodes and \(t\le s-1\) witness top nodes. Plane tree shapes with \(s+t\) nodes are at most \(4^{s+t}\le16^s\). Choose the root label in at most \(n^d\) ways. Each top witness is specified by its one additional vertex beyond its parent facet (at most \(n\) choices) and a nonempty subset of its \(d\) other facets as children (at most \(2^d-1\) choices); put these children in lexicographic order, so no additional factorial is needed. Fix any order at facet nodes; the plane-tree enumeration allows them all. Discard codes repeating a support label or witness simplex, or failing the incidence conditions. The reconstructed support is now fixed.

By rational row independence add a set of \(j\le s\) further distinct present top faces touching \(S\), disjoint from the witness tree, such that their union with the tree has row rank \(s\). There are at most \(\binom{sn}{j}\) choices, since at most \(sn\) potential faces touch \(S\). For any constructed certificate of full row rank choose, deterministically by column order, an \(s\times s\) full-rank restricted basis \(A_0\) from its union. Every column has at most \(d+1\) entries of absolute value one. Therefore
\[
                 1\le D:=|\det A_0|\le(\sqrt{d+1})^s\le2^s.
\]
A nonzero \(q\) on this support annihilating the basis over \(\mathbb F_p\) requires \(p\mid D\). For such a prime its entire mod-\(p\) left kernel has size \(p^k\le D\) by Smith normal form (the \(k\) invariant factors divisible by \(p\) contribute at least \(p^k\) to \(D\)). There are at most \(s\) primes dividing \(D\). So for **each** structural certificate, across all primes there are at most \(s2^s\) candidate pairs of field and value vector, a bound independent of \(n\) at fixed \(s\) except via \(s\) itself. The basis is chosen from the certificate, not searched over after looking at other random faces.

Keep only candidate vectors with entire support \(S\) and with (1); discard any whose forbidden set meets a required witness. For each remaining candidate, independence of top faces gives probability at most
\[
                  (c/n)^{t+j}\exp[-cs/(d+1)]                 \tag{2}
\]
of its required presence/absence. For \(c\ge1\),
\[
 \sum_{j=0}^s\binom{sn}{j}(c/n)^j\le (s+1)(ec)^s:
\]
indeed \((ecs/j)^j\) is nondecreasing for \(1\le j\le s\), and the \(j=0\) term is one. Multiplying counts and (2) bounds the probability of some minimum detector of size \(s\), for either \(d=2\) or \(3\), by
\[
                n^d (s+1)^3\,\eta^s,\qquad
                \eta=224e c^2 e^{-c/4}.                      \tag{3}
\]
Here we used \(2^d-1\le7\), \(t\le s-1\), \(d+1\le4\), and a harmless extra factor \(s+1\) for the choice of \(t\). This estimate includes extremely large supports, not only motifs of bounded or logarithmic size.

## 3. Small supports, cutoff, and exact scope

The deterministic private-row obstruction in dimension two (\(\texttt{linial-meshulam-odd-local-obstruction.md}\), §1) and the intrinsic dimension-three theorem (\(\texttt{linial-meshulam-intrinsic-3d-odd-barrier.md}\), §§1–2) say that any private-facet-connected block carrying relative odd torsion has more top faces than vertices. For a detector supported on \(S\), project the detected torsion class to the \(S\)-restricted boundary cokernel, and choose a block carrying nonzero evaluation. Each of its top faces has at least two support facets and uses only their vertices. The support facets are connected by codimension-two overlap, so a block with at most \(s\) support facets uses at most \(s+d-1\) vertices. Traverse the top faces of that block by shared private facet, and stop at the \((d+1)\)-st zero step (an addition with no new vertex). Since the count of zero steps in any such connected family is \(f-v+d\), its prefix has \(m=v'+1\le s+d\) top faces. Encode the prefix by a plane rooted top adjacency tree, an attaching facet choice at each step, and the \(d+1\) repeated-step positions and old labels. This costs at most \(16^m(m+4)^8\) isomorphism types, uniformly in \(d=2,3\). For
\[
                   s_0=\left\lfloor\frac{(4/5)\log n}{\log(16c)}\right\rfloor-3,
\]
the expected number of these prefixes with \(m\le s_0+3\) is at most
\[
 n^{-1}\sum_{m\le s_0+3}(16c)^m(m+4)^8
                       =O_c(n^{-1/5}(\log n)^9)=o(1).
\]
Thus with high probability there is no odd detector of size at most \(s_0\).

For every \(c\ge200\), the elementary inequality
\[
  \log(1/\eta)=c/4-\log(224e)-2\log c
                     > (15/4)\log(16c)
\]
holds: at 200 use \(\log(224e)<6.5,\log(200)<5.3,\log(3200)<8.1\), and the difference has positive derivative \(1/4-(23/4)/c\) thereafter. Consequently summing (3) for \(s>s_0\) is \(o(1)\), even for \(d=3\). The extra \(s^3\) factor costs only a polylogarithm in this convergent geometric tail. This excludes every minimum detector, hence every odd prime simultaneously, proving the theorem.

**Prior and boundary.** [Łuczak–Peled, *Integral homology of random simplicial complexes*, arXiv:1607.06985](https://arxiv.org/abs/1607.06985) prove complete integral homology vanishing at the \((2\log n)/n\) hitting scale in dimension two, and use determinant control to manage primes. [Kahle–Lutz–Newman–Parsons arXiv:1710.05683, Conjecture 1](https://arxiv.org/pdf/1710.05683#page=2) records the Łuczak–Peled conjecture of no torsion away from the top transition; the present conclusion pertains only to the odd part in a fixed large-density regime, consistent with independently proved 2-primary exceptions. [Jung arXiv:2612.16909v2](https://arxiv.org/abs/2612.16909) concerns determinantal hypertrees and an odd Cohen–Lenstra law, not independent-face complexes. [Xu v2](https://zenodo.org/records/23644679) claims field-independent normalized Betti limits and positive probability of two-torsion at some fixed densities; neither statement gives this all-odd-prime vanishing. [Newman, *Abelian groups from random hypergraphs*, Theorem 2 and §6](https://arxiv.org/html/2111.10641) proves a torsion-free result for a different signed incidence matrix and discusses the independent-face question as an analogue; that theorem does not give the present fixed-density or process-uniform conclusion. The primary-source search did not identify an exact overlap. The numerical 200 is a coarse sufficient constant, not a threshold. The proof does not give odd-prime vanishing near \(c_d\), nor preclude odd torsion in higher dimensions, nor establish any critical-window law.


## 4. A process-uniform version (same dimension and no monotonicity assumption)

In fact give each potential top simplex an independent uniform birth in \([0,1]\). With high probability, **simultaneously for all times \(p\ge200/n\)**, the torsion subgroup of \(H_{d-1}(Y_d(n,p);\mathbb Z)\) is a 2-group for \(d=2,3\) (either model, or a union bound for two separate samples). This is not a formal consequence of absence at one time, as adding top faces can create torsion.

To prove it cover the interval by at most \(O(\log n)\) intervals \([a/n,\min(2a/n,1)]\), \(a=200\cdot2^j\le n\). If a minimum detector exists anywhere in one interval, its witness/basis faces are present at the upper time and its bad faces are absent at the lower time. The two sets of faces are disjoint, and the birth requirements for different faces remain independent. Hence §2 applies with a factor \((2a/n)^{t+j}\exp[-a s/(d+1)]\); the bound is \(n^d(s+1)^3\eta(a)^s\), where
\[
           \eta(a)=896e a^2e^{-a/4}.
\]
The dense-prefix first moment in §3 is an upper-time event, so it excludes supports up to
\[
      s_0(a)=\left\lfloor \frac{(9/10)\log n}{\log(32a)}\right\rfloor-3
\]
uniformly at cost \(O(n^{-1/10}(\log n)^9)\) per interval. A nonpositive cutoff just excludes no positive supports. For the other supports use \(m=\max(1,s_0(a)+1)\). Because \(\eta(a)<1/2\), their total bound is \(O(n^3(m+1)^3\eta(a)^m)\), with \(m=O(\log n+1)\).

Put \(g(a)=\log(1/\eta(a))\). For all \(a\ge200\),
\[
           g(a)>3.57\log(32a).
\]
At 200 use \(\log(896e)<7.8\), \(\log(200)<5.3\), \(\log(6400)<8.8\); the difference has positive derivative \(1/4-5.57/a\) thereafter. If \(a\le\sqrt{\log n}\), then \(m g(a)\ge .9\log n\,g(a)/\log(32a)-3g(a)>3.213\log n-o(\log n)\) uniformly. If \(\sqrt{\log n}<a\le64\log n\), the quantity defining the cutoff tends uniformly to infinity; \(m\) is at least half that quantity for large \(n\), and \(g(a)\ge a/8\) eventually, giving \(m g(a)/\log n\to\infty\) uniformly. If \(a>64\log n\), \(m\ge1\) and \(g(a)\ge a/8>8\log n\). Thus the sum of all errors over the \(O(\log n)\) intervals tends to zero. This uses precisely one structural certificate for a putative intermediate-time detector and does not union over all birth indices or all coefficient fields.
