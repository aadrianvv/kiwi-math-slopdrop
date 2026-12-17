# A single certificate proves process-uniform odd vanishing at densities 17 and 27

**Theorem.** In the independent uniform-birth Linial–Meshulam process, with high probability the integral torsion in \(H_1(Y_2(n,p);\mathbb Z)\) has no odd part at every \(p\ge17/n\). In dimension three the same holds for \(H_2(Y_3(n,p);\mathbb Z)\) at every \(p\ge27/n\). The conclusions are uniform over times and odd primes. This is a fixed-density large-supercritical theorem, not an assertion at the first top cycle. It improves the earlier coarse \(200/n\) bound using one joint certificate rather than a separate logarithmic-support cutoff.

## 1. A connected full basis on the support

Fix \(d=2\) or \(3\). A putative odd detector is a mod-\(p_*\) cocycle (odd prime \(p_*\)) evaluating nontrivially on integral torsion. Choose a minimum support \(S\) of size \(s\) for such a nonzero evaluation on a fixed torsion class. As in [the earlier high-density proof, §1](linial-meshulam-high-density-odd-vanishing.md), it has all three properties:
1. \(S\) is connected by present top faces (otherwise a component suffices).
2. The present top boundary on rows \(S\) has full rational row rank (otherwise subtract a primitive integral left-null vector modulo \(p_*\), preserving evaluation and cancelling a support entry).
3. Its forbidden set among all potential top faces has size at least \(ns/(d+1)\), by coning at every vertex and averaging the support sizes of cohomologous representatives. It is disjoint from present required faces.

Build an alternating witness tree beginning with one support facet. At each step choose a previously unused present face meeting an already discovered support facet and containing an undiscovered one. Attach the face beneath an old support parent and discover **all** its undiscovered support facets as children. Each witness face discovers \(1\) through \(d\) child support facets. Continue until all \(s\) are discovered. The \(t\le s-1\) selected columns are rationally independent on rows \(S\): in this exploration order each has a new nonzero entry on a facet not occurring in any earlier selected column. Now add exactly \(j=s-t\) extra distinct present columns, disjoint from the tree, completing a full rational basis on \(S\). The resulting \(s\times s\) matrix \(B\) has \(|\det B|\le(\sqrt{d+1})^s\le2^s\). It is mod-\(p_*\) singular because the detector annihilates it. For **each fixed labeled basis**, the number of possible pairs of an odd prime with a nonzero kernel vector is at most \(s(\sqrt{d+1})^s\): at most \(s\) prime divisors, and if the mod-\(p_*\) left kernel has dimension \(k\), its size \(p_*^k\) divides \(|\det B|\) by Smith normal form.

The basis face family is connected by its private \(S\)-facets (the tree connects \(S\), each extra column touches it). Every selected face has at least two support facets and uses only vertices of \(S\). This relative cokernel genuinely has odd torsion, by full rational rank and mod-\(p_*\) singularity. So its top face count \(s\) is strictly greater than its vertex count \(v\), by the deterministic block obstruction in dimension two or the intrinsic dimension-three theorem.

In any preorder encoding of the tree, the root has \(d\) vertices and each witness face specifies one fourth vertex (for \(d=2\), the third vertex) beyond its parent facet. Every selected vertex belongs to the root or appears at this stage, since all support facets are discovered. If \(h\) of the tree's fourth-vertex choices repeat a label already seen, \(v=d+t-h\). Thus
\[
                         h+j=d+s-v\ \ge\ d+1.                 \tag{1}
\]
There are three required marks in dimension two and four in dimension three. The witnessed independence is a property of the column family, so counting all plane reorderings of unordered siblings does not assume each reordered tree is a valid original exploration.

## 2. First moment with the basis weights and the marks

Use independent births and consider any interval with lower density \(b/n\) and upper density at most \(C/n\), with \(b\le C\le1.01b\) (truncate upper time at 1). A detector appearing in the interval would have all its basis faces present at the upper time and all forbidden faces absent at the lower time. These two sets are disjoint, so the probability is bounded by the associated presence and absence factors. Keep only the candidate prime/value pairs whose forbidden sizes satisfy property 3 and whose forbidden sets avoid the basis. The absence cost per pair is at most \(e^{-bs/(d+1)}\); the number of pairs was bounded in §1 without using any untouched sampled faces.

From (1), choose some \(k\in\{0,\dots,d+1\}\) for which \(k\) tree steps are repeats and \(j_0=d+1-k\) extra basis faces can be marked. Relative to the unrestricted fourth-vertex choices \(n^t\) for the tree, a union over \(k\) repeat positions costs at most
\[
        t^k\big((s+d)/n\big)^k\le(s+d)^{2k}n^{-k}.
\]
Fix a plane preorder to count its choices; the number \(h\) of repeated choices is invariant under sibling ordering. A support node's distinct witness children have distinct new labels beyond its own facet, so dividing by their sibling factorial restores the count of unordered witness trees, even under the repeat condition. The marked positions need not be invariant: we bound each labeled plane encoding satisfying \(h\ge k\) by this union over available marks. At each witness choose a nonempty subset of its \(d\) other facets as support children and order them lexicographically. All codes with repeated witness faces or duplicate support labels are discarded; giving upper bounds by larger collections of mere codes is harmless.

The marked extra faces all have their vertices old within \(S\), so choices and presence give at most \([C s(s+d)/n]^{j_0}\). For the unmarked extra faces, all must contain at least two support facets by the cocycle equation. There are at most \(s n/2\) eligible faces: count incidences with \(S\), each enumerated face using at least two. For any auxiliary \(z>0\), their choices/presences satisfy
\[
 \binom{\lfloor sn/2\rfloor}{j-j_0}(C/n)^{j-j_0}
       \ \le\ z^{-(j-j_0)}\exp(Csz/2).
\]
This is the single coefficient bound for \((1+C z/n)^{\lfloor sn/2\rfloor}\). The actual extra faces must be distinct from each other and the tree for the probability product; our separate choices merely overcount the valid certificates. Together, \(j=s-t\) gives \(z^{-(j-j_0)}=z^{-s}z^t z^{j_0}\). Thus the marked costs and root \(n^d\) choices contribute at most \(n^{-1}(s+d)^{2(d+1)}\max(1,Cz)^{d+1}\) and the tree-face weight changes from \(C^t\) to \((Cz)^t\).

The weighted alternating tree series with support-node variable \(u\) is
\[
          F_{Cz}(u)=u\exp\!\big(Cz[(1+F_{Cz}(u))^d-1]\big):
\]
the binomial factor chooses a subset of other facets as children of a top face; the exponential comes from \(1/b!\) for unordered top children at each support node. As in the sparse-support proof, nonnegativity and height truncation imply
\[
        [u^s]F_{Cz}(u)\le
             y^{1-s}\exp\!\big(Cz[(1+y)^d-1]s\big)
\]
for any \(y>0\). Indeed iterate the fixed-point equation starting at zero at \(u=y\exp(-Cz[(1+y)^d-1])\); the iterates stay in \([0,y]\).

Multiply with the basis-prime factor and the forbidden cost. Summing \(k\le d+1\) gives, up to \(C_d'\,n^{-1}\operatorname{poly}_d(s)\), the exponential factor
\[
 \left(\frac{\sqrt{d+1}}{yz}\,
       \exp\big(Cz[(1+y)^d-1/2]-b/(d+1)\big)\right)^s.
\]
Use \(z=[C((1+y)^d-1/2)]^{-1}\); then \(Cz\) is an absolute constant for our selected \(y\), so the marked prefactor is uniform even at large \(b\). The rate inside the power is
\[
           \eta_d(b,C)=
       \sqrt{d+1}\, e C\,\frac{(1+y)^d-1/2}{y}\,e^{-b/(d+1)}.  \tag{2}
\]
No count by field size or uncounted small support interval remains; the marks paid the root power for every \(s\).

## 3. Constants and simultaneous time bound

In \(d=3\) take \(y=2/5\), whose ratio in (2) is \(561/100\). At \(b=27\), \(C=1.01b\), the coefficient multiplying \(e^{1-b/4}\) is \(305.9694<306\), while \(\sum_{i=0}^{11}(23/4)^i/i!>309\). Hence \(\eta_3<306/309<.995\). In \(d=2\) take \(y=1\), ratio \(7/2\). At \(b=17\), \(C=1.01b\), use \(\sqrt3<7/4\): the coefficient multiplying \(e^{1-b/3}\) is \(<105.2\), while \(\sum_{i=0}^{11}(14/3)^i/i!>106\), giving \(\eta_2<.995\) as well. These comparisons are just rational Taylor lower bounds for the two exponential denominators. In both cases \(b e^{-b/(d+1)}\) decreases beyond the displayed initial \(b\), so (2) remains uniformly below one for all later intervals.

Now sum over \(s\ge1\): each interval has total failure probability \(O_d(1/n)\), with uniform constants. Cover the requested birth-time range by \(O(\log n)\) intervals of multiplicative width 1.01, with the last truncated at 1. The union error \(O_d((\log n)/n)\) tends to zero. This argument does not assume torsion absence is an increasing event, and it makes no claim that 17 or 27 is an optimal cutoff.

The deterministic dimension-three input is the intrinsic balanced private-row obstruction, not the later quadratic-support improvement. The prior comparison for fixed-density odd torsion is in the high-density note: integral hitting-time vanishing at a \((\log n)/n\) scale is different, as is the odd determinantal hypertree group law.
