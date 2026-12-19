# Circular and ordinary chromatic numbers differ for Steiner triple systems

Research candidate, 19 Dec 2026. **Eslahchi–Rafiey's conjecture BCC18.11 (2001) is false.** The 4-chromatic cyclic Steiner triple system of order 25 of de Brandes–Phelps–Rödl has circular chromatic number exactly \(25/8\). There are also 4-chromatic counterexamples of every order \(27\cdot 3^m\), \(m\ge0\), with circular chromatic number at most \(27/7\).

The exact conjecture says \(\chi_c(S)=\chi(S)\) for every STS of order at least 13, where the circular condition on a block requires **some pair** at circular distance at least \(q\) on \(\mathbb Z_p\). See [Cameron's BCC list p. 53](https://webspace.maths.qmul.ac.uk/p.j.cameron/bcc/allprobs.pdf#page=53) and [original journal Problem 402](https://doi.org/10.1016/S0012-365X(02)00826-9). Holroyd's order-seven counterexample, noted there, does not address the conjectured range. The 4-chromatic STSs used below are **prior**, [de Brandes, Phelps and Rödl (1982)](https://doi.org/10.1137/0603023); their corrected starters are recorded by [Burgess et al., Appendix](https://arxiv.org/pdf/2510.05375#page=26) (order-25 starter \(\{1,5,14\}\), not misprinted \(\{1,5,24\}\)). The new assertions are their small circular colourings, the exact circular value at order 25, and the colour-preserving unbounded-order construction.

## 1. The counterexample and its exact value

Develop the four starters
\[
 \{1,2,4\},\quad \{1,5,14\},\quad \{1,6,12\},\quad \{1,8,18\}
\]
by translation in \(\mathbb Z_{25}\). Here and below \(D_p(j)=\min(j\bmod p,-j\bmod p)\), with least nonnegative residues. The four lists of pair distances before colouring are \(\{1,2,3\},\{4,9,12\},\{5,6,11\},\{7,8,10\}\); hence each undirected distance occurs in one starter and development gives an STS. It is the cited 4-chromatic system. Under \(c(x)=12x\bmod25\), the maximum of the three pair distances in the respective starters is \(12,8,10,9\). Translation preserves these maxima, so \(c\) is a \((25,8)\)-colouring.

For a hypergraph on \(n\) vertices with a nonempty edge set and all edges of size at least two, the reduced numerator of its circular chromatic number is at most \(n\); see [Brewster et al., 2009, Corollary 6.7 and Theorem 6.9](https://www.sciencedirect.com/science/article/pii/S0012365X08003701). A quick justification is to select one witnessing pair from each edge, obtaining a graph, and minimize over these finitely many graphs. For a graph, orient each selected pair \(u\to v\) by increasing coordinates in any real circular colouring of circumference \(r\); the constraints are \(1\le x_v-x_u\le r-1\). Their difference-constraint digraph has forward weight \(1\), backward weight \(1-r\), and is feasible iff each directed cycle has nonpositive total weight (use maximum path weights from a common source). If one circumference is feasible, the least for this orientation is the maximum of \(m/k\) over simple directed cycles of length \(m\) with \(k\) backward arcs; all have \(k>0\). Reducing potentials modulo the resulting circumference, then flooring after multiplication by the reduced denominator, gives an integer circular colouring at that fraction. The reduced numerator is at most \(m\le n\).

Any circular colouring of circumference at most 3 rounds to a weak 3-colouring by partition into three half-open arcs of length at most one. Since the system is not 3-colourable, its circular number lies in \((3,25/8]\). If \(p/q>3\) and \(p\le25\), then \(p\ge3q+1\), hence \(q\le8\) and \(p/q\ge3+1/8\). Thus \(\chi_c=25/8\).

## 2. Unbounded orders

The cited 4-chromatic cyclic order-27 system has starters
\[
 \{1,2,4\},\quad\{1,5,12\},\quad\{1,6,18\},\quad
 \{1,7,15\},\quad \{1,10,19\}.
\]
The last starter has orbit length 9 and accounts exactly for distance 9; the others have length 27 and account for the remaining distances once. Under \(x\mapsto 8x\bmod27\) the respective maxima are \(11,7,13,10,9\). This is a balanced \((27,7)\)-colouring (initially one point of each colour).

Suppose such a balanced colouring has \(h\) points of each colour, indexed by \(\mathbb Z_h\). Take three disjoint copies of the STS, retaining all blocks in the copies. Add one cross triple for each pair \((a,i),(b,j)\) in the first two copies, using point \((2b-a+13\bmod27,\ i+j\bmod h)\) in the third. For any two of the three coordinates, the missing one is uniquely recoverable: the relevant colour coefficients \(-1,2\) are units, and the copy indices use a group addition. Thus all cross pairs and all same-copy pairs are covered exactly once. Use the same colour in every copy. If \(D_{27}(b-a)\ge7\), the first pair is valid. Otherwise represent \(b-a\) in \([-6,6]\), so the third colour minus the second has representative \(13+(b-a)\in[7,19]\), also valid. The new colouring is balanced with \(3h\) points of each colour. Copies of the old STS retain the ordinary lower bound 4, and rounding the circular colouring gives 4. Iterate.

**Priority scope.** The exact posed range, not Holroyd's excluded order seven, is disproved. The proposers' [2004 paper, pp. 244–245](https://combinatorialpress.com/article/ars/Volume%20073/volume-73-paper-27.pdf#page=6) establishes equality for certain Bose systems, including orders 15 and 21 and sizes to which their divisibility lift applies, not in general. Targeted searches for the original problem, subsequent hypergraph circular-colouring work, and these two cyclic designs found no earlier counterexample in the posed range. No assertion is made about the smallest counterexample order, or the exact circular value of the iterated order-27 family.

## Optional independent finite verification of the known lower bounds

For either \(n\) and its starters above, let \(T[u,v]\) be the unique completion of a distinct pair. This recurrence enumerates all ordinary 3-colourings modulo renaming colours in first-use order. The vertex choice depends only on the current allowed-set **sizes**, then on vertex number, so it respects that renaming. All attempted branches are necessary; a colour is removed only when it would immediately finish a monochromatic triple.
```python
from itertools import combinations
def check(n, starters):
    blocks = {tuple(sorted((x+i) % n for x in B))
              for B in starters for i in range(n)}
    T = {}
    for B in blocks:
        for a,b in combinations(B,2):
            assert (a,b) not in T
            T[a,b] = T[b,a] = next(x for x in B if x not in (a,b))
    assert len(T) == n*(n-1)
    A = [-1]*n
    visits = 0
    def search(used):
        nonlocal visits
        visits += 1
        best = None
        for a in range(n):
            if A[a] >= 0:
                continue
            banned = {A[b] for b in range(n) if b != a and
                      A[b] >= 0 and A[b] == A[T[a,b]]}
            opts = set(range(3))-banned
            if not opts:
                return False
            if best is None or len(opts) < len(best[1]):
                best = (a,opts)
        if best is None:
            return True
        a, opts = best
        for c in sorted(opts):
            if c > used:
                continue
            A[a] = c
            if search(max(used,c+1)):
                return True
            A[a] = -1
        return False
    return search(0), visits
```
For the displayed \(n=25,27\), the outputs are \((\mathrm{False},27130)\) and \((\mathrm{False},32346)\) respectively; the finite check is not needed if one uses the cited ordinary chromatic bounds.