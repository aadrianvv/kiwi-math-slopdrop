# Exact set reconstruction on the ternary cube

Research manuscript, 17 December 2026. Independently proof-checked here; literature screening is preliminary. Translation-only reconstruction of binary subsets under the additive action of F_3^n. This is the ternary counterpart of Pebody's 2017 binary-cube theorem, with a different effective fibre capacity. No assertion for larger odd primes or ordinary graph reconstruction.

**Theorem.** For n≥2 the reconstruction number is the largest integer k≥3 such that either k=3 or
\[
 4\le k\le n+1,\qquad 3^{n+1-k}\ge \lceil k/2\rceil .
 \tag{1}
\]
For n=1 it is 1. In particular the values at n=2,3,4,5 are 3,3,4,5, and asymptotically it is n−log_3 n+O(1).

## 1. Convention and elementary Fourier preliminaries

For a subset A of a finite group G=F_3^n, its cumulative k-deck is the set of numbers of copies in A of every translate-orbit of subsets of cardinality ≤k, with multiplicity. For a finite nonempty pattern T of distinct offsets the number of translations x with x+T⊂A is its deck entry times |Stab(T)|, so equivalent. Repeated offsets give no new pattern constraints on indicators. For any real-valued f on G write
\[
 C_j(f;t_1,\ldots,t_j)=\sum_{x\in G}\prod_{i=1}^{j}f(x+t_i).
\]
Its Fourier coefficient on the dual group of G^j is |G| times the product of \widehat f(\xi_i) if Σξ_i=0, and zero otherwise, simply by substituting x+t_i. Here \widehat f(\xi)=Σ_x f(x)ω^{-⟨\xi,x⟩}, ω=e^{2πi/3}; normalization constants, independent of f, do not matter. The cumulative deck of an indicator records C_j for j≤k (including all repeats), and conversely. For projected counting functions below we use the analytical moments C_j, not an idempotency assertion for multisets.

For nontranslate sets, the **distinguishing length** is the smallest j where their cumulative decks differ, equivalently where a zero-sum j-tuple of frequencies has unequal product. This exists: the full deck at the common set size contains their translation class; unequal sizes differ at 1. The reconstruction number is the maximum of these distinguishing lengths over nontranslate pairs. A pair with equal decks through k−1 and a difference at k therefore certifies reconstruction number at least k, not k+1.

If two nonempty integer-valued functions have equal moments of degrees 1,2, then the total sums agree and their Fourier supports E and magnitudes agree. On E write \rho(\xi)=\widehat g(\xi)/\widehat f(\xi), with \rho(0)=1 and \rho(-\xi)=\overline{\rho(\xi)}. For an integer-valued function every nonzero scalar multiple of a supported vector is supported (the Galois automorphism ω→ω^a transports the Fourier coefficient). In F_3 the only nontrivial scalar is −1, so this also follows from reality. If moments of degree 3 also agree, the zero-sum triples (\xi,\xi,\xi) imply \rho(\xi)^3=1. Write \rho(\xi)=ω^{\ell(\xi)}, with \ell(0)=0 and \ell(-\xi)=−\ell(\xi). Thus \ell(a\xi)=a\ell(\xi) for a∈F_3. For any zero-sum tuple with all entries supported, its products agree exactly when the sum of the \ell-values is zero. A tuple using an unsupported frequency has both products zero.

If the pair has distinguishing length k≥4, take a minimally violating zero-sum tuple (\xi_1,...,\xi_k) of supported vectors. No proper subfamily is linearly dependent: if Σ a_i\xi_i=0 is a nontrivial relation on a proper subfamily, its nonzero scaled terms still belong to E and their \ell sum vanishes by testing a shorter tuple. Subtract a multiple of that relation from the original all-ones relation to remove one term, obtaining a shorter relation whose \ell sum is unchanged and nonzero. This is impossible. The argument treats zero coefficients by dropping their terms, and either nonzero scalar −1 or 1 by the homogeneity just proved. In particular no zero vector or repeated projective direction occurs in a minimal violating tuple. Hence \xi_1,...,\xi_{k-1} are independent, \xi_k=−Σ_{i<k}\xi_i, and k≤n+1.

Project the two sets by the linear quotient from F_3^n to F_3^d, d=k−1, whose dual embeds the i-th basis vector as \xi_i. Use their integer fibre-count functions f,g, with 0≤f,g≤Q=3^{n−d}. Their Fourier coefficients are precisely the sampled original coefficients, since the functions are pushforwards, so they still first differ at degree k. Translate g so \ell(e_i)=0 for i≤d, preserving their range and moment comparison, and put h=(1,...,1). Then \ell(h)=δ≠0; the negative final tuple atom accounts for the opposite sign, without changing nonvanishing. We use \widehat f(\xi)=Σ_x f(x)ω^{-⟨\xi,x⟩}, so a phase factor ω^{δ} at h corresponds to shifting the sum coordinate s=Σx_i forward by δ.

## 2. Rigid support at a minimum circuit (d≥3)

In this paragraph frequencies and coordinates belong to F_3; values of \ell add in F_3.

If a supported frequency a has some zero coordinate, expanding it along its nonzero coordinate axes is a relation with at most d terms including a; it forces \ell(a)=0. If some nonzero scalar λ occurs in two or more coordinates of a, expanding a as λh plus corrections in the at most d−2 remaining coordinates gives a relation with at most d terms including a, forcing \ell(a)=λδ. Thus a supported frequency with a zero coordinate cannot have any repeated nonzero scalar. The only possible such frequencies other than zero and signed axes are signed differences e_i−e_j. If all coordinates are nonzero then at least one of ±1 repeats (d≥3), and they cannot both repeat because δ≠0. After multiplying by a sign, the frequency is therefore h or h+e_j (the latter changes one coordinate from 1 to 2). On either dense line, \ell(λh)=λδ or \ell(λ(h+e_j))=λδ respectively.

The supported differences form a matching on the d coordinates. Indeed if differences occur on edges i−j and l−j with i,l distinct, use the supported signed differences e_i−e_j,e_l−e_j, whose sum in F_3 is e_i+e_j+e_l. With the remaining d−3 axes, they sum to h, producing a relation of length d with anomalous phase. There is at most one supported exceptional dense line h+e_j: if h+e_i,h+e_j both occur, their sum 2h+e_i+e_j has zero coordinates i,j, can be canceled with d−2 signed axes, and has anomalous phase 2δ≠0. And the exceptional index j is not incident to a difference: the restriction of h+e_j to coordinates j,i is (2,1), a signed copy of e_j−e_i, so that one difference and d−2 axes would cancel it in length d. All relations may use repeated entries when allowed; degrees below k impose their equality just as for distinct patterns.

## 3. Upper bound on the distinguishing length

Group the matching edges into pair blocks and the remaining nonexceptional coordinates into singleton blocks. There is at most one exceptional coordinate, denoted z=x_j when present; when absent omit z. Put s=Σx_i. The Fourier decomposition in §2 has the form
\[
       f(x)=\sum_B F_B(x_B)+W(s,z),\qquad
       g(x)=\sum_B F_B(x_B)+W(s+\delta,z).
       \tag{2}
\]
In each pair block F_B the only nonzero Fourier lines allowed are its two coordinate axes and their difference line. In a singleton F_B the only nonconstant frequency line is that coordinate. All coordinate axes occur, and the optional exceptional axis can be absorbed as part of W (independent of s). The constant term can also be put into W. All these real functions exist by collecting conjugate Fourier terms; the exceptional frequency h+e_j has character ω^{s+z}, so the shift in (2) is exact for every named frequency. The h coefficient of f is nonzero, so W is not constant in s for at least one z (or without a z).

Fix z if used. Since s is surjective in the remaining coordinates, integrality of g−f gives W(s+δ,z)−W(s,z) integral for all s. Thus W(s,z)−W(0,z) is integral for all s. By integrality of f, the sum of the F_B plus the fixed constant W(0,z) is integral on the full product of block coordinates. Therefore all differences within each block F_B are integers: hold all other block inputs fixed and compare two values. In particular its range m_B=max F_B−min F_B is a positive integer because its individual coordinate Fourier line is nonzero.

Let M=Σ_B m_B, L the number of blocks. Choose the simultaneous minimizing and maximizing block assignments, holding z fixed. For their totals s_- and s_+, the two sets {s_-,s_-+δ} and {s_+,s_++δ} meet since they each have two elements of F_3. Comparing f or g at these assignments, select a common W argument from the intersection; their values differ by exactly M. Hence Q≥M≥L. If there are d or d−1 nonexceptional coordinates, each block covers at most two, giving in all cases L≥floor(d/2).

It remains to gain one when L=floor(d/2) and every m_B=1. In this case at least one block B is a pair: d≥3, so without such a pair L would be d or d−1, both bigger than floor(d/2). On each fibre x_i+x_j=t of this pair, the average of F_B is constant: averaging there kills both axes and the difference line, as they are distinct from the sum line in characteristic 3. The pair has just two attained values, differing by 1. Therefore each of its three sum fibres contains both its minimum and its maximum. With this one flexible pair, for each fixed z and each prescribed total s, both simultaneous block extrema are attainable: set all other blocks to the needed extremum, and use the flex pair to set the sum. Pick z where W depends on s. Its range in s is at least 1 by the integrality just proved. Comparing f at the corresponding maximal/block-high and minimal/block-low assignments gives a range at least M+1. Therefore always
\[
                         3^{n+1-k}=Q\ge \lfloor d/2\rfloor+1=\lceil k/2\rceil .
\]

## 4. Matching lower construction: actual sets, not just projected multisets

Fix d=k−1≥3, m=n−d, and 3^m≥ceil(k/2). On the d base coordinates reserve one j, and partition the others into pairs and, if necessary, one singleton. Put s=Σx_i,z=x_j. Use the explicit binary two-coordinate function
\[
 U(x,y)=1_{\{(0,0),(0,1),(1,1)\}}(x,y).
\]
Its Fourier support consists of zero, the two axis lines, and the difference line: x+y is 0,1,2 once each among selected points, while x,y,x−y all have nonuniform counts, so the sum direction vanishes and the other three lines have nonzero coefficients (use 1+ω+ω²=0). Set W(s,z)=U(s,−z), supported on zero, the two axes and the sum line in (s,z) coordinates; as a function of x these are zero,e_j,h,h+e_j. W is the sole dense block. Use a copy of U for each pair and 1_{x_i=0} for the optional singleton. The number of all blocks is 1+ceil((d−1)/2)=ceil(k/2).

Choose that many distinct auxiliary values in F_3^m, one for each block. Define A and B in F_3^d×F_3^m by putting the binary function of the block on its assigned fibre and zero on unused fibres. In B change only W to W(s+1,z). Translation by e_i for any i≠j effects the W phase shift within its own base, so that fibre has the same size in both sets. Nonzero base frequencies belong to exactly one block's support: pair/singleton sparse frequencies use only their own coordinates, and the W nonzero frequencies are the j axis and dense lines, distinct from the others. Thus for every auxiliary dual value the Fourier ratio at nonzero base frequency is exactly 1 on sparse axes/differences, and ω^λ on λh or λ(h+e_j). There is no cancellation for such a frequency since a single block contributes. At base frequency zero, Fourier coefficients are unchanged (all fibre sizes are unchanged); any vanishing there is common.

A zero-sum relation with anomalous Fourier phase has total leading dense scalar λ≠0 in F_3. In unrestricted sparse coordinates i≠j, dense terms contribute λ, so each matching pair requires at least two sparse terms: a nonzero constant pair (−λ,−λ) cannot be a multiple of an axis or of (1,−1). Each singleton outside j requires at least one. This costs at least d−1 sparse terms. If there are at least two dense terms, length is at least d+1. If there is exactly one, it contributes a nonzero entry at j (λ or 2λ), so the j-axis term is also necessary, again giving d+1. These lower counts hold with repeated terms and arbitrary auxiliary frequencies. Thus the sets have equal decks through k−1. They first differ at k: at auxiliary frequency zero take the d axes and −h. All its Fourier coefficients are nonzero and the phase is anomalous. They are not translates (a translation would preserve all decks, or use axes to force its base component zero and then h to contradict).

## 5. Boundaries and prior

For n=1, every size determines one translate class of subsets of F_3, giving reconstruction number 1. For n≥2, any noncollinear triple is not a translate of its negative: a central inversion preserving a three-point set must fix one point and swap the others, putting them on one line. Negation nevertheless preserves the 2-deck, since the oriented pair count is unchanged by negating the displacement. This gives the baseline ≥3 for every n≥2, even if (1) is empty. The cycle argument in §1 ensures any first distinguishing length greater than 3 is ≤n+1; in particular n=2 has exactly 3. Upper and lower for all larger k were proved above. If desired n=0 also has number 1.

The exact comparator is Luke Pebody, [Set Reconstruction on the Hypercube, Discrete Analysis 2017:17](https://arxiv.org/abs/1607.05675), especially Corollaries 5,15,16. It determines the number for F_2^n, where the criterion is 2^(n+1−k)≥k, and supplied the minimal-circuit/fibre strategy. Pebody's [2004 *The Reconstructibility of Finite Abelian Groups*](https://doi.org/10.1017/S0963548303005807) is the general multiset context; his exact odd necklace results concern odd **cyclic** groups. Keleti–Kolountzakis [arXiv:math/0603415](https://arxiv.org/abs/math/0603415) classify 3-deck reconstructibility for cyclic groups; not the setting here. Targeted searches for an all-n ternary exact theorem or an exact odd-prime elementary-abelian set theorem found no overlap. Do not extrapolate our odd-prime result beyond p=3 without separately establishing the sparse/dense support constraints.

A nearby primary result is [Jan Simon, Reconstructing Colourings of Finite Groups (2017), §2.3 Theorem 2.31](https://publications.rwth-aachen.de/record/698365): 3-decks suffice for subsets of finite p-groups with cardinality not divisible by p. Our hard examples have cardinality divisible by 3, and our theorem addresses the worst case over all sizes.

## Appendix. Bounded multiplicities and exact smoke test

This is a consequence of the same proof, not another placement. For analytical cumulative moments of integer functions f:F_3^n→{0,...,M}, M≥1, replace 3^{n+1-k} in (1) by M·3^{n+1-k}. The upper quotient has that fibre-count bound. In the lower construction assign at most M of the \lceil k/2\rceil blocks to each auxiliary class and sum, instead of requiring distinct auxiliary classes. Counts remain in 0,...,M; the argument at every nonzero base frequency is unchanged because it still belongs to exactly one block's Fourier support. The baseline 3 for n≥2 follows from the same binary triangle. For n=1 and M≥2, a permutation of the three distinct values (0,1,2) by reflection keeps the 2-moments and is not a translate; 3-moments suffice by the single-frequency-line argument in §1. For the usual combinatorial multiset deck one may express repetitions using products of falling factorials instead of ordinary powers; the univariate triangular change of basis at each distinct offset, and cumulatively in degree, gives equivalence to these analytical moments. This appendix concerns only bounded integer multiplicities.

The following exact Python/NumPy smoke test builds actual binary sets from §4, computes each Fourier coefficient via its three residue counts (a_0,a_1,a_2) and tests the Fourier phase relation by cyclic shifts of those counts, and uses reachable-sum BFS in F_3^(n+1) to find the first anomalous relation. Counts of equal total have the same coefficient iff the triples agree, since the only linear dependence among 1,ω,ω² is 1+ω+ω²=0. The output was (n,k,nonconstant common Fourier support size,|A|,first length) equal to (4,4,38,18,4), (5,5,42,81,5), (6,6,54,243,6), (7,6,164,243,6).
~~~python
from itertools import product
import numpy as np
for n,k in [(4,4),(5,5),(6,6),(7,6)]:
    d,m=k-1,n-k+1
    V=np.array(list(product(range(3),repeat=n)),dtype=np.int16)
    pts,aux=V[:,:d],V[:,d:]
    s,z=pts.sum(axis=1)%3,pts[:,0]
    labels=list(product(range(3),repeat=m))
    U=lambda x,y: ((x==0)&((y==0)|(y==1)))|((x==1)&(y==1))
    fibre=lambda c: (aux==c).all(axis=1)
    A=fibre(labels[0])&U(s,-z%3)
    B=fibre(labels[0])&U((s+1)%3,-z%3)
    for i in range(1,d,2):
        u=U(pts[:,i],pts[:,i+1]) if i+1<d else pts[:,i]==0
        block=fibre(labels[(i+1)//2])&u
        A|=block
        B|=block
    phased=[]
    for xi in V:
        a=np.bincount((V[A]@xi)%3,minlength=3)
        b=np.bincount((V[B]@xi)%3,minlength=3)
        if np.all(a==a[0]):
            assert np.all(b==b[0])
            continue
        assert a.sum()==b.sum()
        phases=[j for j in range(3) if np.array_equal(np.roll(a,-j),b)]
        assert len(phases)==1
        if np.any(xi) or phases[0]:
            phased.append((*map(int,xi),phases[0]))
    ext=np.array(list(product(range(3),repeat=n+1)),dtype=np.int16)
    powers=3**np.arange(n,-1,-1,dtype=np.int32)
    transitions=np.array([((ext+q)%3)@powers for q in map(np.array,phased)])
    reached={0}
    steps=0
    while 1 not in reached and 2 not in reached:
        steps+=1
        reached|=set(transitions[:,list(reached)].flat)
    print(n,k,len(phased),int(A.sum()),steps)
    assert steps==k
~~~
