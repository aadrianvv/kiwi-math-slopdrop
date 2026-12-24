# No finitely observable invariants on the rotations of a fixed compact connected abelian group

A companion to the Baire-category answer to [Gutman–Hochman (2008), §5, first question](https://arxiv.org/pdf/math/0608310#page=19). The question itself is about the circle. The argument actually reaches a fixed compact connected group, with the same binary generating partition working for all rotation parameters.

**Theorem.** Fix a compact connected metrizable abelian group \(G\) with Haar probability \(\mu\). Let \(\mathcal C_G\) be the class of all stationary processes obtained from finite generating partitions of translations \(x\mapsto x+a\) having dense orbit in \(G\). Every finitely observable isomorphism invariant on \(\mathcal C_G\) is constant. This holds on solenoids and countably infinite tori as well as finite-dimensional tori. It is not a theorem for an arbitrary fixed disconnected compact group. [Gutman–Hochman, Theorem 4.4](https://arxiv.org/pdf/math/0608310#page=17) prove constancy on the *whole* class of Kronecker systems. Their hypothesis demands convergence on that larger class and does not entail the fixed-group statement here.

If \(G\) is trivial there is nothing to prove. Otherwise the dual \(\widehat G\) is countable (the characters are orthonormal in separable \(L^2(G)\)), every nontrivial character has image the entire circle by connectedness, and Haar measure is nonatomic.

## 1. One common binary generator

In the measure algebra of \(G\), metrized by \(\mu(A\triangle B)\), for each \(\chi\in\widehat G\setminus\{1\}\) consider the open set
\[
  \mathcal U_\chi=\{A:\ \widehat{\mathbf1_A}(\chi)\ne0\}.
\]
The coefficient is continuous in the measure-algebra metric, since the character is unit magnitude. The set is dense: if the coefficient at \(A\) is zero, choose an arbitrarily small positive-measure set \(B\) entirely in \(A\) or entirely in its complement, on which the values of \(\overline\chi\) lie in a fixed sector of opening less than \(\pi\). Such a set exists by taking one of finitely many sectors with positive intersection with the desired side and using nonatomicity. Rotating that sector to the right half-plane shows \(\int_B\overline\chi\,d\mu\ne0\). Removing or adding \(B\) changes the zero coefficient and moves \(A\) by \(\mu(B)\). The measure algebra is complete: any Cauchy sequence admits a subsequence with summable successive symmetric differences, whose indicators converge almost surely and in \(L^1\). Baire category thus gives a single \(A\in\bigcap_{\chi\ne1}\mathcal U_\chi\), necessarily nontrivial modulo null sets.

For a dense generator \(a\), the character values \(\chi(a)\) are distinct, since a character equaling 1 at \(a\) equals 1 on the dense cyclic subgroup. The averages
\[
  \frac1N\sum_{j=0}^{N-1}\overline{\chi(a)}^{\,j}\mathbf1_A(\,\cdot+ja)
      \longrightarrow \widehat{\mathbf1_A}(\chi)\chi
       \quad\text{in }L^2(G)
\]
follow from the mean ergodic theorem, or by Fourier expansion. Thus the sigma field of the nonnegative-time name under the partition \(\{A,A^c\}\) contains every character modulo null sets: its \(L^2\) space is closed and contains all these averages. The characters span \(L^2(G)\), so the partition generates for every parameter at once. There is no requirement that \(A\) have regular topological boundary.

## 2. Parameter regularity and same-group factors

The set \(D\) of dense generators in \(G\) is the \(G_\delta\)
\[
 D=\bigcap_{\chi\ne1}\{a:\chi(a)\ne1\}.
\]
For the reverse implication in this description, a proper closed subgroup has a nontrivial character of its quotient, giving a character trivial along that subgroup. In particular \(D\) is Polish, and it is nonempty since the excluded kernels are Haar-null and there are countably many. Translation of a fixed \(L^1(G)\) function is continuous in \(L^1\), by approximation by continuous functions and translation invariance of the norm. It follows that each finite-name distribution from the fixed partition is continuous in \(a\): couple the starting point by common Haar measure and bound the disagreement probability by \(\sum_{j<n}\|\mathbf1_A(\cdot+ja)-\mathbf1_A(\cdot+jb)\|_1\).

If \(J\) is finitely observable with values in a metric space and \(h\) is bounded continuous real-valued, the expectation under Haar of \(h\) applied to each finite estimate is consequently continuous in \(a\in D\). The estimates converge in probability to \(J(T_a)\) for this generating presentation, hence the expectations converge pointwise to \(F(a)=h(J(T_a))\). So \(F\) is Baire class one.

Multiplication by every positive integer \(m\) is onto \(G\): otherwise the proper compact subgroup \(mG\) would be killed by a nontrivial character of \(G\), requiring that character to take values among the \(m\)-th roots of unity, whereas \(G\) is connected. Thus \(ma\in D\) for all \(a\in D\), and multiplication is a Haar-preserving factor map \(T_a\to T_{ma}\). The translations are isometries for a compatible invariant metric, so have zero entropy. The factor extension therefore has zero relative entropy and the restriction of the scheme to the two full generating-presentation classes satisfies [Gutman–Hochman, Theorem 3.1](https://arxiv.org/pdf/math/0608310#page=12). It yields \(F(a)=F(ma)\). The positive multiples of each generator are dense in \(G\) and lie in \(D\), so any point of continuity of \(F\) (which exists for Baire-one functions on a Polish space) has the same value as every \(a\in D\). Finally choose a bounded continuous scalar separator of any two purported distinct values of \(J\). This proves the theorem.
