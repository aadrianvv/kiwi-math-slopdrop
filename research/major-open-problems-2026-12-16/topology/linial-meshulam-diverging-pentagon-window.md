# The diverging pentagon window

**Theorem.** Fix \(d\ge3\), and let \(c_n\to\infty\) with
\[
           \mu_n=\frac{n^{d-2}c_n^5e^{-5c_n}}{10(d-2)!}
                            \ \longrightarrow\ \infty.
\]
At deterministic density \(c_n/n\) in \(Y_d(n,c_n/n)\), let \(T\) be the integral homology torsion and \(r_2=\dim_{\mathbb F_2}(T/2T)\). Then
\[
          \frac{r_2}{\mu_n}\longrightarrow1\quad\text{in }L^1,
    \qquad
          \mathbb E[\log|T|-r_2\log2]=o(\mu_n).                 \tag{1}
\]
The densities \(c_n\) can be arbitrarily slowly diverging. This connects the fixed-density rank law and the terminal window but claims neither exact elementary-two torsion here nor the law of fluctuations. The bounded-\(\mu_n\) terminal result is separate.

Use the primitive all-prime-power estimate and geometry of [the fixed high-density theorem](linial-meshulam-fixed-high-density-all-d-rank.md), and the terminal protected-site construction. Write \(c=c_n\) below. The condition on \(\mu_n\) yields \(5c\le(d-2)\log n+5\log c+O(1)\). It first gives \(c=O(\log n)\), by absorbing \(\log c=o(c)\), and substituting this back gives \(c\le((d-2)/5)\log n+O(\log\log n)\).

## 1. Negligible nonpentagonal supports and log defect

The marked tree count (2) in the fixed high-density proof is used with its explicit prefactor. At most \(m\) marked old-label extras cost \((c/n)^j\), one appearance each, with \(j\le m\). The unmarked-basis coefficient bound and node weights use \(u=1/[c(2^d-1/2)]\); the additional factor \(u^{j_0}\) from marked extras within the basis is at most 1. Repeated-label factors, number of placements and the Smith-kernel bound supply only a polynomial in support size with constants depending on \(d,m\). Thus the first moment for total support sizes of minimum primitive detectors of size \(s\ge S\) with \(m\) marks is bounded by
\[
 C_{d,m}(1+c)^m n^{d-m}
            \sum_{s\ge S}\operatorname{poly}_{d,m}(s)
               [\sqrt{d+1}\,e\,c(2^d-\tfrac12)e^{-c/(d+1)}]^s .
\]
This holds for the whole growing range with no density-dependent prefactor concealed. Take a fixed integer \(S>5(d+1)\). For \(m=2\), dividing by \(\mu_n\) gives \(O_{d,S}(c^{S-3}e^{-c(S/(d+1)-5)})=o(1)\); for \(m=3\) the extra factor \(n^{-1}\) and at most one more power of \(c\) still give \(o(1)\).

For a bounded support \(s<S\) with \(f\) touched tops on \(v\) labels, require all \(f\) tops and forbid the \(s(n-v)\) potential one-support-row tops using an outside label. These singleton requirements are pairwise distinct and disjoint from the \(f\) presences. Its expected count divided by \(\mu_n\) is at most
\[
   O_{d,S}\big(n^{v-f-(d-2)}c^{f-5}e^{-c(s-5)}\big).
\]
Here \(f\) is bounded as a function of \(d,S\), and \(O_{d,S}(c/n)\) in the exponent was absorbed into the constant. Every detecting support has \(s\ge5\): full rational rank and the ear argument give \(v\le s+d-2\), and for \(s\le4\) all columns are on at most \(d+2\) labels. Pad them into the oriented boundary of a simplex on \(d+2\) labels, whose transposed facet-incidence matrix is graph incidence and is totally unimodular. No finite relative torsion detector is possible there. If \(f\ge v-d+3\), the displayed bound is \(o(1)\), even at \(s=5\), since \(c=O(\log n)\). Otherwise \(s=f=v-d+2\); when \(s\ge6\) the factor \(c^{s-5}e^{-c(s-5)}\) tends to zero. The only remaining type consists of the five private rows coning a bare pentagonal Möbius seam, and all other tops touching its private rows are absent.

This gives an \(o(\mu_n)\) bound in expectation on the total support sizes of all other minimum-detector types. In the primitive exceptional modes (odd \(p^k\) or \(2^k\ge4\)), even the pentagonal type is impossible. The fixed theorem's relative square-basis determinant bound controls the sum of all weighted primitive-layer dimensions by a constant times the sum of their support sizes. Thus the log defect in (1) is \(o(\mu_n)\) in expectation. The minimum-mod-two detector spanning argument gives the upper bound \(r_2\le X_n+E_n\), where \(X_n\) counts protected pentagonal sites and \(\mathbb E E_n=o(\mu_n)\).

## 2. Protected pentagonal concentration and independent validation

Each site has five required tops on \(d+3\) labels, five private rows and \(5(n-d)-10\) prohibited faces. Thus \(\mathbb E X_n\sim\mu_n\), by the same labeled-site formula as the terminal theorem and \(c=O(\log n)\). Two sites with vertex-disjoint labels use disjoint clocks. For any compatible ordered overlapping pair of distinct sites, let \(k\) be its common labels, \(j\) its common required tops and \(r\) its common private rows. Its expected count for a fixed overlap type is at most
\[
                  O_d(\mu_n^2 n^{-k+j} c^{-j}e^{cr}).           \tag{2}
\]
Indeed presences are required once per top, and the union of prohibited faces has \((10-r)n-O_d(1)\) faces. A common private row has the same two allowed required tops in both sites (or there is a conflict), so when \(j=0\) also \(r=0\). For \(j>0\) strict proper-subfamily overlap of the naked pentagons gives \(k-j\ge d-1\); full equality of five required tops is the same recovered site and is excluded. Given \(\mu_n\to\infty\), (2) is \(o(\mu_n^2)\) for every overlap type: for \(j=0\) use \(k\ge1\); for \(j>0\) use \(e^{cr}\le e^{5c}=n^{d-2}c^5/[10(d-2)!\mu_n]\). The diagonal is negligible too. Hence \(X_n/\mu_n\to1\) in \(L^2\).

Discard both sites in every protected pair with \(k\ge d-1\). Their expected number is \(o(\mu_n)\), stronger than the second-moment requirement: dividing (2) by \(\mu_n\) and using the definition of \(\mu_n\) gives
\[
                 O_d(n^{-1}c^{5-j}e^{-c(5-r)}),
\]
since \(k-j\ge d-1\) also for these \(j=0\) conflicts. This tends to zero uniformly over the finitely many overlap types. Also discard sites touching either of two fixed reserved anchors; that costs \(O(\mu_n/n)\) in expectation.

For each remaining site alternate signs around the five required tops, canceling four private coefficients and leaving a single private row \(e\) with coefficient two. Write the signed seed boundary as \(2e+B\), and write \(x=e-\alpha*\partial e\), \(w=B+2\alpha*\partial e\), with the first reserved anchor \(\alpha\) and cone vertex \(\beta\) for \(w\). Every fixed candidate top in the cone \(\beta*w\) contains no private row. For each of the five private rows delete deterministically one vertex of the row outside this candidate top. The induced random complex on the other \(n-O(1)\) vertices at any fixed earlier large density \(c_0/n\) has all its clocks independent of this site's required presences and complete private prohibitions at \(c_n/n\). The candidate remains, and ordinary rational-shadow density at dimension \(d\) validates it with probability \(1-o_{c_0}(1)-o_n(1)\): for instance compare monotonically to the exactly \(c_0/2\) model on the induced vertex set, and then take \(c_0\to\infty\). This is a fixed-label conditional statement given the site's protection; it is not conditioning on which sites later survive conflict pruning. A finite union over cone tops and a first moment over all protected sites cost \(o(\mu_n)\) failed validations in expectation, by first making \(c_0\) large.

If all cone tops validate, \(w\) lies in the rational boundary span, so \(x\) represents integral torsion and its site character evaluates one on it. It need not have order exactly two. Other chosen sites evaluate zero on \(x\): their private row sets contain no reserved anchor and share fewer than \(d-1\) labels with this site, while the only non-anchor row in \(x\) is \(e\). Hence these classes give identity pairings in \(T/2T\); the lower bound is \(r_2\ge X_n-E'_n\) with \(\mathbb E E'_n=o(\mu_n)\). Together with \(X_n/\mu_n\to1\) and §1 this proves (1).

The normalization is the growing mean from the [all-dimensional terminal law](linial-meshulam-last-torsion-all-d.md); the proof here treats the diverging-mean side, not an extrapolation from its finite Poisson limits. Only [Linial–Peled's rational shadow theorem](https://arxiv.org/pdf/1410.1281#page=4) is needed in the validation.