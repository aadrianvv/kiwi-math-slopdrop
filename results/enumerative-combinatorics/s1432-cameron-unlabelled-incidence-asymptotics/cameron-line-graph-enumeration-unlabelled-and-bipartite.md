# Bipartite line graphs and the Cameron–Prellberg–Stark incidence-matrix asymptotics

Let \(B_n\) be the \(n\)-th Bell number and let \(w_n=W(n)>0\), so \(w_ne^{w_n}=n\). Count line graphs of finite simple root graphs. A label on a line graph vertex means a label on a root edge, not on a root vertex. Let \(U_n\) count unlabelled line graphs on \(n\) vertices, and \(L_n^{\mathrm{bip}},U_n^{\mathrm{bip}}\) count labelled and unlabelled line graphs of bipartite roots. Then
\[
\begin{aligned}
U_n &\sim \frac{B_{2n}}{2^n n!}\exp\!\left(-\frac12w_{2n}-\frac14w_{2n}^2\right),\\
L_n^{\mathrm{bip}} &\sim \tfrac12 B_n^2\exp(-w_n^2/2),\\
U_n^{\mathrm{bip}} &\sim \frac{B_n^2}{2n!}\exp(-w_n^2/2).
\end{aligned}
\tag{1}
\]
In particular dividing the labelled answer by \(n!\) gives the unlabelled equivalent in both classes, but this does not follow merely from typical asymmetry.

The two bipartite equivalents address the second class in [Cameron’s 1995 BCC Problem 15.18 (DM288), original problem list p. 28](https://webspace.maths.qmul.ac.uk/p.j.cameron/bcc/allprobs.pdf#page=28), not its separate part on permutation graphs. [Cameron–Prellberg–Stark, Theorem 1](https://webspace.maths.qmul.ac.uk/p.j.cameron/preprints/cover.pdf#page=2) already counted labelled ordinary line graphs, and [Cameron’s problem page](https://webspace.maths.qmul.ac.uk/p.j.cameron/pjcatbcc.html) records this explicitly. The first equivalent is a **credited consequence** of Wright’s unlabelled-root asymptotics, not claimed as new: [Wright, *The number of unlabelled graphs with many nodes and edges* (1972), Theorems 3 and 5, p. 1033](https://doi.org/10.1090/S0002-9904-1972-13097-0) gives the asymptotic number of ordinary unlabelled roots at saturation, i.e. the count up to isolated vertices. Whitney's theorem transfers that to line graphs as in §4. Our ordinary-root argument is included only as an alternate derivation parallel to the bipartite proof. [Pittel, Theorems 2–3](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v7i1r5/pdf#page=8) already evaluated the exact sum and the sharp probability of the discrete meet of two independent uniform set partitions. [Canfield, Theorems 1 and 3](https://doi.org/10.37236/1559) treats the exact partition enumerations and refined unrestricted join probability. Those results are credited; the rare-event-conditioned bipartite connectivity, negligible nonidentity Burnside terms in the bipartite model and uncoloured bipartite division are the additional steps. They also give the sharp fully unlabelled incidence-matrix asymptotics and settle the transpose-negligibility assertion in [Cameron–Prellberg–Stark, *Asymptotics for Incidence Matrix Classes* (2006), §4, published p. 13](https://webspace.maths.qmul.ac.uk/t.prellberg/papers/pub051.pdf#page=13); see §5. Focused searches for the same bipartite equivalents, including Kiwi and Cinna, did not locate them.

## 1. Identity terms and saddle bounds

For ordinary roots set
\[
 I_n=\sum_{f\ge0}\frac1{f!}\binom{\binom f2}{n},\qquad
 J_n=\frac{B_{2n}}{2^n n!}.
\]
For bipartite roots with ordered left and right vertex classes set
\[
 I_n=\sum_{f,g\ge0}\frac1{f!g!}\binom{fg}{n},\qquad
 J_n=\frac{B_n^2}{n!}.
\]
Use the notation for the model specified at each step. These are sums over **simple edge sets on labelled root vertices**, allowing isolates at this stage; the factorial weights and later Burnside operation remove the root labels. No edge labels appear in the binomial coefficients.

For integers \(m\ge0\), let \(F_m\) have distribution \(e^{-1}f^m/(B_m f!)\) on \(f\ge0\) (use \(0^0=1\)). This is the auxiliary box variable in [Stam’s urn construction](https://doi.org/10.1016/0097-3165(83)90009-2). For \(m\to\infty\), its saddle is \(x_m=m/w_m\); the interval \(|f-x_m|\le x_m m^{-1/4}\) has probability \(1-O(e^{-c\sqrt m})\), and the largest atom is \(O(\log m/\sqrt m)\). Here are direct details. Stirling’s estimate makes the unnormalized mass at \(f\ge1\) comparable to \(f^{-1/2}\exp H(f)\), with \(H(u)=m\log u-u\log u+u\). Its derivative vanishes at \(x_m\). On \([x_m/2,2x_m]\), \(-H''\asymp m/x_m^2\); the sum over \(|f-x_m|\le x_m/\sqrt m\) is at least \(c x_m^{1/2}e^{H(x_m)}/\sqrt m\). This bounds the largest atom there and exponentially suppresses the stated moderate tail. Outside that doubled interval the endpoint loss is at least \(c m\), and the concavity-derived endpoint slopes, of magnitude at least \(c\log x_m\), dominate the further tails by geometric series. Also, for an integer \(q\ge1\),
\[
 \big(\mathbb E F_m^q\big)^{1/q}
 = (B_{m+q}/B_m)^{1/q}\le m+q,
\tag{2}
\]
since inserting a new element gives \(B_{j+1}\le(j+1)B_j\). The saddle implies \(B_{m+1}/B_m=\mathbb EF_m\ge c m/\log(m+1)\) for \(m\ge1\) (decrease \(c\) for bounded \(m\)).

Under the ordinary saddle \(f=F_{2n}\), write \(\binom{\binom f2}{n}=(f^2/2)^n p_n(f)/n!\). The factor \(p_n(f)\) lies in \([0,1]\) and
\[
 p_n(f)=(1-1/f)^n\prod_{j=0}^{n-1}\left(1-\frac{j}{\binom f2}\right)
 =\exp\big(-w_{2n}/2-w_{2n}^2/4+o(1)\big)
\]
uniformly in the saddle interval; the product formula is needed only where the cell count is at least \(n\). The logarithmic expansion has errors \(O(n/f^2+n^3/f^4)\), besides replacing the saddle \(f\). For bipartite roots take independent \(f,g\sim F_n\) and write \(\binom{fg}{n}=(fg)^n p_n(f,g)/n!\). The factor is \((fg)_{\underline n}/(fg)^n=\exp(-w_n^2/2+o(1))\) uniformly on the two saddles, by expanding the analogous product. Thus, with
\[
 \phi_n=
 \begin{cases}
  e^{-w_{2n}/2-w_{2n}^2/4}, &\text{ordinary},\\
  e^{-w_n^2/2}, &\text{bipartite},
 \end{cases}
\qquad
 I_n\sim
 \begin{cases}
  e J_n\phi_n, &\text{ordinary},\\
  e^2 J_n\phi_n, &\text{bipartite}.
 \end{cases}
\tag{3}
\]
All saddle complements have negligible relative mass because \(p_n\le1\) and the tail is \(e^{-c\sqrt n}\), much smaller than \(\phi_n=e^{-O(\log^2 n)}\). The bipartite probability here is Pittel’s exact asymptotic; we retain the saddle proof for the uniform estimates below.

## 2. Nonidentity Burnside terms are negligible

Let an unlabelled root always mean a graph with **no isolated vertices**, and in the bipartite model preserve the two class names. To compute \(e\) times its count (or \(e^2\) in the bipartite model), sum Burnside terms over all possible labelled ground sizes, divided by their factorials, and allow isolated vertices only if they are fixed by the permutation. Indeed, for a nonisolated graph on \(k\) vertices, adding \(j\) isolated fixed vertices introduces a factor \(1/j!\) after choosing the \(k\) occupied labels; summing gives \(e\). With two named classes the factors are independent. This identity avoids counting spurious automorphisms of many empty boxes. The identity term in this sum is precisely \(I_n\) in (3).

For an invariant edge set let \(s\) be the number of occupied edges having a moved endpoint. Every moved vertex must be incident with at least one such edge, so there are at most \(2s\) moved vertices in total; a nonidentity term has \(s\ge1\). Fix the permutation cycle types, with respectively \(f\), or \(f,g\), fixed points; in the ordinary model set \(g=0\) in the following bounds. All edges between fixed vertices can be chosen freely; they contribute the corresponding binomial coefficient from §1 with \(m=n-s\). Occupied edges touching moved vertices must be a union of full edge orbits. In the bipartite case every such orbit has length at least two. In the ordinary case the only singleton orbits there are the edges internal to vertex-transposition cycles: there are at most \(s\) of these and choosing any subset costs at most \(2^s\). Other occupied orbits have length at least two.

In either model the number of available edge orbits touching moved vertices is at most the number of such possible edges, at most \(C s(f+g+s+1)\). Choose at most \(\lfloor s/2\rfloor\) nonsingleton orbits. The resulting number of choices, including the possible ordinary singleton edges, is at most
\[
  \big(C(f+g+s+1)\big)^{s/2}.
\tag{4}
\]
For example if the number \(M\) of available nonsingleton orbits is at least \(\lfloor s/2\rfloor\ge1\), sum \(\binom M j\le(eM/j)^j\) up to this endpoint and absorb the factor \(s+1\) and \(2^s\) into the absolute \(C\); if \(M<\lfloor s/2\rfloor\) use \(2^M\). The case \(s=1\) follows directly. The bound ignores the exact size \(s\) when this can only increase the count.

After dividing by the factorial of the ground size, a permutation with \(f\) fixed points and \(a_i\) cycles of length \(i\ge2\) has cycle-type weight \(f!^{-1}\prod_{i\ge2}(i^{a_i}a_i!)^{-1}\). The weights without \(f!^{-1}\), summed at each specified moved vertex count, are at most \(1\), since they give the fraction of permutations of that many vertices with no fixed point. In the bipartite case use the product of the two weights. Hence the choices of moved cycle types when summed contribute at most \((2s+1)^2\). The remaining sum over \(f,g\) (one variable in the ordinary case) is bounded by inserting (4) into the \(I_m\) sum. Equivalently it is bounded by a constant times
\[
 (2s+1)^2 J_m\,
 \mathbb E\big[(C(F+G+s+1))^{s/2}p_m\big],
\tag{5}
\]
where the appropriate box variables are \(F=F_{2m},G=0\) or independent \(F_m,G_m\). The factor \(p_m\) is the same identity factor from §1; for \(m=0\) take it to be 1. By (2) and the triangle inequality in \(L^q\), the expectation without \(p_m\) is at most \((C'n)^{s/2}\), by increasing the exponent of the norm to an integer when necessary. The same moment bound holds for the doubled power in a Cauchy–Schwarz estimate.

The consecutive ratios of the two types of \(J\) satisfy
\[
 \frac{J_{j-1}}{J_j}\le \frac{C\log^2(j+1)}j \qquad (j\ge1)
\]
by the Bell ratio at the end of §1. Since \((n)_{\underline s}\ge(n/e)^s\) (the geometric mean of the \(s\) largest integers in \([n]\) is at least that of all \(n\)), we obtain \(J_{n-s}/J_n\le(C\log^2 n/n)^s\) uniformly in \(1\le s\le n\). Thus for \(s\ge4\log n\) the sum of (5), divided by \(J_n\), is at most
\[
 \sum_{s\ge4\log n} C(2s+1)^2
             \left(\frac{C\log^2 n}{\sqrt n}\right)^s
 = \exp(-(2-o(1))\log^2 n)=o(\phi_n).
\]
Constants in these sums are uniform, and enlarging the summation to integer \(s\) beyond \(n\) only increases the upper bound.

For \(s<4\log n\), put \(m=n-s\). On the saddle the factor \(p_m\le(1+o(1))\phi_n\) uniformly, because \(w_m-w_n=O(\log n/n)\) for such \(s\), and the analogous comparison holds for \(w_{2m}\) and \(w_{2n}\). Off the saddle Cauchy–Schwarz and the doubled moment bound cost \((C'n)^{s/2}e^{-c\sqrt n/2}\), which is \(o((C'n)^{s/2}\phi_n)\) uniformly. Hence summing (5) in this range gives
\[
 O(J_n\phi_n)
 \sum_{s\ge1}(2s+1)^2
              \left(\frac{C\log^2 n}{\sqrt n}\right)^s
 =o(J_n\phi_n).
\]
This proves nonidentity negligibility without an interchange between rare symmetry and edge-label counts. Combining with (3), the numbers of unlabelled ordinary roots and named-class bipartite roots without isolates are respectively \((1+o(1))J_n\phi_n\) in their models. The argument also shows that for any isomorphism-invariant property of these roots, the difference between its full Burnside sum and its identity contribution is bounded by the same \(o(J_n\phi_n)\).

## 3. Bipartite connectivity and unequal part sizes, even after simplicity

Two ordered set partitions of the \(n\) edge labels specify the two sides of a bipartite root. The common block intersections have size at most one precisely when the root is simple. This gives a bijection with named-class bipartite edge-labelled roots without isolates: a vertex is recovered from its class and its nonempty set of incident edge labels. The number \(T_n\) of these roots is \(e^{-2}n! I_n\), or \((1+o(1)) B_n^2\phi_n\), by choosing labelled root boxes, giving selected cells the \(n!\) edge labellings, and deleting empty boxes as in §2. The distribution of box counts \(f,g\) of this model is the independent Stam law tilted by \(p_n(f,g)\). Section 1 shows it is at total-variation distance \(o(1)\) from the independent law, with both box counts in their saddle intervals with high probability. Given \(f,g\), the \(n\) occupied cells are a uniform \(n\)-subset of a rectangle of size \(M=fg\).

We claim the nonisolated graph is connected with high probability, uniformly over those box counts. If it is not, some component has \(a,b\ge1\) vertices in the respective classes, with \(t=a+b\le(f+g)/2\). There are \(a(g-b)+(f-a)b=:X\) possible edges crossing its cut. A specified spanning tree on these vertices appears with probability at most \(p^{t-1}\), \(p=n/(fg)\). Given it appears, avoiding all crossing edges has probability at most \(\exp(-(n-t+1)X/(fg))\), by the elementary product for sampling without replacement; if this avoidance is impossible the probability is zero. For \(t=2\), the union bound for isolated edges is at most \(n\exp(-(n-1)(f+g-2)/(fg))=O(w_n^2/n)\). For \(t\ge3\), put \(S=a/f+b/g\le1+o(1)\). Then \(X/(fg)=S-2(a/f)(b/g)\ge S(1-S/2)\), so \((n-t+1)X/(fg)\ge .45w_n t\) for all sufficiently large \(n\), uniformly. Here \(S\ge(1-o(1))t/x_n\) and \(t/n=O(1/w_n)\).

For each split \(a+b=t\), the number of choices of vertices and a spanning tree is at most
\(\binom f a\binom g b t^{t-2}\le(C x_n)^t/t^2\), using Cayley’s count, \(a!b!\ge(t/(2e))^t\), and \(f,g\le(1+o(1))x_n\). Summing the probability bounds over \(t\ge3\) gives at most
\[
 p^{-1}\sum_{t\ge3}(C w_n)^t e^{-.45w_n t}=o(1).
\]
The factor \(t-1\) for the splits has already been absorbed in this bound. Thus conditional connectivity holds despite the small probability of a discrete meet. It applies also to the identity measure \(I_n\); §2 makes the disconnected unlabelled named-class contribution negligible.

We also need unequal occupied class sizes for the unlabelled count. On the saddle, the expected number of empty boxes in the first class is at most \(f(1-1/f)^n\le f e^{-n/f}=O(1)\) and likewise on the right, by the same sampling-without-replacement bound. The sum of empty counts is at most \(2\log n\) with probability \(1-o(1)\). Because \(\sup_k\Pr(F_n=k)=O(\log n/\sqrt n)\), the independent box counts are within \(2\log n\) of each other with probability \(o(1)\), and so are the tilted counts by total variation. Equal *occupied* part sizes therefore have probability \(o(1)\) under the identity measure. Again §2 transfers this to the unlabelled named-class count.

## 4. From root graphs to line graphs

For a bipartite root, every maximal clique of size at least two in its line graph is the set of incident edges at one vertex of degree at least two of the root. Indeed pairwise incident edges with no common vertex would form a triangle, impossible in a bipartite graph. An edge in only one such clique has a private leaf endpoint; an edge in none is an isolated-edge component of the root. This reconstructs the root without isolated vertices from the line graph, preserving the edge labels if present.

For a connected edge-labelled bipartite root with at least two edges, an automorphism fixing all edge labels is the identity: a shared endpoint of two distinct edges is fixed, and propagation along a connected graph fixes each vertex. There are exactly two ways to assign names to the bipartition classes, giving two distinct ordered partition pairs. All connected roots therefore contribute \(T_n(1+o(1))/2\) labelled line graphs, and disconnected line graphs are no more numerous than disconnected ordered-class roots, which are negligible by §3.

For unlabelled bipartite roots restricted to connected ones, forgetting the two class names has fibers of size two unless a root automorphism interchanges the classes. Such an automorphism requires equal occupied class sizes, which are negligible by §3 including its Burnside transfer. Disconnected roots without class names are also no more numerous than disconnected roots with named classes. This gives the third equivalent of (1).

For ordinary roots, apply Whitney’s connected line-graph theorem componentwise. With isolated root vertices removed, the only nonisomorphic connected roots of the same line graph are \(K_3\) and \(K_{1,3}\); the line graph of each is \(K_3\). Choose \(K_{1,3}\) as canonical in every such component. The discarded unlabelled roots contain a \(K_3\) component; deleting one copy injects their types into all unlabelled ordinary roots with \(n-3\) edges. They are negligible by (3) and §2 at the two sizes (the fixed-shift \(J\)-ratio tends to zero and \(\phi_{n-3}/\phi_n\to1\)). This proves the first equivalent of (1). Its \(n!\)-multiple agrees with the labelled ordinary formula of Cameron–Prellberg–Stark; the derivation of the ordinary unlabelled equivalent here is alternate to Wright plus Whitney, as explained above.

## 5. The fully unlabelled incidence classes and all four transpose ratios

Use the notation of [Cameron–Prellberg–Stark, *Asymptotics for Incidence Matrix Classes*, §§1, 4, 7](https://webspace.maths.qmul.ac.uk/t.prellberg/papers/pub051.pdf). The class \(F_{0j0l}(n)\) identifies row and column permutations separately; repeated rows are permitted exactly when \(j=1\), and repeated columns exactly when \(l=1\). Zero rows and columns are always forbidden. These are exactly bipartite root graphs with named classes and no isolates, plus the indicated restrictions on repeated neighbourhoods. Thus
\[
F_{0101}(n)\sim F_{0001}(n)\sim F_{0000}(n)
\sim \frac{B_n^2}{n!}e^{-w_n^2/2}.
\tag{6}
\]
Indeed \(F_{0101}\) is the root count of §2. Forbidding repeated rows or columns does not change the equivalent: transposing a pair of equal nonzero rows within the row class, or a pair of equal nonzero columns within the column class, gives a nonidentity class-preserving automorphism. Each root with a nonidentity automorphism contributes \(1-1/|\operatorname{Aut}_{\rm classes}|\ge1/2\) to the nonidentity mass after normalizing the factor \(e^2\) in §2, so their number is negligible. This strengthens the preceding rough lower bound for \(F_{0001}\) in their Proposition 7.1; it is not the already settled labelled-hypergraph question of their §6.

For their \(S_{ij}(n)\), the classes fixed by transposition, the two unlabelled cases satisfy \(S_{01}=o(F_{0101})\) and \(S_{00}=o(F_{0000})\) directly by §§2–3 and (6): a transpose-fixed class has equal occupied side sizes, and restricting to no repetitions does not change the denominator asymptotic. This does not identify graphs under *independent* swaps of disconnected components. Rather \(\Phi_{0j}\) identifies the global transpose, and therefore \(\Phi_{01}\sim F_{0101}/2\) and \(\Phi_{00}\sim F_{0000}/2\). Section 4 treats uncoloured root graphs separately, with disconnected roots negligible.

Their two fully labelled cases follow already from their own symmetric-matrix estimate in Proposition 4.1. In their notation \(S_{10}\le S_{11}\le I(n)P(n)/n!\), with \(I(n)\) counting involutions and \(P(n)\) counting total preorders. An involution is determined by a moved subset and a pairing, so \(I(n)\le 2^n n^{n/2}\); the preorder exponential generating function \((2-e^z)^{-1}\) gives \(P(n)/n!\le C^n\) for a fixed \(C\). Both \(F_{1010}\) and \(F_{1111}\) contain all \(n!\) permutation matrices, so \(S_{10},S_{11}=o(n!)\) yields their requested ratios. Together with the unlabelled argument this proves all four assertions \(S_{ij}=o(F_{ijij})\) posed just after their Theorem 4.3 (published p. 13), with the labelled cases explicitly credited as consequences of their estimate.