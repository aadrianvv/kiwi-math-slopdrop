# Exact unlabelled growth spectrum for bounded-degree WQO graphs

Let \(\mathcal C\) be a hereditary class of finite simple graphs of bounded maximum degree, well-quasi-ordered by ordinary, unlabelled induced embeddings. Write \(a_n\) for the number of its \(n\)-vertex isomorphism types.

**Theorem.** If the component sizes in \(\mathcal C\) are uniformly bounded, then \(a_n\) is polynomially bounded. In every other case there are an integer \(s\geq1\) and a positive rational \(q\) such that
\[
  \log a_n\sim (s+1)\left(\frac{q\Gamma(s)\zeta(s+1)}{s^s}\right)^{1/(s+1)}
      n^{s/(s+1)}.
\]
Every such exponent \(s/(s+1)\) occurs for a hereditary WQO class of forests of maximum degree at most three. More precisely, the full unlabelled generating series of each class as above is a finite sum of rational functions times Euler products, with rational series for the exponent sequences (§5).

This strengthens the bounded-degree scope of the ordinary-profile question posed by Pouzet and Sobrani (2003) according to [Duron–Mählmann–Toruńczyk, PDF p. 2](https://arxiv.org/pdf/2607.10939#page=2), and stated for bounded relational signature as [Pouzet–Zaguia, Problem 5, PDF p. 4](https://arxiv.org/pdf/2112.02633#page=4). The former authors give the exponential upper bound for **2-WQO** graphs; arbitrary ordinary WQO classes are a different scope. [Balogh–Bollobás–Saks–Sós, Theorem 1 and §4.1](https://users.renyi.hu/~sos/2009_The_unlabelled_speed_of_a_hereditary_graph_property.pdf#page=3) give the general polynomial-to-partition-function jump and the sharper polynomial-regime analysis. The contribution here is the discrete spectrum above that jump, with sharp leading logarithmic constants, for ordinary bounded-degree WQO. The contribution does not require that \(\mathcal C\) be an age (joint embedding) or closed under disjoint unions.

## 1. Unique weighted component codes

Use the bounded-degree structural theorem in the companion manuscript. Besides bare paths and finitely many possible cycles, every connected graph has a canonical, uniformly bounded, nonempty core \(H\): start with its set of vertices of degree at least three, and add every component of their complement with two attachment edges. What remains is a bounded list of positive-length paths singly attached to \(H\).

There are finitely many core/attachment types \(\tau\), where a type records \(H\) and the number of paths attached at each vertex, up to isomorphism. For one representative, index the \(t_\tau\) arms and let \(x_i\in\mathbb N_0\) be the length of arm \(i\) in vertices outside \(H\), minus one. Its exact weight is \(w_\tau+\sum_i x_i\) with \(w_\tau=|H|+t_\tau\). Allow all such vectors on a type occurring in the class, even when some decodings do not belong to \(\mathcal C\). Changing the positive arm lengths preserves the intrinsic core: the degree of every vertex of \(H\) is unchanged and no vertex on an arm has degree three. Add a path type \(\mathbb N_0\) with weight \(1+x\), and one zero-coordinate type of the corresponding weight for each admitted cycle length.

An isomorphism between two nonpath, noncycle decodings has to preserve the intrinsic core, then send each pendant arm to a pendant arm of the same length at the image core vertex. Conversely every core isomorphism with such a bijection of arms extends. Thus the decodings have precisely the orbits of a finite permutation group \(\Gamma_\tau\) on the arm indices as their fibers, and the fiber sizes are uniformly bounded by \(\max_\tau|\Gamma_\tau|\); different types never coincide. Bare paths and cycles have trivial groups.

Use the orbits as the component-code set \(P\), disjoint across types, with order \([x]\leq[y]\) when some representatives satisfy coordinatewise comparison. This order is transitive by transporting representatives along coordinate permutations; it is WQO as an order-preserving quotient of a finite sum of Dickson orders. Comparison gives an induced embedding by mapping core and initial arm segments. Let \(\mathcal M(P)\) be finite multisets ordered by injective increasing matching of occurrences. It is WQO by enumerating the multisets as words and using Higman's lemma. Decoding a multiset as a disjoint union is one-to-one on isomorphism types, preserving weight and sending comparisons to induced embeddings.

## 2. Hall slices

The set \(D\) of decoded multisets in \(\mathcal C\) is a downset in \(\mathcal M(P)\), so its complement has a finite basis \(F_1,\ldots,F_b\). The empty class is trivial; otherwise no \(F_j\) is empty. If the complement is empty, the following construction has one slice, with an empty list of constraints.

For each \(j\), failure of an increasing matching of \(F_j\) into \(M\) means, by Hall's theorem on the two occurrence sets, that some nonempty submultiset \(R_j\subseteq F_j\) has fewer than \(|R_j|\) neighbors in \(M\). Specifically, at most \(|R_j|-1\) occurrences of \(M\) have a code in \(U_j=\uparrow R_j\). Therefore \(D\) is the union of finitely many slices, one for each choice of the submultisets \(R_j\), defined by these occurrence bounds.

For a slice put \(L=P\setminus\bigcup_jU_j\) and \(k=\sum_j(|R_j|-1)\). Every multiset of codes in \(L\) is admitted with no restrictions, while every multiset in the slice has at most \(k\) occurrences outside \(L\). This bounded exception count, not disjoint-union closure of \(\mathcal C\), is what splits the exponential growth from polynomial factors.

## 3. Leading growth of free connected types

The preimage of \(L\) in each \(\mathbb N_0^{t_\tau}\) is an invariant finite union of coordinate boxes with upper extents in \(\mathbb N_0\cup\{\infty\}\). Indeed each of the forbidden upward cones of an orbit is a finite union of coordinate upward cones; avoid each by bounding some coordinate below its generating value and distribute the finite unions and intersections. Let \(s_L\) be the largest number of unbounded coordinates in a nonempty box, or \(0\) if there is no such coordinate. Let \(b_m(L)\) count the distinct free connected types of weight \(m\).

For each \(\tau\) and each \(g\in\Gamma_\tau\), Burnside reduces the count to weight-constrained vectors fixed by \(g\). Use inclusion–exclusion for the finite union of boxes. Coordinates in each cycle of \(g\) must be equal. If any one is bounded, the common value has finitely many possibilities; otherwise the cycle contributes a free variable of weight its cycle length \(\ell\). Each resulting generating function is \(z^c\prod_i(1-z^{\ell_i})^{-1}\), with at most \(s_L\) free variables. If there are exactly \(s_L\), each free cycle is a singleton, as the whole box has at most \(s_L\) free coordinates. Consequently, if \(s_L=s\ge2\),
\[
 b_m(L)=c_Lm^{s-1}+O(m^{s-2}),
\]
and if \(s_L=1\), \(b_m(L)=c_L\) for all sufficiently large \(m\). Indeed, terms with \(s\) variables have binomial coefficients for large \(m\), and terms with \(1\le r<s\) variables have \(O(m^{r-1})\) coefficients by fixing all but the last variable; terms with zero variables have finite support. The leading coefficient \(c_L\) is rational, and strictly positive when \(s_L>0\): fix the bounded coordinates in a full-\(s_L\) box, count ordered compositions of \(m\) less the constant weight, and divide by the maximum orbit size. If \(s_L=0\) there are only finitely many free types.

## 4. Weighted partitions and the pointwise profile

Let \(P_L(n)\) count unrestricted free unions of weight at most \(n\). If \(s=s_L>0\), put \(A=c_L\Gamma(s)\zeta(s+1)\). For \(t>0\) their weighted partition sum is
\[
 Z(t)=\prod_{m\ge1}(1-e^{-tm})^{-b_m(L)},\qquad \log Z(t)\sim A t^{-s}.
\]
Indeed expand the logarithm in \(k\ge1\) and use the Riemann sum at \(kt\) for \(\sum_m b_m(L)e^{-ktm}\), dominated after scaling by \(k^{-s-1}\). The bound \(\sup_{x>0}x^r\sum_{m\ge1}m^{r-1}e^{-xm}<\infty\) for \(r>0\) follows from the Riemann limit at zero and the exponential tail for \(x\ge1\).

Under the Gibbs weights, component multiplicities are independent geometric variables with success-tail parameter \(e^{-tm}\) at weight \(m\). Their total weight \(W_t\) is finite almost surely by finite expectation. Its mean is \(\sim s A t^{-s-1}\): expand the mean as \(\sum_{k\ge1}\sum_m b_m(L)m e^{-ktm}\) and use the same scaled bound and limit. Its variance is \(O(t^{-s-2})\) by the expansion \(\sum_{k\ge1}k\sum_m b_m(L)m^2 e^{-ktm}\). Therefore \(W_t/\mathbb E W_t\to1\) in probability. For the upper count, use \(P_L(n)\le e^{tn}Z(t)\) with \(t=(sA/n)^{1/(s+1)}\). For the lower count, fix \(0<\epsilon<1/2\) and use \(t=(sA/((1-\epsilon)n))^{1/(s+1)}\), so the probability of \((1-2\epsilon)n\le W_t\le n\) tends to one. Each graph in this interval has probability at most \(e^{-t(1-2\epsilon)n}/Z(t)\). Letting \(\epsilon\downarrow0\) proves
\[
 \log P_L(n)\sim (s+1)(A/s^s)^{1/(s+1)}n^{s/(s+1)} .
\]
This is the logarithmic weighted-partition asymptotic; the argument only needs concentration and not a local limit or aperiodicity.

There are polynomially many component codes of weight at most \(n\), since their dimension and number of types are bounded. For each slice its at most \(k\) exceptional components give a polynomial factor in the upper bound \(a_n\le \operatorname{poly}(n)\sum_L P_L(n)\). For the corresponding lower bound when \(s_L>0\), choose one free component type \(H_0\). For every free graph of weight \(m\le n\), form the free disjoint union with \(n-m\) extra copies of \(H_0\), and keep only one vertex from each extra copy. This pads by isolates to size exactly \(n\) and stays in \(\mathcal C\) by heredity. From the output graph recover all original nonisolated components; only the original isolate count has at most \(n+1\) possibilities. Hence \(a_n\ge P_L(n)/(n+1)\). Take \(s=\max_L s_L\) and \(q=\max_{L:s_L=s} c_L\) when \(s>0\).

If every \(s_L=0\), each \(P_L(n)\) is polynomially bounded by counting the multiplicities of finitely many free types. Equivalently, component sizes are uniformly bounded: one implication is the elementary multiset bound on finitely many connected types. For the other, unbounded sizes with a degree cap give unbounded diameter and induced path length. Their hereditary closure contains all linear forests, by embedding any given disjoint paths separated by gaps in a longer path. Its profile is the ordinary integer partition function, which is not polynomial (also the \(b_m\equiv1\) case above).

## 5. Exact series and sharp examples

In any fixed Hall slice, partition component types by the flag \(I=\{j:T\in U_j\}\). Their weight series \(B_I(z)=\sum_{T:\operatorname{flag}(T)=I}z^{|T|}\) is rational: the invariant preimages of these flags are finite Boolean combinations of the coordinate inequalities in §3. They split into finitely many products of finite integer intervals and integer upper tails. The same Burnside calculation, with bounded choices and the lower offsets of unbounded variables, gives rational functions.

The flag \(I=\varnothing\) gives the free Euler product with exponents \([z^m]B_\varnothing(z)\). For each \(I\neq\varnothing\), the generating function for exactly \(r\) occurrences is the coefficient of \(u^r\) in
\[
 \prod_{T:\operatorname{flag}(T)=I}(1-u z^{|T|})^{-1}
   =\exp\left(\sum_{\ell\ge1}\frac{u^\ell}{\ell} B_I(z^\ell)\right),
\]
a rational function of \(z\) for each fixed \(r\). Summing over the finitely many admissible occurrence numbers gives a rational multiplier of the free product for the slice. Intersections of slices are also of this form, by concatenating their occurrence constraints. Inclusion–exclusion thus gives the exact stated finite-sum representation. Its finite data are the core/attachment list and an abstract finite multiset-obstruction basis; this is not an algorithm for recovering them from an unspecified presentation of \(\mathcal C\).

For \(s=1\), take the linear forests. For \(s\ge2\), start with a finite tree with \(r=\max(s,3)\) leaves and every non-leaf of degree three. Allow the lengths of exactly \(s\) chosen leaf edges, subdivided into pendant paths, to vary independently over all positive integers. Close under induced subgraphs and disjoint unions. This is a class of forests of degree at most three satisfying the structural theorem: every degree-three vertex remains in the fixed inner tree. At weight \(m\), the original trees give \(\gg m^{s-1}\) types by the finite symmetry bound. For the reverse bound, remove the \(s\) variable pendant paths to leave a fixed finite graph in each original tree. Any connected induced fragment meeting this fixed part is specified by its finite subset there and by one prefix length for each variable path (zero is allowed); hence there are \(O(m^{s-1})\) such types. A fragment missing the fixed part is just a path. Thus for this disjoint-union-closed class the exponent given by the theorem is exactly \(s/(s+1)\).
