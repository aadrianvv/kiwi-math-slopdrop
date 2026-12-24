# A lower Frobenius tail uniform up to the natural finite-size scale

Research draft, December 18, 2026. This is a separate finite-sample statement from the companion on the complete limiting torus distance law.

For a primitive vector \(a=(a_1,\ldots,a_d,m)\in\mathbb N^{d+1}\), \(d\ge2\), write \(g(a)\) for its Frobenius number and \(f(a)=g(a)+m+\sum_{i=1}^d a_i\) for the positively shifted Frobenius number. Set
\[
 P(a)=(m\textstyle\prod_i a_i)^{1/d},\qquad
 s(a)=\|a\|^{-1+1/d}\textstyle\sum_{j=1}^{d+1} a_j\sqrt{\|a\|^2-a_j^2},
\]
where the last coordinate of the vector in the sum is \(m\). Fix any bounded set \(\mathcal D\subset\mathbb R_{\ge0}^{d+1}\) with nonempty interior, and choose \(a\) uniformly from all primitive positive integer vectors in \(T\mathcal D\).

**Theorem.** There are \(c,C>0\) depending on \(d,\mathcal D\) such that for all sufficiently large \(T\), uniformly for
\[
                               1\le R\le c T^{1-1/d},
\]
both
\[
 \mathbb P(g(a)/P(a)>R)\ge C^{-1}R^{-d},\qquad
 \mathbb P(g(a)/s(a)>R)\ge C^{-1}R^{-d}.                                          \tag{1}
\]
In particular the lower bounds hold also with \(f\) in the numerators. Combined with [Strömbergsson's uniform upper bound and support cutoff, Theorem 3](https://arxiv.org/pdf/1104.0108#page=4), the \(s\)-normalized shifted and unshifted probabilities are of exact order \(R^{-d}\) over the displayed range, the maximum possible polynomial range in \(T\) for that normalization. The same two-sided statement for \(P\) follows if all coordinates of \(\mathcal D\) are uniformly bounded away from zero. The theorem does not claim an exact coefficient as a function of a general moving \(R\), does not reach the precise largest threshold constant for any particular \(\mathcal D\), and does not assert the separate conjectural \(P\)-normalized upper bound for domains meeting the coordinate boundary.

The question of upper and lower estimates *uniformly in both parameters* is posed by [Strömbergsson after Theorem 2, equations (1.10)–(1.12)](https://arxiv.org/pdf/1104.0108#page=3). His result gives the upper bound in the \(s\) normalization and the large-\(R\) tail after first taking the coefficient limit, not the above lower bound. Han Li's fixed-scale effective Frobenius limit is a related antecedent, not used below. The proof here is purely arithmetic and does not require an effective mixing or equidistribution theorem on the space of lattices.

## 1. A good short dual vector

It suffices to count tuples in an interior subregion of \(T\mathcal D\). Choose a point in the interior with all coordinates positive and none of the first \(d\) ratios to the last coordinate integral. This is possible since the deleted hyperplanes have measure zero. Using the continuous coordinates \(m/T\) and \(a_i/m\), choose \(0<A<B\), integers \(k_i\ge0\), and fixed nonempty open intervals \(J_i\Subset(0,1)\) such that the subregion
\[
 AT<m<BT,\qquad a_i/m\in k_i+J_i
\]
is inside \(T\mathcal D\). All entries of its tuples are comparable to \(T\). Denote \(J=\prod_i J_i\). In this region each vector of residues \(r_i\bmod m\) with \(r_i/m\in J_i\) has exactly one displayed lift \(a_i=k_i m+r_i\).

Use the standard Apéry lattice \(\Lambda=\{u\in\mathbb Z^d:\sum_i a_i u_i\equiv0\bmod m\}\) and \(L=P^{-1}\operatorname{diag}(a_i)\Lambda\). The product-normalized \(f/P\) is the covering radius of \(\Delta_d=\{x\ge0:\sum x_i\le1\}\) for \(L\), by [Marklof, Theorem 9](https://arxiv.org/pdf/0902.3557) or the fundamental grid-cell identity in [the distance-law companion](random-lattice-distance-law-tail.md). If \(b\) is an integer vector with \(b\equiv t a_{1:d}\pmod m\), then
\[
 y=\frac Pm\operatorname{diag}(a_i)^{-1}b\in L^*.
\]
Indeed the dot product with \(P^{-1}\operatorname{diag}(a_i)u\) is \(b\cdot u/m\in\mathbb Z\) for \(u\in\Lambda\). If \(y\ne0\), the width in the \(y\)-coordinate of \(r\Delta_d\) is \(r(\max(0,\max y_i)-\min(0,\min y_i))\). If this is less than 1, the projected interval does not cover \(\mathbb R/\mathbb Z\); as \(y\cdot L\subset\mathbb Z\), the translates cannot cover \(\mathbb R^d\). In particular \(f/P\ge1/\max_i y_i\) for positive \(b\).

Choose \(h_0>0\) sufficiently small for the fixed subregion and put
\[
 H=\left\lfloor h_0T^{1-1/d}/R\right\rfloor .
\]
When \(b\in[1,H]^d\cap\mathbb Z^d\), on the subregion we have \(\max_i y_i\le C_0 h_0/R\), because \(P/(ma_i)\ll T^{-1+1/d}\). There \(s/P\) is bounded by a fixed constant and \((m+\sum_i a_i)/P=O(T^{-1/d})\). Thus \(h_0\) can be chosen once so that any such \(b\) with the congruence forces both strict inequalities in (1) for \(R\ge1\) and large \(T\). It suffices to show that with probability \(\gg R^{-d}\) there is such a \(b\) which is ordinary primitive, \(\gcd(b_1,\ldots,b_d)=1\), with a unit \(t\bmod m\), and with \(a\) in our subregion. Use lower cutoff \(H\ge H_0\), where \(H_0\) is a fixed large constant determined in the next step, by choosing \(c\) sufficiently small. Thus \(H\asymp T^{1-1/d}/R\) throughout the displayed range.

## 2. Uniform first moment, including bounded \(H\)

Let \(N(a)\) count these primitive \(b\) for a tuple in the subregion, zero otherwise. For fixed \(m\) we count pairs \((b,u)\) with \(u\bmod m\) a unit and \((ub\bmod m)/m\in J\) (here \(u=t^{-1}\)). Each pair gives a primitive \(a\) with its unique lift, because any prime dividing \(m\) and all \(a_i\) would divide every \(b_i\). Conversely each counted \(a,b\) gives exactly one \(u\), since primitivity of \(b\) implies \(ub=u'b\bmod m\) only when \(u=u'\bmod m\). Thus it is an exact count of the incidences for \(N\).

The number \(B_H\) of positive primitive integer \(b\) in \([1,H]^d\) is at least \((2-\zeta(2))H^d\), by excluding vectors all of whose entries are divisible by some integer \(r\ge2\) and summing \(H^d\sum_{r\ge2}r^{-d}\). Take a real trigonometric polynomial \(p\le\mathbf 1_J\) on the torus with mean \(p_0>0\). For example approximate a nonzero continuous bump in \(J\) uniformly from below by a trigonometric polynomial after subtracting a small constant. Only finitely many nonzero frequencies \(k\) occur. For each such \(k\), there are \(O_k(H^{d-1})\) vectors with \(k\cdot b=0\). The others have \(0<|k\cdot b|\le C_kH\); their average of \(\exp(2\pi i u\, k\cdot b/m)\) over units \(u\) is a normalized Ramanujan sum with modulus at most \(C_k H/\varphi(m)\). To see this bound, \(c_m(h)=\mu(m/(m,h))\varphi(m)/\varphi(m/(m,h))\), which in absolute value is at most \((m,h)\le |h|\). The elementary bound \(\varphi(m)\gg_\eta m^{1-\eta}\) follows by bounding \(1-1/p\ge p^{-\eta}\) outside a fixed finite set of primes. Since \(m\asymp T\) and \(H=O(T^{1-1/d})\), choose \(0<\eta<1/d\).

Summing the Fourier expansion and dividing by \(B_H\varphi(m)\), we get lower bound
\[
 p_0-O_{J,d}(H^{-1}+T^{-1/d+\eta}) .
\]
Take \(H_0\) large enough first and then \(T\) large enough. This proves \(\sum_{a\,:\,a_{d+1}=m}N(a)\asymp_{J,d}H^d\varphi(m)\), uniformly in all \(m\in(AT,BT)\), including bounded \(H\ge H_0\). In this bounded regime the zero-frequency hyperplane count, not a shrinking-box heuristic, ensures enough useful directions actually meet the interior subbox. Summing \(m\) gives \(\asymp H^dT^2\) since \(\sum_{j\le X}\varphi(j)=X^2/(2\zeta(2))+O(X\log(2X))\), by \(\varphi(j)=j\sum_{h\mid j}\mu(h)/h\). The total number of sampled primitive tuples is \(\asymp_{\mathcal D,d}T^{d+1}\): boundedness gives the upper bound and any fixed interior rectangular box gives the lower by elementary primitive-point counting, with summable divisor tail in dimension \(d+1\ge3\). Neither count requires boundary regularity of \(\mathcal D\). We have proved \(\mathbb E N\asymp R^{-d}\).

## 3. Pair collisions are genuinely smaller

Two different counted primitive positive vectors \(b,b'\) for the same tuple are not proportional over \(\mathbb R\): a positive proportionality factor is rational and primitivity in both directions forces it to be one. For some unit \(v\bmod m\) they satisfy \(b'\equiv v b\bmod m\). All \(d\) coordinate pairs then lie in the two-dimensional lattice
\[
 \Gamma_{m,v}=\{(x,y)\in\mathbb Z^2:y\equiv v x\bmod m\},
\]
of determinant \(m\), and two coordinate pairs must be linearly independent.

We claim that if \(\Gamma_{m,v}\) has two independent vectors in \([1,H]^2\), then its intersection with that square has \(O(H^2/m)\) points. Let \(u_0\) be a shortest nonzero vector of \(\Gamma_{m,v}\); it is primitive in that lattice, extends to a lattice basis, and has length \(\le\sqrt{2}H\). The lines parallel to \(u_0\) containing lattice points are spaced by \(m/\|u_0\|\), with spacing \(\|u_0\|\) between lattice points within a line. At least one of the two independent vectors is on a nonzero line and has length at most \(\sqrt{2}H\); hence both spacings are at most \(\sqrt{2}H\). The square meets at most \(1+O(H\|u_0\|/m)\) lines and each has at most \(1+O(H/\|u_0\|)\) points in the square. Their product is \(O(H^2/m)\) because the two spacings are \(\le\sqrt{2}H\). If there are no independent vectors, there is no collision of the stated type.

Therefore for each \(v\) there are at most \(O_d((H^2/m)^d)\) pairs of vectors, and at most \(m\) choices of \(v\). For each such pair, at most \(\varphi(m)\) tuples in the subregion can produce it, by choosing the unit for \(b\) and then taking the unique lift of the residues. Thus the count of ordered collisions at this \(m\) is at most \(C_d H^{2d}/m^{d-2}\). Sum over \(m\asymp T\) and divide by the total sample size to get
\[
 \mathbb E[N(N-1)]\ll H^{2d}/T^{2d-2}\ll R^{-2d}.
\]
Cauchy–Schwarz yields \( \mathbb P(N>0)\ge(\mathbb EN)^2/\mathbb EN^2\gg R^{-d}\) since \(R\ge1\). Together with §1 this proves (1).

## 4. Exact scope and antecedents

For the \(s\) normalization Strömbergsson's (1.16) already gives a deterministic cutoff \(O_{\mathcal D}(T^{1-1/d})\); if the region is coordinate-comparable, the same scale follows for \(P\) from comparability. In the present theorem \(c\) may be much smaller than this upper cutoff and is independent of \(T,R\); allowing \(H\ge H_0\) is what retains the correct order of the largest scale rather than a strictly smaller power of \(T\). When the region approaches a coordinate plane, the statement of the known upper bound remains the \(s\) one, and we make no extension of it to \(P\) here. A search for a uniform lower bound in both parameters found Strömbergsson's exact upper comparison, fixed-threshold/effective limit work and some much more specialized three-generator estimates, but no lower theorem on the range above.
