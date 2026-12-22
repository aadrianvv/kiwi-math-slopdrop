# Universal composition Hilbert spaces on bounded symmetric domains: only the disk

A finite-dimensional bounded symmetric domain \(\Omega\) of positive complex dimension has a Hilbert space of scalar holomorphic functions containing a nonconstant function on which every composition operator is bounded if and only if \(\Omega\) is biholomorphic to the disk. More generally, the obstruction holds on any complex domain with a holomorphic retract biholomorphic to either the two-dimensional Euclidean ball or the bidisk.

This is a companion to the negative answer to Cowen–MacCluer's [1998 §9 ball question](https://doi.org/10.1090/conm/213/02846), proved in \(\texttt{cowen-maccluer-ball-no-universal-composition-hilbert-space.md}\). The bidisk mechanism is different: a product symbol makes one balanced bidegree cheap, independent one-coordinate Möbius maps spread that saving over a rectangle, and a diagonal symbol collects a full row into one power. The quoted one-variable averaged coefficient estimate is due to Lefèvre–Li–Queffélec–Rodríguez-Piazza. Searches for a universal space on either the polydisk or on bounded symmetric domains brought up standard spaces or criteria for boundedness of individual maps, not the arbitrary-space conclusion.

## 1. The bidisk obstruction

Assume, towards a contradiction, that all compositions are bounded on a Hilbert space \(\mathcal H\) of holomorphic functions on \(\mathbb D^2\) containing a nonconstant function. Constant self-maps give \(1\in\mathcal H\) and bounded evaluations as in the ball proof. First compose any nonconstant \(f\) with an affine map \(z\mapsto w+\varepsilon z_1v\) into the bidisk, where \(df_w(v)\ne0\); after averaging over torus rotations, the degree-one Fourier projection of the resulting function gives \(z_1\in\mathcal H\). Composition with \((z_1^i z_2^j,0)\) then gives every nonconstant monomial. The averaging is legitimate: more generally the operator norms of the representation \(T_g f=f\circ g^{-1}\) of \(\mathrm{Aut}(\mathbb D)^2\) are locally bounded. Indeed they are lower semicontinuous by testing against finite linear combinations of evaluation representers, whose span is dense. This locally compact group is Baire; a closed norm sublevel has nonempty interior. Translate it to the identity and cover any compact parameter set by finitely many translates. Thus the norms are uniformly bounded on every compact parameter set. In particular torus-Haar averaging gives an equivalent invariant Hilbert norm. Fourier projections and orthogonality follow by evaluating the weak torus integral, exactly as on the ball. All prior composition boundedness survives renorming.

Put \(\beta_{ij}=\|z_1^i z_2^j\|^2\) and \(B_n=\beta_{n,0}\) in the averaged norm. The product symbol \(P(z)=(z_1z_2,0)\) yields \(\beta_{n,n}\le C B_n\). Write \(b_a(w)=(w+a)/(1+aw)\) for real \(a\in[1/2,2/3]\), and \(c_a(n,j)=[w^j]b_a(w)^n\). Use the primary [Lefèvre–Li–Queffélec–Rodríguez-Piazza Proposition 4.12, *Analysis & PDE* 18 (2025), p. 1939, (4-9)](https://msp.org/apde/2025/18-8/apde-v18-n8-p04-s.pdf#page=20):
\[
\int_{1/2}^{2/3}|c_a(n,j)|^2\, da\ \ge c/n
\qquad(4n/5\le j\le5n/4,\ n\ge n_0).
\]
The operators associated with \((z_1,z_2)\mapsto (b_a(z_1),b_b(z_2))\) are bounded uniformly on that compact two-parameter interval even after the equivalent renorming. Applying them to \(z_1^n z_2^n\), projecting onto any finite set of bidegrees, integrating in \(a,b\), and using orthogonality yields
\[
\sum_{(i,j)\in J_n^2}\beta_{ij}\le C n^2\beta_{n,n}\le C'n^2 B_n,\qquad
J_n=\{k\in\mathbb Z:4n/5\le k\le5n/4\}.
\]
For each integer \(N\in[1.9n,2.1n]\) the row \(J_{n,N}=\{(i,j)\in J_n^2:i+j=N\}\) contains at least \(c_0 n\) terms: for example \(i\in[0.95n,1.05n]\) forces \(j=N-i\in[0.85n,1.15n]\). There are at least \(c_0 n\) such rows. Therefore one of them has \(\sum_{J_{n,N}}\beta_{ij}\le CnB_n\).

The diagonal symbol \(Q(z)=(z_1,z_1)\) takes \(z_1^i z_2^j\) to \(z_1^N\) on this row. Test it on \(F=\sum_{J_{n,N}}\beta_{ij}^{-1}z_1^i z_2^j\). The input squared norm equals \(\sum_{J_{n,N}}\beta_{ij}^{-1}\), while the output squared norm is \(B_N(\sum_{J_{n,N}}\beta_{ij}^{-1})^2\). Consequently
\[
\|C_Q\|^2\ge B_N\sum_{J_{n,N}}\beta_{ij}^{-1}
\ge B_N\,\frac{(\#J_{n,N})^2}{\sum_{J_{n,N}}\beta_{ij}}
\ge c\,n B_N/B_n.
\]
We have proved for all sufficiently large \(n\) that some \(N\in[1.9n,2.1n]\) satisfies \(B_N\le C B_n/n\).

The fixed hyperbolic symbol \((z_1,z_2)\mapsto(b_{1/3}(z_1),z_2)\) gives \(B_n\ge c(n+1)^{-D}\): evaluate the \(j=\lceil\log_2(4n)\rceil\) fold composition of \(z_1^n\) at \(0\), whose value is at least \(1/2\), and bound its norm by the \(j\)-th power of the operator norm. Iterating the preceding selection rule from any large \(n_0\) gives indices \(n_0 1.9^k\le n_k\le n_0 2.1^k\) with \(B_{n_k}\le B_{n_0}(C/n_0)^k1.9^{-k(k-1)/2}\). This is inconsistent with the lower bound, proving the bidisk statement.

## 2. Retracts and the classification

Let \(i:D\to\Omega\) and \(r:\Omega\to D\) be holomorphic with \(r i=\mathrm{id}_D\), where \(D=\mathbb D^2\) or \(B_2\). If \(\mathcal H\) on \(\Omega\) had the universal property and contained a nonconstant \(f\), define \(\mathcal H_D=\{g\in\mathrm{Hol}(D):g\circ r\in\mathcal H\}\) with \(\|g\|_D=\|g\circ r\|\). Its pullback identifies it with the closed range of the bounded projection \(C_{i\circ r}\). Every holomorphic \(\phi:D\to D\) gives bounded \(C_\phi\) on \(\mathcal H_D\) by using \(i\circ\phi\circ r\). This range is nonconstant: take \(df_w(v)\ne0\) and a small affine \(\tau(\zeta)=w+\varepsilon\zeta_1v:D\to\Omega\); then \(f\circ\tau\) is nonconstant and belongs to \(\mathcal H_D\) by boundedness of \(C_{\tau\circ r}\). The ball or bidisk result is a contradiction.

A bounded symmetric domain of rank at least two, in its bounded convex balanced Harish–Chandra realization, has a maximal polydisk that is a linear section through the origin. See the standard root-space description in the [Mok, §§2–3](https://hkumath.hku.hk/~imr/IMRPreprintSeries/2013/IMR2013-6.pdf#page=17), or the explicit Harish–Chandra coordinate formulation in [Ng, *Cycle spaces of flag domains on Grassmannians*, Lemma 2.9, p. 1227](https://intlpress.com/api/bgcloud-front/resource/pdf/volume/1806603923643330562-1806603923643330562-3ca045b663ebd186037d4e6e57fd756c.pdf#page=9). Taking two of its coordinate axes gives a 2-plane whose section is a bidisk. The Minkowski functional of the balanced convex realization is a norm; on that plane it is exactly the sup norm in the polydisk coordinates. Extend the two coordinate functionals from the plane to the whole space with their norms one by complex Hahn–Banach. Together they give the required linear holomorphic retraction to \(\mathbb D^2\). The same argument covers the reducible realization (a product of convex balanced factors; rank adds). In rank one the domain is biholomorphic to a complex unit ball; in dimension at least two, it has a coordinate \(B_2\) retract. In dimension one the Hardy space on the disk supplies the classical positive case, and conjugating by a biholomorphism preserves the property. This proves the asserted classification.
