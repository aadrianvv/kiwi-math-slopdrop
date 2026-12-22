# No finite positivity threshold for any Jordan block of order at least three

Let \(J_m=\sum_{i=1}^{m-1}d_i e_{i,i+1}\) be a weighted Jordan shift with all \(d_i\ne0\), and \(\mathcal S_m=\operatorname{span}_{\mathbb C}\{I_m,J_m,J_m^*\}\). This includes the usual Jordan block with all \(d_i=1\); adding any scalar eigenvalue multiple of the identity does not change \(\mathcal S_m\). For every \(m\ge3\) and every \(k\ge1\) there is a unital \(k\)-positive map from \(\mathcal S_m\) into a finite matrix algebra that is not completely positive. More precisely, for each fixed weighted shift of size \(m\ge3\), every sufficiently large integer \(n\) admits an \((n-1)\)-positive unital map \(\mathcal S_m\to M_n\) which fails \(n\)-positivity. For the ordinary unweighted block, \(n\ge24(m+1)\) suffices here; the separate \(J_3\) path argument gives every \(n\ge3\) for that block. Thus eventually every level realizes failure at the first untested level and at the smallest possible target dimension. This is a distinction from \(J_2\), for which Arveson's theorem says unital positivity already suffices. It is not a closed-form description of the whole matricial range.

## 1. Cyclic shifts on the boundary of the normalized Jordan pencil

Conjugating \(J_m\) by a diagonal unitary lets us assume that each \(d_i\) is positive, as phases can be chosen successively along a path. Write \(K_m(n)\) for the set of \(B\in M_n\) with
\[
 L_m(B)=I_m\otimes I_n-J_m\otimes B-J_m^*\otimes B^*\succeq 0.
 \tag{1}
\]
It is compact: the \((1,2)\) principal block of (1) gives \(\|B\|\le1/d_1\), and (1) is closed. Direct sums and isometric compressions preserve the set, by the linear pencil.

Fix \(n\ge m\). Label the standard basis of the second factor by \(\mathbb Z/n\mathbb Z\), and let \(B e_j=w_j e_{j+1}\) for strictly positive real weights \(w_j\). For each \(q\) modulo \(n\), the \(m\) vectors \(e_i\otimes e_{q-i}\), \(1\le i\le m\), form an invariant subspace for \(J_m\otimes B+J_m^*\otimes B^*\). These subspaces partition the tensor basis. In its natural order the block is a real symmetric weighted path: the weight between \(i-1\) and \(i\) is \(d_{i-1}w_{q-i}\) for \(2\le i\le m\). Denote its largest eigenvalue by \(\lambda_q(w)\). It is simple with a strictly positive eigenvector by Perron–Frobenius, since the path is connected. The condition in (1) is exactly \(\lambda_q(w)\le1\) for every \(q\).

Let \(\lambda_*>0\) be the largest eigenvalue of the fixed real symmetric path with edge weights \(d_1,\ldots,d_{m-1}\), and \(v_i>0\) its unit Perron eigenvector. At constant weights \(w_*=1/\lambda_*\), all the \(\lambda_q\) are 1, with common eigenvector \(v\). In the unweighted case \(\lambda_*=2\cos(\pi/(m+1))\) and \(v_i=\sqrt{2/(m+1)}\,\sin(i\pi/(m+1))\). Near this point the eigenvalues are smooth, because they are simple, and the differential of \(w\mapsto(\lambda_q(w))_q\) is the cyclic convolution
\[
 (\delta\lambda)_q=\sum_{i=2}^{m}2d_{i-1}v_{i-1}v_i\,\delta w_{q-i}.
 \tag{2}
\]
This follows either by differentiating the simple eigenpair or by applying its Rayleigh-quotient derivative to each edge. On the Fourier mode \(\delta w_j=z^j\), \(z^n=1\), its eigenvalue is \(z^{-2}p(z^{-1})\), where
\[
  p(u)=\sum_{i=2}^{m}2d_{i-1}v_{i-1}v_i u^{i-2}.
\]
The polynomial is nonzero and \(p(1)>0\). Let \(M\) be a common multiple of the orders of those roots of \(p\) which are roots of unity, with \(M=1\) if there are none. Put \(g=\gcd(n,M)\). Among the \(n\) Fourier modes the circulant differential can vanish only at nontrivial \(g\)th roots. Hence its real image contains every real vector \(y=(y_q)\) whose sums over the residue classes modulo \(g\) are equal: precisely those sums make its nontrivial \(g\)-mode Fourier components zero. Reality can also be seen from conjugate Fourier modes or by taking real parts of a complex preimage.

Take \(n\ge24\max(M,m+1)\). Choose a set \(S\) of indices in the first \(\lfloor n/4\rfloor\) consecutive positions, exactly one per residue modulo \(g\), such that no two differ by \(\pm1\) or \(\pm(m-1)\) modulo \(n\). Greedily, a new residue has at least six candidates since \(n\ge24g\). For each of the four forbidden shifts there is at most one previously selected representative in the necessary shifted residue, hence at most one forbidden candidate for that shift. This leaves an available position.

The projection of (2) onto the coordinates outside \(S\) is surjective: extend any prescribed values there by making each residue sum zero using its unique unspecified index in \(S\). The smooth map carrying \(w\) to its eigenvalues outside \(S\) is therefore a submersion at \(w_*\), so fixing them equal to 1 defines a smooth local level submanifold. The vector \(y=-1_S\) has all residue sums \(-1\), hence has a real preimage \(h\) under (2). That preimage is tangent to the level submanifold. A smooth local chart gives a curve \(w(t)\) in it with \(w(0)=w_*\), \(w'(0)=h\). For sufficiently small fixed \(t>0\) all weights remain positive and
\[
 \lambda_q=1\quad(q\notin S),\qquad \lambda_q=1-t+o(t)<1\quad(q\in S).
 \tag{3}
\]
No parity restriction on \(m\) or \(n\) is used. For the ordinary block, write \(N_0=m+1\) and \(\theta=\pi/N_0\). By product-to-sum and three geometric sums, the symbol is a positive constant times
\[
 \sum_{j=1}^{N_0-2}\sin(j\theta)\sin((j+1)\theta)z^{j-1}
 =\cos\theta(1-\cos(2\theta))
 \frac{1-z^{N_0}}{(1-z)(1-e^{2i\theta}z)(1-e^{-2i\theta}z)} .
\]
To see this identity, multiply the left side by \(z\), add the zero terms at \(j=0,N_0-1\), and use \(2\sin(j\theta)\sin((j+1)\theta)=\cos\theta-\cos((2j+1)\theta)\). The apparent poles cancel as polynomials. Thus \(M=N_0\) is valid there.

## 2. Irreducibility and compression rigidity

The weight word in (3) has no nontrivial cyclic period, since a period would shift the list of \(\lambda_q\) and must preserve its slack set \(S\). If \(S\) is a singleton this is impossible for a nonzero shift. Otherwise, as \(S\) is contained in the first quarter, the cyclic gap from its last point back to its first is longer than \(n/2\), and every other gap is shorter than \(n/4\). A rotation preserving \(S\) must fix the start of this unique longest gap, so is trivial. To prove irreducibility, let a projection commute with \(B\) and \(B^*\). It commutes with the positive definite diagonal \(|B|=\operatorname{diag}(w_j)\) and with the cyclic unitary \(U=B|B|^{-1}\). Any matrix commuting with \(U\) is circulant: \(U\) has simple spectrum, or one can read the entire matrix from its first column by applying \(U\). Writing it as \(\sum_\ell a_\ell U^\ell\), commutation with \(|B|\) implies \(a_\ell(w_j-w_{j+\ell})=0\) for every \(j\) and \(\ell\), by examining the \((j+\ell,j)\) entry. By aperiodicity every \(a_\ell\) with \(\ell\ne0\) vanishes. The projection is thus scalar, proving irreducibility.

Consider any dilation \(\widetilde B=\begin{pmatrix}B&C\\D&E\end{pmatrix}\) satisfying (1) on an enlarged second-factor space. The upper-left block of its positive pencil is exactly \(L_m(B)\). Every vector in the kernel of that block annihilates the off-diagonal block upon taking the adjoint, since a positive semidefinite matrix whose quadratic form is zero on a vector kills that vector. By (3), for each \(q\notin S\) a kernel vector is
\[
 \eta_q=\sum_{i=1}^m a_i(q)e_i\otimes e_{q-i},\qquad a_i(q)>0 .
\]
Thus \((J_m^*\otimes C^*+J_m\otimes D)\eta_q=0\). At layer \(t\) this states
\[
 d_{t-1}a_{t-1}(q)\,C^*e_{q-t+1}+d_ta_{t+1}(q)\,D e_{q-t-1}=0
 \qquad(1\le t\le m,\quad q\notin S)
 \tag{4}
\]
with endpoint missing terms omitted. Fix \(j\) and read (4) for \(q=j+t-1\). At \(t=1\), if that \(q\) is outside \(S\), this kills \(D e_{j-2}\); at \(t=m\) the corresponding equation kills \(C^*e_j\). If neither endpoint is in \(S\), both are killed. If an endpoint is in \(S\), the other is outside \(S\) by the forbidden difference \(\pm(m-1)\), and gives one vector zero. The first interior index next to the missing endpoint is outside \(S\) by the forbidden difference \(\pm1\), so gives a positive-coefficient relation and both vanish. This uses \(m\ge3\) and the \(m\) indices \(j,\ldots,j+m-1\) being distinct modulo \(n\). In particular \(m=3\) has exactly one interior relation and is covered. Consequently \(C=D=0\). Thus every allowed dilation reduces the original block, even if the added space is infinite-dimensional.

## 3. From an irreducible boundary point to finite-level failure

For clarity, the following separation is ordinary finite-dimensional convex separation, not a claim about equality of different closed hulls in general. Fix \(k<n\), write \(B=A+iF\) with \(A,F\) Hermitian, and form
\[
 \mathcal T=\left\{(W^*W,W^*\Re(T)W,W^*\Im(T)W):
       T\in K_m(j),\,1\le j\le k,\,
       W:\mathbb C^n\to\mathbb C^j,\ \operatorname{tr}(W^*W)=1\right\}.
\]
This is compact, and its ordinary convex hull is compact in the real vector space of Hermitian triples. The point \((I_n,A,F)/n\) does not belong to that hull. If it did, absorb the convex coefficients and factor \(n\) into a finite family \(V_i\) so that \(\sum_i V_i^*V_i=I_n\) and \(B=\sum_i V_i^*T_iV_i\). The stacked isometry realizes \(B\) as a compression of the direct sum of the \(T_i\), which is in the pencil. By §2 the subspace reduces it, so \(V_iB=T_iV_i\) and \(V_iB^*=T_i^*V_i\). Then \(V_i^*V_i\) commutes with both \(B,B^*\) and is scalar by irreducibility (use its spectral projections). Some such scalar is positive, requiring the corresponding \(V_i\) to have rank \(n\), impossible because its target has dimension at most \(k\).

Strictly separate the point from the hull by Hermitian trace coefficients \(H_0,H_1,H_2\), adjusting \(H_0\) by a scalar identity so the trace functional is nonnegative on the hull and strictly negative at the point. Here the first coordinate always has trace one. Write \(\operatorname{vec}(W)=\sum_{a,i}W_{ai}e_a\otimes e_i\); evaluating the functional on its triple gives the quadratic form on \(\operatorname{vec}(W)\) of
\[
 I_j\otimes H_0^{\mathsf T}+\Re(T)\otimes H_1^{\mathsf T}+\Im(T)\otimes H_2^{\mathsf T}.
\]
This follows by expanding the trace, with coefficient \((H_\ell)_{l,i}\) on entry \((i,l)\) of the corresponding compressed matrix. Testing all \(W\) proves positivity for all \(j\le k\) and \(T\in K_m(j)\), whereas at \(B\) the vector \(\operatorname{vec}(I_n)\) gives a negative form. Taking \(T=0\) shows \(H_0^{\mathsf T}\succeq0\). Add an arbitrarily small positive identity to it, retaining all asserted signs, and congrue by the inverse square root in the second factor to get a monic pencil
\[
 I_j\otimes I_n+\Re(T)\otimes G_1+\Im(T)\otimes G_2,\qquad G_1,G_2\text{ Hermitian}.
 \tag{5}
\]
It is positive for all the indicated low levels and not positive at \(T=B\).

Define \(X=-(G_1-iG_2)/2\) and let \(\varphi\) be the unital \(*\)-linear map specified by \(\varphi(J_m)=X\). Flipping factors in the normalized input \(L_m(T)\) changes it to \(I_j\otimes I_m-T\otimes J_m-T^*\otimes J_m^*\); its image is (5). To test a general positive element \(H\otimes I_m-T\otimes J_m-T^*\otimes J_m^*\), first note \(H\succeq0\) by diagonal compression. Normalize by congruence by \(H^{-1/2}\otimes I_m\) when invertible; in the general case add \(\varepsilon I\) and take its limit. This proves \(k\)-positivity, while \(T=B\) witnesses failure at size \(n\). Choosing \(k=n-1\) gives exactly the adjacent-level and minimal-target claim: a \(k\)-positive map into \(M_k\) is always completely positive, as every test vector in an amplified target has first-factor support of dimension at most \(k\), to which one compresses the input. For any prescribed \(k\), choose such an integer \(n>k\) and use the even stronger \((n-1)\)-positive example.

## 4. Distinctions from prior work

- [Arveson, *Subalgebras of C*-algebras II* (1972)](https://doi.org/10.1007/BF02392166) gives the finite threshold 1 for \(J_2\). [Dey–Dhang–Mukherjee, arXiv:2509.18027v1](https://arxiv.org/pdf/2509.18027v1), Theorem 5.1 and Conjecture 6.10, address \(J_3\) and ask specifically about the threshold 2 via contractivity. The separate explicit counterexample is a direct refutation; the present theorem finds no finite threshold for all larger blocks. It does not purport to compute \(W_n(J_m)\) explicitly.
- [Evert–Helton–Klep–McCullough, *Extreme points of matrix convex sets and dilation theory*](https://igorklep.codeberg.page/files/extreme05may2017v4.pdf) gives general Arveson-boundary/dilation criteria, including the wild-disk case for \(J_3\) after its coordinate change. The new family in §§1–2 is built from cyclic path blocks and a sparse collection of slack blocks chosen by the Fourier support of the derivative. It is not an assertion that the general boundary criterion is new.
- [Argerami–Farenick, *C*-Envelopes of Jordan Operator Systems*](https://arxiv.org/abs/1308.3630) determines envelopes and boundary representations of certain Jordan-generated operator systems, not the finite level of *outgoing* positive maps studied here. [Aubrun–Davidson–Müller-Hermes–Paulsen–Rahaman, *Completely bounded norms of \(k\)-positive maps*](https://arxiv.org/abs/2401.12352) treats asymptotic norms of such maps on general operator systems, not the displayed strict hierarchy of this one-parameter family. Targeted searches for finite positivity on Jordan-generated systems, its equivalent matrix-convex generation problem, and higher-size Jordan-pencil extremality did not locate the theorem.
