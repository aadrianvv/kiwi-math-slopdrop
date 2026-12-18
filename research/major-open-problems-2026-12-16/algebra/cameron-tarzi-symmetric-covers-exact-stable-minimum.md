# Exact minimum order of Cameron–Tarzi involution-obstructing covers for \(8\mid n,\ n\ge16\)

Research proof, December 2026. Let \(m(n)\) be the least order of a finite group surjecting onto \(S_n\) with no involution above a fixed-point-free involution. For every multiple of eight \(n\ge16\),
\[
 m(n)=n!\,2^{(n-1)(n-4)/2+1}.
\tag{1}
\]
The upper bound also holds at \(n=8\); we do not determine the minimum at that degree here.

**Provenance.** This is the least-order question in [Cameron–Tarzi, BCC21.13 (2007)](https://webspace.maths.qmul.ac.uk/p.j.cameron/pjcatbcc.html), also [Cameron Problem 64](https://cameroncounts.github.io/web/QM/oldprob.html) and [Cameron–Tarzi, journal 2008, §2](https://webspace.maths.qmul.ac.uk/p.j.cameron/preprints/autautpaper.pdf#page=3). Finite existence follows already from the mod-four braid quotient in [Kordek–Margalit, §1](https://arxiv.org/pdf/1903.03119#page=1): forgetting all but one exchanged pair gives an odd two-strand exponent, hence an odd pure winding coordinate in its square. The [earlier campaign proof](cameron-tarzi-symmetric-covers-minimum-quadratic.md) gave upper kernel exponent \(\binom n2\) and lower exponent \((n-1)(n-4)/2\) for \(n\ge32\), via a deleted-natural-module cohomology gap. The new parts are the upper construction at one above that lower exponent, exclusion of equality in the lower bound via a local matching module, and coverage down to \(n=16\). Searches by the exact problem and finite symmetric-cover minimum found no prior exact-order formula; [Day–Nakamura, JPAA 2025](https://doi.org/10.1016/j.jpaa.2025.108138) treat a different class of extensions arising as abelian braid quotients.

## 1. Graph modules and a parity identity

All vector spaces before the cohomology discussion are over \(\mathbb F_2\). Write \(P=\mathbb F_2^{[n]}\) and \(M=\mathbb F_2^{\binom{[n]}2}\) for the vertex and edge modules. Edge coordinates have their ordinary dot product, denoted by a dot, as do vertex coordinates. The map \(\partial:M\to P\) records the degree parity of an edge set, and \(\epsilon:M\to\mathbb F_2\) records its edge count parity. Let \(U=\ker(\sum:P\to\mathbb F_2)\), let \(\partial^*:P\to M\) be the adjoint, the cut map \((\partial^*v)_{ij}=v_i+v_j\), and put
\[
 Z^0=\ker(\partial,\epsilon),\qquad C^0=\partial^*U,\qquad D_2=Z^0/C^0,\qquad d_2=\binom n2-2n+2.
\]
The map \((\partial,\epsilon)\) onto \(U\oplus\mathbb F_2\) is surjective (single edges generate \(U\) and a triangle corrects parity). For \(4\mid n\), \(\partial\partial^*v=(\sum v_i)\mathbf1_P\) and \(\epsilon\partial^*v=\sum v_i\). Thus \(C^0\subset Z^0\), \(\dim C^0=n-2\), and \(\dim D_2=d_2=(n-1)(n-4)/2\). The dot product on \(Z^0\) descends to a bilinear form on \(D_2\), since \(z\cdot\partial^*v=(\partial z)\cdot v=0\) for \(z\in Z^0\). A bar over an edge vector in \(Z^0\) denotes its class in \(D_2\).

Let \(\tau\) be a perfect matching involution, with \(r=n/2\) vertex pairs, and let \(A\) choose one vertex from each pair. If
\[
                  (1+\tau)l=\partial^*v
\tag{2}
\]
for an edge vector \(l\), the vanishing of the left side on each matching edge says \(v\) is constant on each pair. Denote these pair values by \(v_j\). Then
\[
 \epsilon(l)+\sum_{a\in A}(\partial l)_a=\sum_{j=1}^r v_j .
\tag{3}
\]
Indeed, the left side is the parity of edges of \(l\) having both endpoints in \(A\) or both outside \(A\). For each two vertex pairs, the two such edges make one \(\tau\)-orbit, so their sum in \(l\) is \(v_j+v_k\) by (2). Each pair value occurs \(r-1\) times, odd. Also the parity of all nonmatching edges of \(l\) is zero: between two pairs there are two \(\tau\)-orbits, each contributing \(v_j+v_k\).

## 2. A cover with kernel of rank \(d_2+1\)

Orient every edge of the complete graph from its smaller to its larger endpoint. For \(g\in S_n\), let \(\omega_g\in M\) be the reversal indicator of orientations transported by \(g\), indexed by the image edge. It is a one-cocycle, \(\omega_{gh}=\omega_g+g\omega_h\). Write \(\sigma(g)\in\mathbb F_2\) for the sign parity and \(p\in U\) for the odd-labeled vertex indicator. Then
\[
 \epsilon(\omega_g)=\sigma(g),\qquad \partial\omega_g=p+gp.
\tag{4}
\]
For the second equality, the parity of the number of inversions incident at a label \(i\) is the parity of its displacement \(i-g^{-1}i\): the difference of the counts crossing its position in the two directions equals that displacement. The first equality is the usual parity of the total inversion count.

Set \(u_g=e_1+ge_1\) and choose \(y_0\in M\) with \(\partial y_0=p\). Put \(q=\mathbf1_M+\partial^*e_1\). Because \(4\mid n\), \(q\) has degree parity zero and edge count parity one, and \(gq+q=\partial^*u_g\). Define
\[
 a_g=\omega_g+y_0+g y_0+\sigma(g)q\in Z^0 .
\]
Its coboundary satisfies
\[
 a_g+g a_h+a_{gh}=\sigma(h)\partial^*u_g.
\tag{5}
\]
In particular \(\bar a\) is a \(D_2\)-valued one-cocycle. Make \(W=\mathbb F_2\oplus D_2\) an \(S_n\)-module by
\[
                    g\cdot(t,z)=(t+\bar a_g\cdot gz,\ gz).
\tag{6}
\]
The one-cocycle identity and invariance of the dot product check the group action exactly.

Choose, for each \(g\), an edge vector \(x_g\) with \(\partial x_g=u_g\) and \(\epsilon(x_g)=0\), choosing \(x_1=0\). Since \(u\) is a one-cocycle, \(c(g,h)=x_g+g x_h+x_{gh}\) is a normalized \(Z^0\)-valued two-cocycle. Define
\[
 b(g,h)=a_g\cdot g x_h+\sigma(g)\,e_1\cdot g u_h,\qquad
                         B(g,h)=(b(g,h),\overline{c(g,h)})\in W .
\tag{7}
\]
This is a normalized two-cocycle for (6). To verify its first component, let \(b_0(g,h)=a_g\cdot g x_h\). Its usual scalar coboundary plus the twisting term from (6) is
\[
 \delta b_0(g,h,k)+a_g\cdot g c(h,k)
  =(a_g+g a_h+a_{gh})\cdot gh x_k
  =\sigma(h) u_g\cdot gh u_k.
\]
This is precisely the scalar coboundary of \(b_1(g,h)=\sigma(g)e_1\cdot g u_h\), as follows by substituting \(u_{hk}=u_h+h u_k\), \(u_g=e_1+ge_1\), and \(\sigma(gh)=\sigma(g)+\sigma(h)\). Their sum is zero. This checks associativity of the resulting group on \(W\times S_n\) with product \((w,g)(w',h)=(w+g\cdot w'+B(g,h),gh)\).

It remains to check the involution condition. By surjectivity, lifts of all matching involutions are conjugate as fibers, so take the standard \(\tau=(1\,2)(3\,4)\cdots(n-1\,n)\). It is even, \(\omega_\tau\) is precisely the matching vector, and \(p\) selects one vertex per pair. A putative involution over \(\tau\) has form \(((t,\bar y),\tau)\) for \(y\in Z^0\). Write \(l=x_\tau+y\). By (6)–(7) its square has second kernel coordinate \(\overline{(1+\tau)l}\) and first coordinate \(a_\tau\cdot\tau l\). If the second is zero, (2) holds for some \(v\in U\), and \(\partial l=u_\tau\) is exactly one complete vertex pair while \(\epsilon(l)=0\). Equation (3) gives \(\sum v_j=1\). The matching-edge parity of \(l\) is zero, because its total parity is zero and its nonmatching parity is zero by the observation following (3). Consequently, using \(\sigma(\tau)=0\), we have
\[
 a_\tau\cdot\tau l
   =\omega_\tau\cdot\tau l+(y_0+\tau y_0)\cdot\tau l
   =0+y_0\cdot(1+\tau)l
   =p\cdot v
   =1.
\]
Thus no involution projects to \(\tau\). This proves the upper bound of (1).

## 3. No extension by the single module \(D_2\) suffices

We first identify the local cohomology at the matching. For the cyclic group \(\langle\tau\rangle\) of order two and a module \(D_2\) in characteristic two, \(H^2(\langle\tau\rangle,D_2)=D_2^\tau/(1+\tau)D_2\). There is a canonical isomorphism
\[
 H^2(\langle\tau\rangle,D_2)
 \ \simeq\ \{b\in\mathbb F_2^r:\textstyle\sum b_j=0\}/\langle\mathbf1_r\rangle
\tag{8}
\]
under permutations of the vertex pairs; it takes an invariant representative to its matched-edge coordinates. Here are the details.

* If \(\bar z\in D_2^\tau\), then \((1+\tau)z=\partial^*v\) for some \(v\in U\), and (3) for \(z\in Z^0\) gives \(\sum v_j=0\). Choose \(w\) with \((1+\tau)w=v\) by assigning on each pair coordinates \(0,v_j\); then \(w\in U\). Thus \(z+\partial^*w\) is an invariant representative. Two invariant representatives differ by a cut \(\partial^*w\) with \((1+\tau)w\) constant, so their matching patterns differ by zero or the all-ones pattern. Both occur (for the latter choose one vertex per pair, giving even weight).
* Every invariant \(z\in Z^0\) has an even matching pattern, and every even pattern is attainable: pair up the requested matching edges, and for each two of their vertex pairs use one size-two edge orbit to cancel their vertex boundary. Norms of edges have zero matching pattern, so the rule factors through \(H^2\).
* For injectivity, subtract an invariant cut with all-ones pattern if needed. Now \(z\) has zero matching pattern and hence \(z=(1+\tau)x\) for some \(x\in M\). Its boundary \(\partial x\) is pair-constant. We can choose \(\epsilon(x)=\sum_{a\in A}(\partial x)_a\) without changing the class \(\bar z\): if there is a mismatch, let \(v\) be the vertex indicator of a single pair (so \(v\in U\)), and choose \(w\in M\) with \((1+\tau)w=\partial^*v\), possible because this cut is invariant with zero matching pattern. Adding \(w\) changes \(z\) by a member of \(C^0\) and toggles the mismatch by (3). The unique union of matching edges with vertex boundary \(\partial x\) now has parity \(\epsilon(x)\). Add it to \(x\) to obtain a member of \(Z^0\) with unchanged norm. Thus \(\bar z\) was a norm in \(D_2\).

Any class in \(H^2(S_n,D_2)\) restricts to a class invariant under the centralizer of \(\tau\), including every permutation of its \(r\) pairs. In (8) those invariants are zero: a transposition of two pairs changes a vector in at most two coordinates, never by \(\mathbf1_r\) for \(r\ge4\); invariance therefore forces a constant vector. Thus the restricted extension over \(\langle\tau\rangle\) splits. In particular, no extension of \(S_n\) by \(D_2\) has the required lifting property.

We will need \(D_2\) to be simple. This also follows directly from the graph model. For \(z\in Z^0\), if for every \(i,j\) all the values \(z_{ik}+z_{jk}\) are constant in \(k\notin\{i,j\}\), then \(z=\partial^*v+b\mathbf1_M\): fix vertex \(1\), use the constants for \((1,i)\), and use symmetry of \(z_{ij}\). The two defining equations of \(Z^0\) force \(\sum v_i=0\) and \(b=0\), so \(z\in C^0\). Otherwise choose \(i,j,k,l\) witnessing unequal values, with the four vertices distinct; \((1+(ij))(1+(kl))z\) is a four-cycle. The orbit of any four-cycle spans \(Z^0\): use the triangle basis through a fixed vertex, and note that two such triangles sharing an edge differ by a four-cycle, while two with only the fixed vertex in common can be linked by an intermediate triangle sharing an edge with each. An even edge vector in the cycle space has an even number of terms in this triangle basis. Therefore any invariant subspace of \(Z^0\) properly containing \(C^0\) contains all of \(Z^0\). The quotient is simple of dimension \(d_2\).

## 4. The lower bound for arbitrary finite kernels

Let \(E\to S_n\) have least possible order, with kernel \(N\). As in the earlier campaign proof, \(N\subset\Phi(E)\), since a maximal subgroup not containing \(N\) would be a smaller surjection with the same property. The finite Frattini subgroup is nilpotent (the Frattini argument applied to its Sylow subgroups makes each normal in \(E\)). The kernel is thus nilpotent, and its characteristic odd part can be factored out without losing the property: an involution in that quotient would lift to an involution by Cauchy's theorem in the preimage of its two-element group, which has odd kernel. Consequently \(N\) is a 2-group.

Take normal layers inside the successive kernels by choosing a minimal \(E\)-invariant nonzero subgroup of the order-two elements of the kernel center, then passing to the quotient and repeating. Each layer is an irreducible \(\mathbb F_2 S_n\)-module, with the residual kernel acting trivially. For \(8\mid n,\ n\ge16\), the only simple \(\mathbb F_2 S_n\)-modules of degree at most \(d_2\) are the trivial module \(T\), the deleted natural \(D=U/\langle\mathbf1_P\rangle\), and \(D_2\). This is [Müller, §6.8](https://arxiv.org/pdf/1511.06989#page=42) and [Table 13](https://arxiv.org/pdf/1511.06989#page=28): beyond the levels zero, one and two all exceptions of degree \(\le n^2\) occur by degree \(n=18\), and the only exception at \(n=16\) is the basic spin module of dimension \(2^7=128>d_2=90\) ([Müller (5.5)](https://arxiv.org/pdf/1511.06989#page=33)). Table 13 gives dimension \(d_2\) for the level-two simple, which identifies it with the simple just proved.

We recall why no kernel built entirely of \(T,D\) layers qualifies, including \(n=16\). Write \(Q_j=2.A_j\) for \(j\ge8\), the spin double cover and universal central extension. The preimage of \(A_{j-1}\) in \(Q_j\) is the spin cover of \(A_{j-1}\). These universal covers are superperfect, so \(H^1(Q_j,T)=H^2(Q_j,T)=0\). [Epa–Ganter, Lemma 6.3 and Corollary 6.4](https://higher-structures.math.cas.cz/api/files/issues/Vol1Iss1/EpaGanter#page=18) also show the stable maps \(H_3(Q_j;\mathbb Z)\to H_3(Q_\infty;\mathbb Z)\) are isomorphisms for \(j\ge11\). By the universal coefficient theorem and superperfectness, restriction \(H^3(Q_n,T)\to H^3(Q_{n-1},T)\) is injective in our range. Shapiro yields \(H^2(Q_n,P)=H^2(Q_{n-1},T)=0\), and \(0\to U\to P\to T\to0\) gives \(H^2(Q_n,U)=0\). In \(0\to T\to U\to D\to0\), the kernel of \(H^3(Q_n,T)\to H^3(Q_n,U)\) vanishes, since the composite into \(H^3(Q_n,P)\) is the restriction under Shapiro. Thus \(H^2(Q_n,D)=0\). Pull back the extension by each successive layer along the already constructed lift of \(Q_n\to A_n\to S_n\); its action is the stated action through \(A_n\), and the vanishing for \(T,D\) splits each pullback. This gives a homomorphism \(Q_n\to E\) over \(A_n\). The matching involution lifts to an involution in \(Q_n\): its negative eigenspace has \(n/2\) orthogonal unit vectors, whose Clifford product squares to \(+1\) for \(8\mid n\). Its image in \(E\) is then an involution since its projection is nonidentity.

If \(\log_2|N|\le d_2\), the possibilities are now exhaustive: either all layers are \(T,D\), just ruled out, or the single layer \(D_2\) exhausts the budget. In the latter case \(N\) itself is elementary abelian with module \(D_2\), ruled out in §3. Hence \(\log_2|N|\ge d_2+1\). Together with §2 this proves (1). \(\square\)