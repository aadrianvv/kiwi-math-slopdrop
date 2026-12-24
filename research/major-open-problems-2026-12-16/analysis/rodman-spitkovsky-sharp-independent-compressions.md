# The sharp dimension for compressing independent selfadjoint operators

17 December 2026. For a real Hilbert space the optimal universal dimension preserving independence of \(k\) bounded selfadjoint operators under compression is \(k\). For a complex Hilbert space it is \(\lceil(k+1)/2\rceil\). This answers the question explicitly left open in §1 of Rodman–Spitkovsky (2012) for \(k\ge4\). When the ambient space is smaller than the stated dimension it is of course enough to use the whole ambient space. In finite dimension, the good compressions have full measure in the Grassmannian.

## 1. Statement and precise prior

Write \(G_{\mathbb F}(m,H)\) for the Grassmannian of \(m\)-dimensional subspaces of a Hilbert space over \(\mathbb F=\mathbb R,\mathbb C\). For \(W\in G_{\mathbb F}(m,H)\), compress \(X\) to \(P_WX|_W\). If \(X_j\) are selfadjoint over \(\mathbb C\), real and complex linear independence are equivalent: \(A+iB=0\) for selfadjoint \(A,B\) implies \(A-iB=0\) by adjoints, hence \(A=B=0\). The same applies after compression.

**Theorem.** Let \(X_1,\dots,X_k\) be linearly independent bounded selfadjoint operators on \(H\). If
\[
 m\ge \gamma_{\mathbb F}(k),\qquad
 \gamma_{\mathbb R}(k)=k,\qquad
 \gamma_{\mathbb C}(k)=\lceil(k+1)/2\rceil,\qquad m\le\dim_{\mathbb F}H,
\]
then the preserving \(m\)-planes are open and dense. If \(\dim H<\infty\), the failing set has invariant Grassmann measure zero. For every \(k\) and each field these thresholds are sharp, including for ambient dimensions arbitrarily large.

**Prior.** [Leiba Rodman and Ilya M. Spitkovsky, *Compressions of linearly independent selfadjoint operators*, Linear Algebra Appl. 436 (2012), 3757–3766](https://www.sciencedirect.com/science/article/pii/S0024379511007373?ref=pdf_download&fr=RR-2&rr=0), §1, equation (1.2) and Proposition 1, gives these exact proposed lower bounds via the star example in §4 below and an upper bound of \(2k-1\). Their Theorems 2 and 3 prove that the lower bounds are attained for \(k=2,3\), with \(k=1\) immediate; the sentence following Theorem 3 explicitly leaves \(k\ge4\) open. Their §4 already proves open density whenever at least one good compression of the appropriate dimension exists. The new ingredient is a sharp real-codimension calculation for the bad planes of one form, allowing a projection-dimension argument over *all* projective combinations of the \(X_j\). Targeted exact-title, citation, and alternate-term searches did not locate a later answer. The publisher full-text view includes §§1–5, with occasional extraction loss of inequality signs; the equation directions are also fixed by the text of its proof.

## 2. Isotropic planes of a single form, including degeneracy

First let \(H=\mathbb F^N\). Put \(d_{\mathbb R}=1\), \(d_{\mathbb C}=2\). The real dimension of \(G_{\mathbb F}(m,H)\) is \(d_{\mathbb F}m(N-m)\).

Fix nonzero selfadjoint \(A\) of rank \(r\), with positive and negative indices \(p,q\) and \(p+q=r\). Let \(K=\ker A\), \(D=K^\perp\). The condition \(P_W A|_W=0\) says that the bilinear or Hermitian form \(\langle A\cdot,\cdot\rangle\) vanishes on \(W\times W\). Put \(S=\pi_D W\) and \(s=\dim_{\mathbb F}S\). Then \(S\) is totally isotropic for the nondegenerate form on \(D\), with \(0\le s\le\min(p,q,m)\).

Indeed, letting \(D_+\oplus D_-\) be the positive and negative decomposition, each of the projections of \(S\) to \(D_+\) and \(D_-\) is injective: a vector in either summand alone has strictly positive or negative norm for the form unless zero. Conversely an isotropic \(S\) is the graph of a linear isometry between its projected \(s\)-planes in \(D_+\), \(D_-\), using respectively the form and its negative as inner products. The parameter space of such \(S\)'s therefore has real dimension
\[
 d_{\mathbb F}s(p-s)+d_{\mathbb F}s(q-s)+
 \begin{cases}
 s(s-1)/2 &(\mathbb F=\mathbb R),\\
 s^2 &(\mathbb F=\mathbb C)
 \end{cases}
 =d_{\mathbb F}s(r-s)-a_{\mathbb F}(s),
\]
where \(a_{\mathbb R}(s)=s(s+1)/2\) and \(a_{\mathbb C}(s)=s^2\). The group dimensions here are those of \(O(s)\), \(U(s)\), allowing \(s=0\). The isometry fibers are locally trivial by choosing orthonormal frames for the projected subspaces.

For fixed \(S\), choose the \((m-s)\)-plane \(U=W\cap K\) in \(K\), then a linear map \(S\to K/U\). The latter describes \(W/U\) as the graph of that map in \(S\oplus K/U\). These two choices contribute
\[
 d_{\mathbb F}(m-s)(N-r-m+s)+d_{\mathbb F}s(N-r-m+s)
 =d_{\mathbb F}m(N-r-m+s).
\]
If \(m-s>N-r\) the stratum is empty. Otherwise choices recover exactly \(W\) and have the stated dimensions by the Grassmann charts and a vector-bundle chart for these maps. Subtracting from the ambient dimension, the real codimension for this stratum is
\[
 C_{\mathbb F}(m,r,s)=d_{\mathbb F}(m-s)(r-s)+a_{\mathbb F}(s).        \tag{1}
\]
In particular for \(s=0\), it is at least \(d_{\mathbb F}m\) because \(r\ge1\). For \(s\ge1\), \(r\ge2s\), so in the real case it is at least
\[
 (m-s)s+s(s+1)/2=ms-s(s-1)/2\ \ge m;
\]
in the complex case it is at least
\[
 2(m-s)s+s^2=s(2m-s)\ \ge 2m-1.
\]
The last inequalities follow because both expressions are increasing on the integers \(1\le s\le m\). This handles definite and rank-one forms too: they allow only \(s=0\).

## 3. Simultaneous incidence and the infinite-dimensional reduction

Let \(L=\operatorname{span}_{\mathbb R}(X_1,\dots,X_k)\) and consider
\[
 {\cal I}=\{([A],W)\in\mathbb P_{\mathbb R}(L)\times G_{\mathbb F}(m,H):
                 P_W A|_W=0\}.
\]
A plane is bad exactly when it is in the image of this incidence. All spaces and conditions are real semialgebraic in finite dimension: encode \(W\) by its orthogonal projector \(P=P^*=P^2\), \(\operatorname{tr}P=m\), use real and imaginary coordinates if needed, and the incidence equation is \(PAP=0\) on each real projective chart. For example, in the projective factor one can equivalently use the unit sphere in \(L\), a harmless two-fold cover. The usual semialgebraic dimension theorem for fibers and projections, applied to the map to \([A]\), gives, with \(D_0=\dim_{\mathbb R}G_{\mathbb F}(m,H)\),
\[
 \dim_\mathbb R\operatorname{pr}_W{\cal I}
 \le \dim_\mathbb R{\cal I}
 \le \begin{cases}
 D_0-m+(k-1)&(\mathbb F=\mathbb R),\\
 D_0-(2m-1)+(k-1)&(\mathbb F=\mathbb C).
 \end{cases}
\]
These are strictly less than \(D_0\) at the claimed thresholds. If the incidence is empty there is nothing to check. In detail, the dimension theorem follows by semialgebraic cell decomposition compatible with a coordinate projection: cells over each base cell have dimension equal to its dimension plus the fiber-cell dimension. Images cannot increase dimension; lower-dimensional semialgebraic sets have zero smooth volume by a stratification into smooth cells. Here \({\cal I}\) is closed in the compact product, so its image is closed as well. This proves the finite-dimensional assertion. Formula (1) can also use the dimensions of individual projective rank/signature strata of \(L\), instead of the worst upper bound \(k-1\) for all of them.

For any Hilbert space, the quadratic evaluations \(A\mapsto\langle Ax,x\rangle\) span the dual of \(L\) as a real vector space. Otherwise some nonzero selfadjoint \(A\in L\) has zero quadratic form on the whole space, contrary to the polarization identity. Choose \(k\) witnessing vectors whose evaluations span. Their span \(F\) is finite-dimensional, and compression to \(F\) remains injective on \(L\). Enlarge \(F\) to contain any desired \(m\)-plane \(W_0\); the same injectivity holds and then \(\dim F\ge m\). Good \(m\)-planes in \(F\) approach \(W_0\) by the finite-dimensional result, with the same projection-norm distance in \(H\). They are also good for the original \(X_j\), because the two compressions agree on subspaces of \(F\). The good set is open in the projection-norm Grassmannian topology: the real Hilbert–Schmidt Gram determinant of \(P_W X_j P_W\), as finite-rank operators on \(H\), is continuous in \(P_W\) and is positive exactly at independence. To see continuity from operator-norm continuity, the differences have rank at most \(2m\), hence their Hilbert–Schmidt norms are at most \(\sqrt{2m}\) times their operator norms.

## 4. Sharpness (Rodman–Spitkovsky's star)

Choose orthonormal \(e_1,\dots,e_k\) in \(H\), and let the \(k\) forms be
\[
 X_1=e_1e_1^*,\qquad X_j=e_1e_j^*+e_je_1^*,\quad 2\le j\le k .
\]
Here \(uv^*\) is the rank-one operator \(x\mapsto u(v^*x)\). Independence is seen on their distinct first-row entries. Every compression belongs to the real vector space of operators
\[
 v b^*+bv^*,\qquad v=P_W e_1,\quad b\in W.
\]
If \(v=0\) they vanish. If \(v\ne0\), the map \(b\mapsto v b^*+bv^*\) is real-linear with zero kernel in the real case and kernel \(i\mathbb R v\) in the complex case. This follows by writing \(b=\alpha v+b_\perp\): the off-diagonal part forces \(b_\perp=0\), and the diagonal part then forces \(\Re\alpha=0\). Thus the image dimensions are \(m\) and \(2m-1\), respectively. For any lower \(m\) independence fails on every \(m\)-plane. Embedding the same forms by zero outside their span gives sharpness in arbitrarily large and infinite ambient dimension.
