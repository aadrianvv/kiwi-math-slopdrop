# Recovering affine dependencies from middle stresses in a generic embedding

Research draft. Proposed proof, pending external review.

**Theorem.** Let $d=2s\ge4$. Let $\Delta$ be a simplicial $(d-1)$-dimensional $\mathbb F_2$-homology sphere (including the link conditions). Suppose that every missing face, meaning an inclusion-minimal nonface, has dimension at most $s$. Let $p$ be a generic embedding of the vertices in $\mathbb R^d$. Then
$$
 S^a_1(\Delta,p)=\operatorname{span}
 \{\partial^\alpha \omega:\ \omega\in S^a_s(\Delta,p),\ |\alpha|=s-1\}.
 \tag{1}
$$
Here $S^a_i$ denotes the space of affine $i$-stresses in its homogeneous polynomial realization. Thus the affine type of the labeled configuration is determined by the middle stress space alone, in this generic setting.

This proves the $j=1$ assertion for generic embeddings at the boundary $d=2i$ of [Novik–Zheng, Conjecture 3.6](https://sites.math.washington.edu/~novik/publications/affine-equivalence-final.pdf#page=12). For $d>2i$ the stronger all-$j$ conclusion under the corresponding bound on missing faces is already [Murai–Novik–Zheng, Theorem 3.1](https://arxiv.org/pdf/2306.09816); see also their p. 3 footnote on homology spheres. The generic $s=2$ result follows from [Cruickshank–Jackson–Tanigawa, Theorem 8.4 and its proof](https://arxiv.org/pdf/2204.02503#page=44). The flag PL case of (1) was already known; see [Novik–Zheng, discussion of Conjecture 6.7](https://arxiv.org/pdf/2604.16905#page=18). The latter paper disproves the **all-$j$** statement for every $d=2s\ge6$ by nonlevel examples. This does not preclude (1). We make no assertion for arbitrary natural polytopal realizations, in particular not Kalai's reconstruction conjecture for arbitrary prime simplicial $4$-polytopes.

## 1. Detecting degree one

Let $A$ be a standard graded Artinian Gorenstein algebra of socle degree $2s$ over a field $k$ of characteristic zero, with a fixed socle identification $\deg:A_{2s}\to k$. Write $T=A_1$ and $R=A_{s-1}$. Suppose

* the ideal defining $A$ in $\operatorname{Sym} T$ is generated in degrees at most $s+1$;
* for a generic $\ell\in T$ the form $H(a,b)=\deg(\ell^2 ab)$ on $R$ is anisotropic over the field $K$ obtained by adjoining the independent coefficients of $\ell$ in a fixed basis of $T$.

Extend all spaces to $K$. We claim
$$
 \{x\in T:xR\subseteq\ell R\}=K\ell.                         \tag{2}
$$
By anisotropy and perfect pairing, $\ell^2:R\to A_{s+1}$ is an isomorphism. For $u\in T$ define $M_u:R\to R$ by
$$
 \ell^2 M_u a=\ell u a .
$$
It is self-adjoint for $H$. If $x$ is in the left side of (2), then
$$
 \ell M_x a=x a \quad(a\in R),                              \tag{3}
$$
by the assumed containment and the isomorphism. In particular $M_x$ commutes with every $M_u$, since
$$
 H(M_u M_x a,b)=\deg(uxab)=H(M_x M_u a,b).
$$

## 2. Constant projectors

The operator $M_x$ is semisimple. Otherwise, evaluating the product of the distinct monic irreducible factors of its minimal polynomial at $M_x$ gives a nonzero self-adjoint nilpotent over $K$. Some power is nonzero with square zero, giving a nonzero isotropic vector in its image. This is impossible. In characteristic zero the irreducible factors are separable.

Pass to a finite splitting extension of $K$. No further anisotropy is needed. Let $P$ be the projector on one eigenspace along the other eigenspaces. It is polynomial in $M_x$, so is self-adjoint and commutes with every $M_u$.

The coordinate derivations $D$ in $\ell$ extend to the splitting field by separability. In fixed $k$-bases differentiate (3), allowing $x$ to vary. Multiplying the differentiated equation by $\ell$ gives
$$
 D M_x=M_{Dx}-M_{D\ell} M_x .
$$
Thus $D M_x$ commutes with $M_x$, and hence with $P$. Differentiating $[P,M_x]=0$ now shows that $DP$ commutes with $M_x$ and therefore preserves each eigenspace. Differentiating $P^2=P$ gives $P(DP)P=(1-P)(DP)(1-P)=0$. Consequently $DP=0$.

For constant $a,b\in R$, $u\in T$ we have
$$
 \deg\big(\ell u(Pa)b\big)=H(M_u P a,b)=H(M_u a,P b)
 =\deg\big(\ell u a(Pb)\big).
$$
Differentiate in $\ell$, using $DP=0$. Extending by linearity and using generation in degree one gives
$$
 \deg\big(c(Pa)b\big)=\deg\big(ca(Pb)\big)
 \quad(c\in A_2,\ a,b\in R).                              \tag{4}
$$

## 3. Prolongation

Consider $\deg(c(Pa)b)$ as a multilinear function of the $2s$ linear factors, grouped into $a,b,c$ of lengths $s-1,s-1,2$. All slots outside $a$ are interchangeable; by (4) the same holds for all slots outside $b$. As $c$ is nonempty these transpositions generate all permutations. By symmetry every generating relation of $A$ can be placed outside $a$, because $s+1$ slots there are available. Hence this functional on $\operatorname{Sym}^{2s} T$ vanishes on the entire degree-$2s$ part of the defining ideal, and so factors through $A_{2s}$.

It is therefore a scalar multiple of $\deg(abc)$. Products $bc$ span $A_{s+1}$, so by perfect pairing $P$ is scalar. Since each nonzero eigenspace projector is thus identity, there is only one eigenvalue and $M_x$ is scalar. By (3) some $x-\lambda\ell$ kills $R$, hence also $A_{2s-1}$ since $A$ is generated in degree one. Perfect pairing gives $x=\lambda\ell$, and this proportionality descends to $K$. This proves (2).

## 4. Application to stresses

Take $A$ to be the face ring modulo $d$ generic linear forms $\theta_j=\sum_v a_{jv} X_v$, over $\mathbb Q(a_{jv})$. A mod-two homology sphere is also a rational homology sphere, so the standard face-ring theorem gives the required Artinian Gorenstein property of socle degree $d$. Eliminating the linear parameters from the Stanley–Reisner presentation gives the relation-degree bound since each missing face has at most $s+1$ vertices.

The required anisotropy is [Karu–Xiao, Theorems 1.2–1.3](https://arxiv.org/pdf/2204.07758#page=3), with their $n=2s$, $m=s-1$. Indeed, for $\ell=\sum_v c_v X_v$ with independent new indeterminates, rescale to $Y_v=c_v X_v$. The nonface monomial ideal is unchanged, and the coefficients $p_{jv}=a_{jv}/c_v$ together with the $c_v$ are still jointly independent and generate the same field. Their sum-of-variables theorem applies in the $Y$ coordinates: anisotropy persists on adjoining the $c_v$ by specialization of any putative polynomial isotropic vector over an infinite field. This also gives anisotropy with the coefficients of $\ell$ taken just in a basis of $T$, by completing the basis in the original linear-form space and restricting scalars.

Let $B=A/(\ell)$. By (2), the multiplication map
$$
 B_1\longrightarrow\operatorname{Hom}(B_{s-1},B_s)
$$
is injective. This linear-rank statement persists under field extension. In the rescaled presentation $B$ is the face ring in $Y$ modulo the $d$ coordinate forms of $p$ and the sum of the variables. The assertion thus holds over $\mathbb Q(p_{jv})$ by descent and for generic real positions by the matrix rank criterion.

In these coordinates the dual of $B_j$ is precisely $S^a_j(\Delta,p)$: the factorial-weighted differential pairing identifies the dual with the homogeneous degree-$j$ polynomials killed by the nonface differential operators, the coordinate differential operators and the sum of first derivatives. This is also the inverse-system description in [Murai–Novik–Zheng, §2](https://arxiv.org/pdf/2306.09816). The dual of multiplication by a monomial is its differential operator. Dualizing the injection and spanning $B_{s-1}$ by monomials gives (1). Finally $S^a_1$ is the space of affine dependencies of the vertices. Its annihilator is the row span of the matrix with columns $(1,p_v)$, which determines a full-dimensional labeled configuration up to invertible affine transformation.