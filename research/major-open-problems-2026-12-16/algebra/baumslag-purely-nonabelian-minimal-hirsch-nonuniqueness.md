# Hirsch length 10 is the first at which purely nonabelian torsion-free nilpotent decompositions can be nonunique

Call a finitely generated torsion-free nilpotent group purely nonabelian if it has no nontrivial abelian direct factor. Two decompositions into directly indecomposable factors are considered equivalent if their multisets of isomorphism types agree.

**Theorem.** Every purely nonabelian finitely generated torsion-free nilpotent group of Hirsch length at most \(9\) has equivalent directly indecomposable decompositions. At Hirsch length \(10\) there is a class-three purely nonabelian example with two two-factor decompositions, with no factor in one decomposition isomorphic to a factor in the other.

**Primary scope and priority.** The qualitative uniqueness question is posed explicitly at the end of the introduction in [Baumslag–Miller–Ostheimer, arXiv:1510.05632, PDF p. 3](https://arxiv.org/pdf/1510.05632#page=3), abbreviated BMO. The negative qualitative answer can already be deduced from earlier results: [Hirshon, *Some cancellation theorems with applications to nilpotent groups* (1977), PDF pp. 1, 8–9](https://doi.org/10.1017/S1446788700018152) gives nonisomorphic torsion-free nilpotent class-three groups \(A,B\) with \(A\times\mathbb Z\cong B\times\mathbb Z\), and recalls his 1975 power-cancellation result. Strip maximal free abelian factors from \(A,B\), obtaining \(A_0,B_0\). The stripped ranks agree: the maximal rank is the number of Smith invariants equal to \(1\) for the image of the center in the free part of the abelianization, and adding a cyclic direct factor increases it by one. Hirshon’s Lemmas 1–2 then give \(A_0\times\mathbb Z\cong B_0\times\mathbb Z\) and necessarily \(A_0\not\cong B_0\). Some \(A_0^n\cong B_0^n\) by power cancellation. The absence of a primitive central image is preserved by a direct power of one group: either the center image is zero in the free abelianization or a fixed prime divides every entry of its inclusion matrix, by the first Smith invariant. Thus these powers give nonunique decompositions in a purely nonabelian group. We do not claim a new qualitative refutation. The claims here are the sharp minimum Hirsch length and an explicit two-factor witness at that length. The family uses a central twist of [Baumslag’s 1975 construction](https://link.springer.com/article/10.1007/BF01214492); [BMO §5](https://arxiv.org/pdf/1510.05632#page=17) gives the underlying individual factors at twist \(u=1\) and uses relatively prime parameters to produce a different example **with** an abelian direct factor. We did not find the minimum-Hirsch statement in targeted searches. Hirshon’s 1977 Theorem 5 proves uniqueness in class two without a Hirsch-length bound, not the class-three threshold here.

## 1. A rationally indecomposable factor with no free central directions can be matched and removed

We say that a torsion-free finitely generated nilpotent group \(B\) is center-tight if \(Z(B)\) is contained in the isolator of \([B,B]\): every central element has a positive power in \([B,B]\). Suppose \(G=B\times A\), where \(B\) is center-tight and its rational Malcev completion \(B_{\mathbb Q}\) is directly indecomposable. In any decomposition of \(G\) into directly indecomposable factors, one factor is isomorphic to \(B\), and the product of all remaining factors is isomorphic to \(A\).

Indeed, let the other decomposition be \(G=\prod_{i=1}^r H_i\), with projections \(p_i:G\to H_i\). By [BMO Proposition 5 and Proposition 18 with Corollary 19](https://arxiv.org/pdf/1510.05632#page=11), refine both rational decompositions into rationally indecomposable factors. The specified factor \(B_{\mathbb Q}\) equals one rational factor of a single \((H_j)_{\mathbb Q}\) modulo \(Z(G_{\mathbb Q})\). Consequently \(B_{\mathbb Q}\subseteq (H_j)_{\mathbb Q} Z(G_{\mathbb Q})\). Intersecting with \(G\) gives \(B\subseteq H_j Z(G)\): in the direct product of the two rationalized factors \((H_j)_{\mathbb Q}\) and \((\prod_{i\ne j}H_i)_{\mathbb Q}\), the complementary component must be central, and its integral part is central in \(\prod_{i\ne j}H_i\) (equivalently use BMO Proposition 21 for this subgroup intersection). Thus
\[
 p_j(b)\equiv b\pmod{Z(G)}\qquad(b\in B).
\]

Write \(p_B:G\to B\) for the original projection. The endomorphism \(p_Bp_j|_B\) is of the form \(b\mapsto b\zeta(b)\), where \(\zeta:B\to Z(B)\) is a homomorphism since its values are central. It kills \([B,B]\) and, by center-tightness and torsion-freeness, also kills \(Z(B)\). Hence this endomorphism is invertible, with inverse \(b\mapsto b\zeta(b)^{-1}\). It follows that \(p_B|_{p_j(B)}\) is an isomorphism onto \(B\), and
\[
 H_j=p_j(B)\ker(p_B|_{H_j})
\]
with trivial intersection. The two subgroups commute: any element \(y\) of the kernel lies in \(A\) and hence commutes with every \(b\in B\). Apply \(p_j\) to that commutation, using \(p_j(y)=y\). Thus the displayed factorization is direct, and indecomposability forces \(H_j=p_j(B)\).

Moreover \(H_j\) is the graph over \(B\) of a homomorphism \(B\to Z(A)\), by \(p_j(b)\equiv b\bmod Z(G)\) and the isomorphism of \(p_B|_{H_j}\). The triangular automorphism multiplying the \(A\)-coordinate by the inverse of that homomorphism takes \(H_j\) to \(B\). Taking the quotient now identifies the respective complementary direct products. This proves the matching and removal claim. In particular, a decomposition in which all but at most one of the factors are center-tight and rationally indecomposable is unique up to equivalence, by successively removing those factors.

## 2. The lower bound \(h\ge10\)

Any nonabelian torsion-free finitely generated nilpotent group \(B\) of Hirsch length at most \(4\), with no nontrivial abelian direct factor, is center-tight and rationally indecomposable. Here are the details.

First, \(B/Z(B)\) is torsion-free: an element with a central positive power commutes with each conjugator by uniqueness of roots in the rational completion. If \(B\) has class two, \(B/Z(B)\) is also free abelian. In the exact sequence from the center to the abelianization, \(Z(B)/[B,B]\) is then a direct summand of \(B^{\rm ab}\) with complementary summand \(B/Z(B)\). If the rank of this central summand were positive, a projection of \(B^{\rm ab}\) to \(\mathbb Z\) would send some central element \(z\) to \(1\); the kernel would give a direct complement to \(\langle z\rangle\) in \(B\). Thus \(Z(B)/[B,B]\) is finite and \(B\) is center-tight.

If \(B\) has class at least three, it has class exactly three and Hirsch length \(4\). This follows from the corresponding rational Lie algebra: its abelianization has dimension at least two and the subsequent nonzero lower central quotients each contribute at least one dimension. For the first fact, if a single vector spanned the abelianization, the bracket subalgebra would equal its bracket with the entire algebra and would vanish by nilpotence. In the class-three case \(B/Z(B)\) is nonabelian, so its Hirsch length is at least \(3\) by the same dimension argument. This makes the center rank one, and the nontrivial central third lower-central term has finite index in it. Again \(B\) is center-tight.

A center-tight group has no abelian rational direct factor. Otherwise the projection to a nontrivial rational abelian direct factor would kill \([B,B]\) and its isolator in \(B\), but would be nontrivial on \(Z(B)\), since every element of the rational factor has some positive power in \(B\) and the factor is central. Finally, two nonabelian rational factors would require dimension at least \(3+3\), impossible when \(h(B)\le4\). This proves the stated rational indecomposability.

Now let \(G\) be purely nonabelian, with \(h(G)\le9\). If it is decomposable, each factor is nonabelian and each decomposition with at least two factors has one factor \(B\) of Hirsch length at most \(4\) (otherwise the length is at least \(5+5\)). This \(B\) is center-tight and rationally indecomposable. Apply §1 to match it with a factor in the other decomposition, remove it, and induct on Hirsch length. The complementary group is still purely nonabelian, as an abelian summand of it would also be one of \(G\). This proves the lower bound.

## 3. The Hirsch-10 witness

For \(5\nmid u\), define \(P_u\) as the semidirect product of the free abelian group with basis \(a,s,d,f\) and the infinite cyclic group on \(t\), with conjugation
\[
 a^t=a s^5 f^{-u},\qquad s^t=sd,\qquad d^t=d,\qquad f^t=f.
\tag{1}
\]
This is an invertible integer unipotent action, so the group is torsion-free of Hirsch length five. If \(b=s^5 f^{-u}\), its derived group is \(\langle b,d\rangle\), and \([b,t]=d^5\), with \(d\) central, so the class is three. Its center is \(\langle d,f\rangle\): a nonzero power of \(t\) does not commute with \(s\), and within the rank-four abelian subgroup the fixed elements of (1) are exactly its \(d,f\) subgroup. Thus \(Z(P_u)\cap[P_u,P_u]=\langle d\rangle\), and \(P_u/Z(P_u)\) is the rank-three group with generators \(\bar a,\bar s,\bar t\), \(\bar s\) central and \([\bar a,\bar t]=\bar s^5\), whose center is infinite cyclic on \(\bar s\).

In \(P_u^{\rm ab}\) the only relations on \(a,t,s,d,f\) are \([d]=0\) and \(5[s]=u[f]\). Since \(\gcd(5,u)=1\), this is free abelian on \([a],[t]\) and one further primitive generator, with \([f]\) equal, up to sign, to five times that last generator. This excludes an abelian direct factor by the primitive-central-image test. A split into two nonabelian factors would induce a split of \(P_u/Z(P_u)\) into two nontrivial finitely generated torsion-free nilpotent factors. Their centers would both have positive rank, impossible in a group with cyclic center. It follows that \(P_u\) is directly indecomposable.

If \(\phi:P_u\to P_v\) is an isomorphism, denote the target generators by primes. It maps \(f\) to \(f'^\epsilon\bmod \langle d'\rangle\) for some \(\epsilon=\pm1\), because \(Z(P_u)/(Z(P_u)\cap[P_u,P_u])\) is infinite cyclic on the class of \(f\). It maps \(s\) to \(s'^\eta\bmod Z(P_v)\), with \(\eta=\pm1\), by the cyclic center of the quotient. Thus \(\phi(s)=s'^\eta f'^k d'^\ell\). Applying \(\phi\) to the abelianized relation \(5[s]=u[f]\) gives
\[
 \eta v +5k=\epsilon u,
\tag{2}
\]
because \([f']\) has infinite order. In particular, \(P_1\) is isomorphic to neither \(P_2\) nor \(P_3\).

Take two copies of \(P_1\), using indices 1 and 2 on their generators. Replace their central basis \(f_1,f_2\) by
\[
 g_1=f_1^3f_2^{10},\qquad g_2=f_1^5f_2^{17}
\]
(the exponent matrix has determinant \(51-50=1\)), and replace \(s_1,s_2\) by
\[
 s'_1=s_1 f_1 f_2^4,\qquad s'_2=s_2 f_1^3 f_2^{10}.
\]
In \(P_1^2\) one then has \((s'_1)^5=b_1g_1^2\) and \((s'_2)^5=b_2g_2^3\), while \((s'_i)^{t_i}=s'_i d_i\) and \(a_i^{t_i}=a_i b_i\). The groups generated by \((a_i,s'_i,d_i,g_i,t_i)\) therefore have the defining actions of \(P_2\) and \(P_3\). They give an actual internal direct product: the two groups commute (the altered coordinates differ from old ones only by central elements, and \(b_i\) is unchanged); the eight abelian generators \(a_i,s'_i,d_i,g_i\) together form a basis of the original abelian rank-eight kernel, by the unimodular \(f\)-change and the shifts of \(s_i\); the \(t_i\) occupy independent coordinates of the cyclic-product quotient. These facts give both embeddings, trivial intersection, and generation. Finally, \(P_1^2\) itself has no abelian direct factor, since the image of its center is contained in \(5(P_1^2)^{\rm ab}\). Therefore \(P_1\times P_1\cong P_2\times P_3\) is the claimed pair with no isomorphism match by (2).

The change of basis is not specific to the chosen small integers: for a fixed prime \(\ell\), replacing \(5\) by \(\ell\), a central basis change can send the twists \(u_i\) to \(v_i\) whenever all are units modulo \(\ell\) and \(\prod u_i\equiv\pm\prod v_i\bmod\ell\). Lift the diagonal matrix of residues \(u_i/v_i\) to an integral matrix of determinant \(\pm1\) using the surjectivity of \(\mathrm{SL}_r(\mathbb Z)\to\mathrm{SL}_r(\mathbb F_\ell)\) by elementary generators, after a possible sign change, then shift the \(s_i\) by the integral differences divided by \(\ell\).
