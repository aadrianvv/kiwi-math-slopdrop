# Isaacs–Passman character regularity for split metabelian \(p\)-groups

Research draft, not externally refereed. Same question as the Lazard–Pfaffian companion, with a different hypothesis and proof.

**Theorem.** Let \(G\) be a finite \(p\)-group with a normal abelian subgroup \(A\), an abelian quotient \(P=G/A\), and the following extendibility property: every \(\lambda\in\operatorname{Irr}(A)\) extends linearly to its inertia subgroup \(I_G(\lambda)\). Write \(p^e\) for the largest irreducible character degree. If \(e<p\), then for any \(t\le p-e\) nonidentity elements there is one degree-\(p^e\) irreducible character whose kernel contains none of them. In particular this holds for every split metabelian \(p\)-group \(G=A\rtimes P\) with \(A,P\) abelian, in arbitrary class and exponent. If \(P\) has a regular orbit on \(\operatorname{Irr}(A)\), the conclusion holds with \(e\) replaced **in the threshold \(p-e\) and condition \(e<p\)** by the \(p\)-rank \(k=\dim_{\mathbb F_p}\Omega_1(P)\); in this regular-orbit case no extendibility hypothesis is needed.

The first assertion proves property (*) of [Isaacs–Passman (1968), p. 471](https://msp.org/pjm/1968/24-3/pjm-v24-n3-p08-p.pdf#page=6) in this scope. Their Proposition 1.4 shows that \(p-e\) is sharp in general and Theorem 1.5 already handles all class-two groups. The weaker trivial-intersection question appears as [Passman (2010), Problem 1.4](https://people.math.wisc.edu/~passman/charprob.pdf#page=2) and [Kourovka Notebook 18.77](https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/11/21tkt.pdf#page=133). The split scope is not bounded class: for example the regular permutation action of \(C_p\) on \(\mathbb F_p^{C_p}\) gives a split group of class \(p\), with largest degree \(p\). This does not resolve nonsplit metabelian groups without the character extension property.

## 1. A pencil lemma for largest modular orbits

Let a finite abelian \(p\)-group \(P\) act by automorphisms of a finite abelian \(p\)-group \(V\), written additively. Let \(v\) have maximum orbit size \(p^e\) and let \(w\in V\) be arbitrary. On the following \(p+1\) slots, counted as slots even when vectors coincide,
\[
 v+tw\ \ (t=0,1,\ldots,p-1),\qquad w\ \ (t=\infty),
 \tag{1}
\]
at most \(e\) slots have smaller orbit size. If \(v\) has a regular orbit, at most \(k=\dim_{\mathbb F_p}\Omega_1(P)\) slots do.

Here is the pencil argument. Let \(H=P_v\) and \(K=H\cap P_w\). Restrict to \(V^K\) and divide the action group and all stabilizers by \(K\); this leaves the orbit sizes of the pencil unchanged. For notation, below \(H,P\) denote these reduced groups. Thus \(K=1\). Let \(H_i\) be the stabilizers at the \(s\) bad slots, indexed by their distinct slopes \(t_i\ne0\) in \(\{1,\ldots,p-1,\infty\}\). For \(g_i\in H_i\) set \(T_i=g_i-1\) as an endomorphism of \(V^K\). For a finite slope \(T_i v=-t_i T_iw\); at infinity \(T_iw=0\). Because the \(T_i\) commute, for distinct finite slopes one has \((t_i-t_j)T_iT_j w=0\), hence \(T_iT_jw=0\) (multiplication by a \(p\)-adic unit is invertible). It follows that \(T_iT_jv=0\) too. If one slope is infinity the same conclusions follow by applying its motion to the other relation. These identities hold for every choice of \(g_i,g_j\) in the respective stabilizers.

Let \(B=\bigoplus_i H_i\) and \(M=\ker(B\to P)\) for the product map. For a tuple \((g_i)\in M\), evaluating its product on \(v,w\) and using the cross-motion identities gives
\[
 \sum_i T_i v=\sum_i T_i w=0.
\]
Applying each \(T_i\) to these sums also gives \(T_i^2 v=T_i^2 w=0\). Work over \(\mathbb Z/p^a\mathbb Z\) for \(p^a\) annihilating both \(P\) and \(V\). On \(B\) define \(D\) by multiplying the \(i\)-th coordinate by \(d_i=t_i^{-1}\) in this ring for a finite slope and \(d_i=0\) at infinity. The product of the tuple \(D(g_i)=(g_i^{d_i})\) fixes \(v\): on \(v\) its displacement is
\[
 \sum_i d_i T_i v=-\sum_{t_i\ne\infty} T_iw=0.
\]
Here the single-coordinate power acts on \(v,w\) by \(I+d_i T_i\) because the square kills these vectors; the cross-products still vanish. Thus the product image of \(D(M)\) is in \(H\).

For \(s\ge1\) define \(M_j=\{x\in M:D^i x\in M\ \text{for }0\le i\le j\}\). Each successive index \(|M_{j-1}:M_j|\) is at most \(|H|\): apply \(D^{j-1}\) into \(M\), then \(D\) and the product map, whose image lies in \(H\) and whose kernel on \(M_{j-1}\) is \(M_j\). The residues of the \(d_i\) modulo \(p\) are all distinct. Therefore every coordinate projection on \(B\) is a polynomial in \(D\) of degree at most \(s-1\) by the Lagrange interpolation formula over \(\mathbb Z/p^a\mathbb Z\), with all the required differences units. If \(x\in M_{s-1}\), each coordinate projection of \(x\) lies in \(M\); the product map is injective on each coordinate subgroup, so \(x=0\). Hence
\[
 \prod_i |H_i|=|M|\cdot|\operatorname{im}(B\to P)|
 \le |H|^{s-1}|P|.
 \tag{2}
\]
Each bad slot has \(|H_i|\ge p|H|\), proving \(p^s\le |P|/|H|=p^e\). In the regular case \(H=1\), so (2)'s proof gives \(M=1\); the nontrivial \(H_i\) form a direct product in \(P\), forcing \(s\le k\). For \(s=0\) none of the filtration is needed.

**Density consequence.** Fix \(v\) and take \(w\) uniform on \(V\). Each of the \(p\) slots other than \(v\) is uniform, since \(t=1,\ldots,p-1\) acts invertibly and the infinity slot is \(w\). Thus the fraction of vectors with smaller orbit is at most \(e/p\), or at most \(k/p\) when there exists a regular orbit. The argument requires neither a vector space nor semisimplicity of the action.

## 2. Transfer to characters and avoid all prescribed elements

Under extendibility, Clifford theory and Gallagher's theorem give exactly the irreducibles above the \(P\)-orbit of \(\lambda\) by inducing the linear characters \(\tilde\lambda\,\eta\) from \(I_G(\lambda)\), where \(\tilde\lambda\) is one extension and \(\eta\) runs over the linear characters of \(P_\lambda=I_G(\lambda)/A\). Their common degree is \(|P:P_\lambda|\). For a split \(A\rtimes P\), \(\tilde\lambda(ag)=\lambda(a)\) on \(A\rtimes P_\lambda\) is a linear extension. If there is a regular orbit, its characters induce irreducibly from \(A\) with degree \(|P|\). Any character above an orbit with nontrivial \(P_\lambda\) has degree at most \(|P:P_\lambda|\sqrt{|P_\lambda|}<|P|\), by the dimension-square sum of projective representations of the inertia quotient (or the identical relative degree-square identity). Thus, in the regular-orbit case, maximal degree is still exactly the largest orbit size and all maximal slots automatically have linear extensions.

Let \(b=e\), or \(b=k\) in the regular case, and assume \(b<p\). If \(e=0\), the group is abelian, and at most \(p\) proper dual subgroups cannot cover its dual: each has relative size at most \(1/p\), and they all contain zero, giving strict overlap at equality. Now \(e>0\); in the regular case this also implies \(k>0\). For each listed element \(a\) in \(A\), the condition \(\lambda(a)=1\) rules out a set of relative size at most \(1/p\) in \(\operatorname{Irr}(A)\). The set of nonmaximal orbits has relative size at most \(b/p\). With at most \(p-b\) listed elements the union does not cover: if the sum of bounds equals one, at least one listed element is in \(A\) and both its excluded subgroup and the nonmaximum set contain the trivial character. Thus choose a maximal-orbit \(\lambda\) nontrivial on each of the prescribed elements lying in \(A\).

The inertia subgroup \(I=I_G(\lambda)\) is normal since \(P\) is abelian. An induced character vanishes on the elements outside \(I\), so none of those elements belongs to its kernel. For a prescribed \(x\in I\setminus A\) its value under the inducing linear character is \(\tilde\lambda(x)\eta(xA)\), and equality to 1 rules out at most one coset of a subgroup of relative size at most \(1/p\) in the dual of \(P_\lambda\). There are fewer than \(p\) such elements, because \(b>0\). Choose \(\eta\) avoiding them all. For each prescribed element in \(I\), the inducing character is itself nontrivial on that element; it occurs in the restriction of the induced representation to \(I\), so the element cannot belong to the induced kernel. This proves the claim.

**Priority.** The character-theoretic transfer uses standard Clifford–Gallagher theory. The new step is the modular largest-orbit pencil bound, including nonregular maximum size and arbitrary finite abelian \(p\)-group modules. The coprime/completely reducible regular-orbit literature (e.g. [Keller–Yang](https://arxiv.org/abs/1407.6436) and [Sambale](https://arxiv.org/abs/1702.05242)) addresses a different action regime; targeted searches for the split-metabelian (*) conclusion and the noncoprime pencil/density bound found no exact antecedent. The Lazard companion uses an alternating Pfaffian and neither subsumes this all-class split result nor is implied by it.