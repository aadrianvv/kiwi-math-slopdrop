# Nonabelian groups with far more endomorphisms than partial isomorphisms

## 1. Question and result

In the final remark of [Cameron, *Endomorphisms and partial isomorphisms*, Semigroup Forum 111 (2025), 538–539](https://doi.org/10.1007/s00233-025-10514-5), Cameron asks whether \(|\operatorname{PIso}(G)|>|\operatorname{End}(G)|\) holds for every finite nonabelian group \(G\), having checked it for orders at most 63. Here \(\operatorname{PIso}\) counts all isomorphisms between ordered pairs of subgroups, including the trivial subgroup. The answer to this strict-inequality question is **no**, and the reversed ratio can be arbitrarily large. The earlier [Cameron Old Problem 89](https://cameroncounts.github.io/web/QM/oldprob.html#:~:text=Problem%2089), first posed in the [author's 2009–2010 discussion](https://cameroncounts.wordpress.com/2009/12/05/seen-this-before/) and also recorded as Kourovka Notebook 19.20, asks about **equality**. A strict reversed inequality does not settle that earlier question.

**Theorem.** For a fixed finite \(p\)-group \(H\), put \(E_r=C_p^r\) and \(G_r=H\times E_r\). For \(A\le H\) write \(d(A)=\dim_{\mathbb F_p} A/\Phi(A)\) and \(z(A)=\dim_{\mathbb F_p} Z(A)[p]\), where \(Z(A)[p]\) is the subgroup of central elements killed by \(p\). Let \(\alpha(H)\) be the maximum rank of an elementary abelian subgroup of \(H\), and \(D(H)=\max_{A\le H}(d(A)+z(A))\). Then, as \(r\to\infty\),
\[
 |\operatorname{End}(G_r)|=\Theta_H\!\left(p^{r^2+r(d(H)+\alpha(H))}\right),\qquad
 |\operatorname{PIso}(G_r)|=\Theta_H\!\left(p^{r^2+rD(H)}\right).
\]
In particular, for odd \(p\) and the exponent-\(p\) extraspecial group \(H_n\) of order \(p^{2n+1}\), the ratio \(|\operatorname{End}(G_r)|/|\operatorname{PIso}(G_r)|=\Theta_{p,n}(p^{(n-1)r})\). For an exact witness already at \(p=3,n=2,r=2\), of order \(2187\), the two cardinalities are respectively \(8,241,952,876,767,369\) and \(2,607,970,224,105,603\).

## 2. General direct-product estimates

Recall the finite \(p\)-group facts \(\Phi(A)=A^p[A,A]\) and that a subset generating \(A/\Phi(A)\) generates \(A\). The latter follows by placing any proper subgroup in a maximal subgroup; the former follows because maximal subgroups have index \(p\), and every nonzero vector in the elementary quotient by \(A^p[A,A]\) is excluded by a linear hyperplane.

An endomorphism of \(H\times E_r\) is determined by its four components on the two factors. There are a fixed number of components \(H\to H\), exactly \(p^{rd(H)}\) maps \(H\to E_r\), and \(p^{r^2}\) maps \(E_r\to E_r\). A component \(E_r\to H\) has elementary abelian image of rank at most \(\alpha(H)\), hence at most a fixed multiple of \(p^{r\alpha(H)}\) choices (ignore any necessary commuting conditions for the upper bound). Conversely, every linear map from \((H/\Phi(H))\times E_r\cong E_{r+d(H)}\) to a fixed embedded \(E_{r+\alpha(H)}\) is a distinct endomorphism. This proves the first estimate.

For subgroups \(L\le H\times E_r\), specify \(A=\mathop{\rm pr}_H L\), \(U=L\cap E_r\), and a homomorphism \(A\to E_r/U\). This is a bijective parametrization: the image of \(L\) modulo \(U\) is the graph of that homomorphism, and any such graph gives a subgroup by taking its inverse image. A linear section of \(E_r\to E_r/U\) lifts the graph homomorphism, so \(L\cong A\times E_u\) for \(u=\dim U\). For fixed \(A,u\) the number is
\[
 N(A,u)={r\brack u}_p\,p^{(r-u)d(A)}
 \ \le C_p\,p^{(r-u)(u+d(A))},\qquad C_p=\prod_{j\ge1}(1-p^{-j})^{-1}.
\]

We need cancellation and automorphism counts only for elementary factors. Peel elementary central direct factors from \(A\) to write \(A=A_0\times E_t\) with \(Z(A_0)[p]\subseteq\Phi(A_0)\). To see the termination criterion, a central order-\(p\) element outside \(\Phi(A_0)\) is missed by some maximal subgroup \(M\), so \(A_0=M\times\langle x\rangle\); conversely an elementary direct factor provides such an element. In a group \(A_0\times E_w\), the intrinsic quotient
\[
 Z(A_0\times E_w)[p]\big/\big(Z(A_0\times E_w)[p]\cap\Phi(A_0\times E_w)\big)
\]
has dimension \(w\). If \(A_0\times E_w\cong B_0\times E_{w'}\) with both residual groups satisfying the criterion, then \(w=w'\). Project an isomorphism onto \(B_0\); the component from the central \(E_w\) has values in \(Z(B_0)[p]\subseteq\Phi(B_0)\). The component \(A_0\to B_0\) is therefore surjective modulo the Frattini subgroup, so is surjective and, by orders, an isomorphism.

For the same reason the residual component of an automorphism of \(A_0\times E_w\) is an automorphism of \(A_0\). Conversely, take any such automorphism, arbitrary components \(A_0\to E_w\) and \(E_w\to Z(A_0)[p]\), and an invertible \(E_w\to E_w\). They define an endomorphism since the latter central component commutes, and its map on the Frattini quotient is block triangular with invertible diagonal. This is exactly the condition for it to be an automorphism. Thus, for \(d_0=d(A_0),z_0=z(A_0)\),
\[
 |\operatorname{Aut}(A_0\times E_w)|=
 |\operatorname{Aut}(A_0)|\,p^{w(d_0+z_0)}|\operatorname{GL}(w,p)|.
\]
The last factor is between \(C_p^{-1}p^{w^2}\) and \(p^{w^2}\). Taking the one subgroup \(A\times E_r\) with \(d(A)+z(A)=D(H)\) and all of its automorphisms already gives the required lower bound on \(\operatorname{PIso}\).

For the upper bound, consider projected subgroups \(A=A_0\times E_t\), \(B=B_0\times E_s\) and domain/target subgroup parameters \(u,v\). Only \(B_0\cong A_0\) and \(w=t+u=s+v\) can contribute. With \(q=r-w\), the exponent of the upper bound on \(N(A,u)N(B,v)|\operatorname{Aut}(A_0\times E_w)|\), neglecting a constant factor, is
\[
 (2q+t+s)(w+d_0)+w^2+w(d_0+z_0)
 =r^2+rJ-q^2+q(d_0-z_0-t-s)+(t+s)d_0,\qquad
 J=d_0+z_0+t+s.
\]
In particular \(J=\tfrac12(d(A)+z(A)+d(B)+z(B))\le D(H)\). For fixed \(A,B\), the sum of the \(q\)-dependent terms over all integers \(q\) is finite, by the negative quadratic in \(q\); this also covers \(w>r\). There are only finitely many projected pairs. This gives the upper bound.

## 3. Extraspecial examples

On \(V\oplus\mathbb F_p\) with \(V\) symplectic of dimension \(2n\), use the multiplication
\[
 (x,z)(y,t)=(x+y,z+t+\tfrac12\omega(x,y)).
\]
Bilinearity gives associativity, alternation gives exponent \(p\), and the commutator is \((0,\omega(x,y))\). Its center and derived subgroup are the same line \(Z\), so this is \(H_n\) and \(d(H_n)=2n\). Abelian subgroups project to totally isotropic subspaces of \(V\), of dimension at most \(n\), and the full inverse image of a maximal isotropic subspace is elementary abelian of rank \(n+1\). Thus \(\alpha(H_n)=n+1\) and the maximum \(d(A)+z(A)\) over abelian \(A\) is \(2n+2\).

A nonabelian \(A\le H_n\) contains \(Z=[A,A]\). Its projected subspace has dimension \(2s+a\), where the restricted form has rank \(2s>0\) and radical dimension \(a\). The Frattini subgroup is \(Z\), and the center projects onto that radical. Consequently
\[
 d(A)+z(A)=(2s+a)+(a+1)=2(s+a)+1\le2n+1
\]
because the subspace contains an isotropic subspace of dimension \(s+a\). Hence \(D(H_n)=2n+2\) and \(d(H_n)+\alpha(H_n)=3n+1\), as stated.

## 4. Exact order-2187 certificate by subspace arithmetic

Here are exact counting formulas, in particular spelling out the finite example without any group database. Keep arbitrary odd prime \(p\) for the formulas. Write \(G_r=V\oplus C\), with \(C\) central of dimension \(r+1\), and let \(\ell\) be its distinguished derived line. In these coordinates every subgroup is a linear subspace closed under the bracket: the bracket is the group commutator and \(X+Y=XY[X,Y]^{-1/2}\), where the exponent means the residue \(-1/2\) modulo \(p\). Conversely bracket closure of a linear subspace suffices by the multiplication law. The same identity shows homomorphisms are exactly the bracket-preserving linear maps.

Let
\[
 I_p(n,a)=\prod_{j=0}^{a-1}\frac{p^{2n-j}-p^j}{p^a-p^j},\qquad
 S_p(b)=|\operatorname{Sp}(2b,p)|=p^{b^2}\prod_{i=1}^b(p^{2i}-1).
\]
For \(I_p(n,a)\), successively choose ordered independent isotropic vectors (the orthogonal complement of their \(j\)-dimensional span has size \(p^{2n-j}\)), then divide by the number of ordered bases. The formula for \(S_p\) follows from counting symplectic bases by choosing a nonzero first vector, its partner pairing to 1, and a symplectic basis of their common orthogonal complement. For a subspace \(W\le V\) of dimension \(u=2s+a\), restricted-form rank \(2s\) and radical dimension \(a\), the number of possibilities is
\[
 I_p(n,a)\frac{S_p(n-a)}{S_p(s)S_p(n-a-s)}.
\]
Indeed, specify the isotropic radical \(R\) and then a nondegenerate \(2s\)-space in \(R^\perp/R\); the symplectic group acts transitively by extending bases, with stabilizer the product on the subspace and its orthogonal complement.

For fixed \(W\) and \(C'=L\cap C\) of dimension \(c\), the linear-subspace lifts \(L\) are parametrized by maps \(W\to C/C'\), giving \(p^{u(r+1-c)}\) choices. If \(s=0\), any \(C'\) is allowed and there are \({r+1\brack c}_p\) choices, of group type \(E_{u+c}\). If \(s>0\), \(C'\) must contain \(\ell\) and there are \({r\brack c-1}_p\) choices. Splitting a symplectic basis off \(W\) then gives type \(H_s\times E_{a+c-1}\), where the radical and the complement to \(\ell\) in \(C'\) are central. These types are distinct by their orders and center dimensions. For \(s>0\),
\[
 |\operatorname{Aut}(H_s\times E_j)|=(p-1)S_p(s)|\operatorname{GL}(j,p)|\,p^{j+2s(j+1)}.
\]
To obtain this from Section 2, note that \(Z(H_s)=\Phi(H_s)=C_p\) and \(|\operatorname{Aut}(H_s)|=(p-1)S_p(s)p^{2s}\): the induced map on the symplectic quotient has a nonzero multiplier, each multiplier has a full coset of the symplectic group, and there are \(p^{2s}\) independent central shears.

For the endomorphism count write \(C=\ell\oplus E_r\). A bracket-preserving linear map sends the generator of \(\ell\) to \(\lambda\) times itself. Write \(A:V\to V\), \(B:E_r\to V\) for its noncentral components on \(V\oplus E_r\); all central components on that domain are arbitrary. If \(\lambda\ne0\), \(A\) is a similitude of multiplier \(\lambda\), hence invertible, and the relation \(\omega(Ax,By)=0\) forces \(B=0\). If \(\lambda=0\), the combined image of \((A,B)\) is isotropic, with no additional constraint. Thus
\[
 |\operatorname{End}(G_r)|=p^{(2n+r)(r+1)}
 \left((p-1)S_p(n)+
 \sum_{a=0}^n I_p(n,a)\prod_{j=0}^{a-1}(p^{2n+r}-p^j)\right).
\]
The product counts surjections onto a fixed \(a\)-space, by dual ordered independence.

For \(p=3,n=2,r=2\), the subgroup multiplicities from these formulas are as follows (rows indexed by \(j\)):
\[
\begin{array}{c|r|r|r}
j & E_j & H_1\times E_j & H_2\times E_j\\ \hline
0&1&7290&6561\\
1&1093&32400&324\\
2&33853&4410&1\\
3&43681&40&0\\
4&4720&0&0\\
5&40&0&0
\end{array}
\]
The \(\operatorname{PIso}\) count is the sum over types of squared multiplicity times automorphism count, using \(|\operatorname{GL}(j,p)|=\prod_{i=0}^{j-1}(p^j-p^i)\) for the elementary column. This gives \(2,607,970,224,105,603\). The endomorphism formula gives \(3^{18}[2S_3(2)+1+40(3^6-1)+40(3^6-1)(3^6-3)]=8,241,952,876,767,369\). The asymptotic proof alone already establishes strict reversals; these finite numbers select a concrete example rather than claiming its order is minimal.

## 5. Priority and scope

Cameron proved equality for all finite abelian groups and states the strict direction as an explicit subsequent question in the 2025 paper. The earlier equality characterization is also printed in [Cameron, *Permutation Groups and Transformation Semigroups*, printed p. 8](https://cameroncounts.wordpress.com/wp-content/uploads/2017/03/pgts.pdf#page=13), with no directional formulation there. Searches for the 2025 title or question together with extraspecial groups, reversal, counterexamples, and the comparison repository did not locate the present asymptotic or reversed family. This is a targeted check, not a claim of exhaustive priority.