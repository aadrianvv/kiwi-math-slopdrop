# Genuine Frobenius Parker vectors with arbitrarily long chains of non-Frobenius realizations

## Question and prior scope

[Cameron's permutation-group problems, Problem 11](https://webspace.maths.qmul.ac.uk/p.j.cameron/pgprob.html) asks whether sharing a Parker vector with a Frobenius group, respectively a 2-transitive group, forces the same property. The first implication is false even when the comparator has a nontrivial Frobenius complement: there are arbitrarily long strictly nested chains of transitive groups with its Parker vector, only the smallest of which is Frobenius. For the second implication, we give a positive result specifically when the comparator is sharply 2-transitive of even degree. This is not a solution of the unrestricted 2-transitive question.

Cameron's [*Partitions and permutations*, §4](https://webspace.maths.qmul.ac.uk/p.j.cameron/preprints/parper.pdf#page=7) gives Parker's averaging formula used below. Gewurz's [1998 thesis, §2.3, Propositions 2.3.1–2.3.3](https://www.academia.edu/45399208/Sui_vettori_di_Parker_e_concetti_correlati) determines Frobenius vectors and gives a sufficient condition involving the Parker vector of the candidate's **actual point stabilizer**. Its small-degree tables already include regular/nonregular transitive groups of exponent 3 sharing a vector; in conventions allowing regular Frobenius actions, that alone gives a degenerate negative. The construction below has a genuine nontrivial cyclic complement and arbitrarily many distinct enlargements. Related background includes Gewurz, [*Reconstruction of permuting groups from their Parker vectors* (2000)](https://doi.org/10.1515/jgth.2000.021) and his [2003 linear and affine group computations](https://doi.org/10.1016/S0024-3795(02)00688-2). The targeted comparison did not locate this nested construction or the even-degree criterion; the 2000 full article was not available for direct inspection.

Write c_j(g) for the number of length-j cycles of g. The j-th Parker coordinate is the number of conjugation orbits on directed j-cycles that occur in some element of G. In particular
\[
p_j(G)=\frac{j}{|G|}\sum_{g\in G}c_j(g).
\tag{1}
\]
Indeed, for a cycle c in such an orbit, if the pointwise stabilizer of its support has size s, its cycle centralizer in G has size js: all j cyclic rotations occur, because c occurs in a group element. There are exactly s elements of G that restrict to c on its support. Thus the orbit has |G|/(js) cycles and contributes |G|/j to the sum. In particular p_1=1 means transitivity for a finite permutation group.

## 1. Nested non-Frobenius realizations

Let q be a power of an odd prime p and m>1 an odd divisor of q−1. Choose \(\lambda\in\mathbb F_q^\times\) of order m. Take \(U=\mathbb F_q^a\), \(V=\mathbb F_q^b\) with \(a,b\ge1\), and let \(n=q^{a+b}\). For each linear subspace \(\mathcal B\subseteq\operatorname{Hom}_{\mathbb F_q}(U,V)\), define \(N_\mathcal B\) on \(U\oplus V\) by the maps
\[
T_{A,B,C}(u,v)=(u+A,v+Bu+C),\quad A\in U,\quad B\in\mathcal B,\quad C\in V.
\]
These maps form a group: composition adds the A and B parameters and adds the C parameters with an extra term \(BA'\). They act faithfully and transitively, as they contain every translation. Their i-th powers are
\[
T_{A,B,C}^{\,i}(u,v)=
\left(u+iA,\ v+iBu+\binom{i}{2} BA+iC\right),
\]
so the group has exponent p (here p is odd). Let \(\sigma(u,v)=(\lambda u,\lambda^2v)\). Conjugation by \(\sigma\) multiplies the parameters \(A,B,C\) by \(\lambda,\lambda,\lambda^2\), respectively. Hence every nonidentity power of \(\sigma\) acts fixed-point-freely on \(N_\mathcal B\setminus\{1\}\); oddness of m makes both scalar multipliers nontrivial. The semidirect product
\[
G_\mathcal B=N_\mathcal B\rtimes\langle\sigma\rangle
\]
has order \(m q^{a+b+\dim\mathcal B}\) in the displayed action: the action of the complement on the U coordinate has no nonidentity element in \(N_\mathcal B\).

The group \(G_0\) is Frobenius. Nonidentity translations have no fixed point, and an affine map with linear part \(\sigma^j\ne1\) has a unique fixed point because \(I-\sigma^j\) is invertible. The point stabilizer is the cyclic group of order m, so this is not a regular action. On the other hand, for \(0\ne B\in\mathcal B\), \(T_{0,B,0}\) is nonidentity and fixes \(\ker B\times V\), which has at least \(q^b>1\) points. Thus every \(G_\mathcal B\) with \(\mathcal B\ne0\) is not Frobenius.

For \(j\not\equiv0\bmod m\), let \(\phi_j\) denote the automorphism of \(N_\mathcal B\) induced by \(\sigma^j\). The finite-set map \(g\mapsto g^{-1}\phi_j(g)\) is bijective: equality for g and h makes \(hg^{-1}\) fixed by \(\phi_j\), so \(h=g\). Therefore all elements of the coset \(N_\mathcal B\sigma^j\) are conjugate to \(\sigma^j\). If \(\sigma^j\) has order d, both of its scalar multipliers have order d. It fixes the origin and every other point lies in a length-d cycle, including when d is composite.

In \(N_\mathcal B\) itself only lengths 1 and p occur. An average of 1 fixed point per group element follows from transitivity, by summing over points the probability of being fixed. Thus the average number of p-cycles in that coset is \((n-1)/p\). Each of the m cosets has the same weight in (1), and for each \(d>1\) dividing m there are \(\varphi(d)\) cosets whose representative has order d. The common Parker vector is therefore
\[
p_1=1,\qquad p_p=\frac{n-1}{m},\qquad
p_d=\frac{\varphi(d)(n-1)}{m}\quad(1<d\mid m),
\]
with all other coordinates zero. There is no overlap between p and divisors of m. A complete flag of subspaces \(\mathcal B\) gives \(ab+1\) strictly nested groups of degree n, the largest having order \(q^{ab}\) times that of the Frobenius member. For example, \(q=7,m=3,a=b=1\) gives degree 49 and orders 147 and 1029, with \(p_1=1,p_3=32,p_7=16\).

## 2. Recognition against a sharply 2-transitive even-degree comparator

**Criterion.** Let G be a transitive faithful permutation group of degree \(n\ge2\) a power of 2. If \(p_2(G)=1\) and \(p_{2j}(G)=0\) for every \(j>1\) (with coordinates above n understood as zero), then G contains a sharply 2-transitive subgroup.

To prove it, let P be a Sylow 2-subgroup and \(\alpha\) a point. The orbit of \(\alpha\) under P has size
\[
[P:P\cap G_\alpha]\ \ge\ |G|_2/|G_\alpha|_2=n,
\]
where \(|H|_2\) is the 2-part of \(|H|\). Thus P is transitive. Since all cycle lengths of a 2-element are powers of two, the hypothesis forbidding lengths at least four makes P elementary abelian. A faithful abelian transitive group is regular: every element of a point stabilizer then stabilizes all points. It follows that \(|P|=n\), and all involutions of G are fixed-point-free.

No nonidentity odd-order h can centralize an involution i. Otherwise take a cycle of h of odd length \(s>1\). If i preserved it, it would commute on that support with an s-cycle, hence be a power of the s-cycle of order dividing two and would fix that support pointwise. Consequently i swaps it with another h-cycle of the same length. The action of ih on the union has a cycle of length \(2s\): a return requires both an even number of applications, to return to the initial support, and a multiple of s, to return within that support. This contradicts \(p_{2s}=0\). Therefore \(C_G(i)\) is a 2-group by Cauchy's theorem, and it is the unique Sylow 2-subgroup containing i: every such Sylow is abelian and lies in this centralizer. This argument, rather than absence of \(2s\)-cycles alone, also rules out mixed even orders. Indeed, an element of even order \(>2\) has 2-part of order at most two and otherwise has nontrivial odd part commuting with it.

Writing \(n_2\) for the number of Sylow 2-subgroups, the number of involutions is exactly \(n_2(n-1)\), and now only involutions can contribute to \(c_2\). Each contributes \(n/2\) length-two cycles, so \(p_2=2\mathbb E c_2=1\) implies that there are \(|G|/n\) involutions. Since \(n_2=[G:N_G(P)]\), we obtain \([N_G(P):P]=n-1\). The point stabilizer \(N_G(P)_\alpha\) has order n−1 and acts by conjugation freely on \(P\setminus\{1\}\): the centralizer of any such involution is P, whose point stabilizer is trivial. It therefore acts regularly there. The bijection \(x\mapsto x\alpha\) from P to the point set is equivariant under this stabilizer, so the normalizer acts sharply 2-transitively.

Finally, a sharply 2-transitive group of even degree \(n>2\) is a Frobenius group with regular kernel K. A point stabilizer acts transitively by conjugation on \(K\setminus\{1\}\), so all nonidentity elements have the same order, which is two by Cauchy's theorem. Thus n is a power of two and every nonidentity kernel element has n/2 length-two cycles. Elements outside K fix a unique point and hence lie in a conjugate of the point stabilizer, of odd order n−1; their cycles are all odd. Formula (1) gives \(p_2=2(n-1)(n/2)/(n(n-1))=1\) and all higher even coordinates vanish. The same statements are immediate at n=2. A group sharing that Parker vector consequently satisfies the criterion. It is 2-transitive whether or not it itself is sharp.

This is a first-moment cycle invariant; it is substantially weaker than the full cycle index. In particular, the full cycle index gives the orbit count on ordered distinct pairs by averaging \(c_1(c_1-1)\), which is not part of the Parker data.
