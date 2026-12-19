# Cameron–Bailey: exact four- and five-place inversion classifications

**Theorem.** For a group \(G\), write \(P_k\) if every indexed \(k\)-tuple, with repetitions allowed, has an automorphism carrying its multiset of entries to its inverse multiset. Then
\[
 P_4\iff G\text{ is abelian or }G\cong Q_8\times E
 \quad(E\text{ an elementary abelian }2\text{-group}),
 \qquad
 P_5\iff G\text{ is abelian or }G\cong Q_8.
\]
These proofs apply to infinite groups as well. If a nonabelian group has \(P_5\) it does not have \(P_6\), so \(Q_8\) is the unique nonabelian group attaining the upper threshold.

**Original scope and priority.** [Cameron, old problem list, Problem 30(2)](https://cameroncounts.github.io/web/QM/oldprob.html) asks for finite groups allowing simultaneous inversion via an automorphism and a permutation, for “any \(k\) elements of \(G\)”. The dated 12 March 2001 addition credits R. A. Bailey with the sharp upper bound \(k=5\) for the nonabelian case and expressly leaves the classification of extremizers open. The tuple interpretation is explicit here: the source does not require distinct elements, unlike its explicit distinctness qualification in Problem 27. The proof does not classify the different variant with only subsets of size \(k\), does not answer Question 30(1), and does not classify \(P_1,P_2,P_3\). A targeted literature search for Cameron/Bailey's formulation, simultaneous multiset inversion, and quaternion extremizers found the posted bound but no exact prior for these two classifications. The upper endpoint bound itself is credited to Bailey.

## 1. Four-place necessity

Take any noncommuting \(x,y\). The three elements \(x,y,xy\) are pairwise distinct and nonidentity. Applying \(P_4\) to \([x,x,y,xy]\) forces the doubled entry \(x\) to go to \(x^{-1}\). If the two singleton entries went to their inverses without exchange, multiplicativity would give \(x^{-1}y^{-1}=(xy)^{-1}\), impossible. So \(y\) goes to \((xy)^{-1}\) and \(xy\) goes to \(y^{-1}\). In particular
\[
 x^{-1}y^{-1}x^{-1}=y^{-1},\qquad y^{-1}xy=x^{-1}.
\]
Exchanging \(x,y\) gives \(x^{-1}yx=y^{-1}\) as well. With \([x,y]=x^{-1}y^{-1}xy\) these give \([x,y]=x^{-2}\) and \([y,x]=y^{-2}\). The commutators are inverse to one another, so \(x^2=y^{-2}\). Hence \(y\) centralizes \(x^2\), yet also inverts it by the first conjugation identity; therefore \(x^4=1\). Noncommutation excludes \(x^2=1\), and similarly \(y^2=x^2\ne1\).

Any two noncentral elements have a common noncommuter, since the union of their two proper centralizer subgroups cannot cover a group. Consequently the square of every noncentral element is the same nontrivial involution \(t\), and \(t\) is central because conjugation preserves the set of noncentral elements. If \(z\in Z(G)\) and \(x\) is noncentral, then \(xz\) is noncentral and \((xz)^2=x^2z^2=t\), so \(z^2=1\). All commutators belong to \(\{1,t\}\), by the previous calculation for noncommuting pairs. Thus \(G\) is class two, \(Z=Z(G)\) is elementary abelian, and \(V=G/Z\) is an \(\mathbf F_2\)-vector space.

Define \(q:V\to\mathbf F_2\) by \(x^2=t^{q(xZ)}\). This is well-defined and equals 1 at each nonzero vector, and its polar form \(\beta\) is alternating bilinear by the class-two square/commutator identity. In particular \(\beta(u,v)=1\) for any distinct nonzero \(u,v\). Three independent \(u,v,w\) would give \(\beta(u,v+w)=\beta(u,v)+\beta(u,w)=0\), a contradiction. Hence \(\dim V=2\) in the nonabelian case. For any basis lifts \(x,y\), the subgroup \(H=\langle x,y\rangle\) has the eight distinct elements \(x^a y^b t^c\) with \(a,b,c\in\{0,1\}\) and the quaternion relations \(x^2=y^2=t=[x,y]\). So \(H\cong Q_8\) and \(H\cap Z=\langle t\rangle\). A vector-space complement \(E\) of \(\langle t\rangle\) in \(Z\) then yields \(G=H\times E\).

## 2. Four-place sufficiency

In an abelian group inversion itself is an automorphism. For \(G=Q_8\times E\), write elements on noncentral quaternion axes as \((\epsilon a,e)\) for \(a=i,j,k=ij\), \(\epsilon=\pm1\), and write \(E\) additively. A signed permutation of the three axes, fixing the two central quaternion elements \(1,-1\), is an automorphism of \(Q_8\) exactly when its determinant is \(+1\): the images of two distinct axes generate, and the multiplication rule \(ij=k\) prescribes the orientation of the third. Quaternion inversion as a permutation is the signed-axis operation \(-I_3\) and fixes the center.

An operation \(F\) consisting of a signed axis permutation of determinant \(-1\), together with a shear adding \(L(aZ(Q_8))\) to the \(E\)-coordinate for a linear map \(L:Q_8/Z(Q_8)\to E\), can therefore be composed with inversion to get a group automorphism. Indeed the factor on \(Q_8\) then has determinant \(+1\); the \(E\)-addition is a homomorphism in the quaternion factor and \(E\) has exponent two. Such an \(F\) fixes \(Z(G)\) pointwise.

For a multiset \(M\) of at most four entries, it suffices to find such an \(F\) preserving \(M\), so that inversion after \(F\) sends \(M\) to \(M^{-1}\). If an axis is absent, reverse its sign alone and use zero shear. Otherwise at least two axes each contain exactly one entry, counting multiplicity. Suppose these entries are \((\epsilon a,e)\), \((\delta b,f)\). Transpose \(a,b\) and multiply both transposed axes by the common sign \(\epsilon\delta\), fixing the third axis with sign \(+1\). This has determinant \(-1\). Take \(L(aZ(Q_8))=L(bZ(Q_8))=e+f\), and consequently \(L=0\) on the third axis. The two entries exchange and every other entry is fixed. This proves \(P_4\).

## 3. Five places and Bailey's endpoint

By padding shorter multisets with identity entries, \(P_5\) implies \(P_4\). Suppose \(G=Q_8\times E\), let \(x=i,y=j\) in the quaternion factor, and take \(c\in E\setminus\{1\}\) if \(E\ne1\). Apply \(P_5\) to
\[
 [x,y,y,xy,xyc].
\]
In \(G/Z(G)\) the three nonzero axes have total multiplicities \(1,2,2\), respectively. Any putative automorphism fixes the singleton axis of \(x\), because the inverse multiset has the same quotient multiplicities. It fixes the \(y\)-axis because the sole doubled actual entry has to go to the sole doubled inverse entry \(y^{-1}\). Thus the third axis is fixed too; necessarily \(x\mapsto x^{-1}\), \(y\mapsto y^{-1}\). But \(x^{-1}y^{-1}=t(xy)^{-1}\), which is neither \((xy)^{-1}\) nor \((xyc)^{-1}=c(xy)^{-1}\), since \(c\notin\{1,t\}\). This contradiction excludes nontrivial \(E\).

For \(Q_8\) itself, fix a multiset of at most five entries. The \(+\) and \(-\) counts on each quaternion axis form a pair. If these counts are equal on any axis (including an absent axis), sign reversal on that axis preserves the multiset and has determinant \(-1\). Otherwise consider the three unordered count pairs. If all three were distinct, their totals would sum to at least \(1+2+3=6\): there is just one unbalanced unordered count pair of total one, and just one of total two. Hence two axes have the same unordered count pair. Transpose those axes with zero or two sign reversals, to preserve the corresponding counts, fixing the third axis. This again has determinant \(-1\). In both cases compose the resulting multiset symmetry with inversion to obtain an automorphism, as above.

Finally, for any noncommuting \(x,y\), the six-entry multiset \([x,y,y,xy,xy,xy]\) forces each of the three distinct elements \(x,y,xy\) to go to its own inverse, by the distinct multiplicities, which contradicts multiplicativity. This also directly recovers Bailey's upper bound in this interpretation.