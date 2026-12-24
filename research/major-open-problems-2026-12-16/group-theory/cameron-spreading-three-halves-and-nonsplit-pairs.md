# Spreading and rational irreducibility agree for \(3/2\)-transitive actions

**Theorem.** Let \(G\) be a finite \(3/2\)-transitive permutation group, with the convention that the off-point suborbits all have the same size greater than one. Then \(G\) is spreading if and only if its rational augmentation module is irreducible (the \(\mathbb Q I\) property).

A direct field construction is the new step. For **any** prime power \(q\), let \(\Omega_q\) be the nonsplit pairs, the two-element sets \(\{z,z^q\}\) with \(z\in\mathbb F_{q^2}\setminus\mathbb F_q\). If \(M=(q-1)/\gcd(2,q-1)\) is composite, then \(\mathrm{P}\Gamma\mathrm L(2,q)\) on \(\Omega_q\), and hence every transitive subgroup of this action, is non-spreading. In fact there are two ordinary nontrivial subsets of sizes dividing \(|\Omega_q|\) witnessing this, with every intersection exactly \(q/\gcd(2,q)\). We make no classification of nonsplit-pair actions in odd characteristic when \(M\) is prime.

**Exact priority.** [Cameron's *Synchronization: Exercises, problems,* §7 Open Problems #1](https://cameroncounts.wordpress.com/wp-content/uploads/2014/12/extras.pdf#page=3) and [Araújo–Cameron–Steinberg, *Between primitive and 2-transitive*, EMS Surv. Math. Sci. 4 (2017), §7.9](https://arxiv.org/pdf/1511.03184#page=73) ask whether any spreading group is not \(\mathbb Q I\) (see also [published Problem 12.2, p. 170](https://ems.press/content/serial-article-files/36997#page=70)). The theorem excludes such an example in the entire \(3/2\)-transitive class, **not** among all primitive groups. The affine equivalence and the symmetric-group subset witnesses are already in that survey, and its known \(3/2\)-transitive and \(\mathbb Q I\) classifications alone do not imply the new field construction. Targeted primary searches for spreading, the nonsplit torus or dihedral action, and the Mersenne condition, and direct Cinna/Kiwi code searches did not locate the complementary multiplicative-class witness.

## 1. The nonsplit pairs

A transitive group on \(\Omega\) is non-spreading if some nontrivial multiset \(A\) and nontrivial set \(B\) satisfy \(|A|\mid|\Omega|\) and \(|A* gB|\) is constant for all \(g\). Here \(A* gB\) counts the multiplicities of \(A\) over \(gB\); nontrivial excludes constant multisets and singleton supports. Our \(A,B\) are ordinary proper subsets of size at least two. One can equivalently keep \(A,B\) in this order and count \(|A\cap g^{-1}B|\).

Put \(F=\mathbb F_q,E=\mathbb F_{q^2}\), with conjugation \(\bar z=z^q\). The Möbius action over \(F\) is well defined on \(\Omega_q\), since a nonreal input is never a pole and stays nonreal. It is transitive: if \(z,z'\in E\setminus F\), then \(z'=az+b\) for some \(a\in F^\times,b\in F\). The size is \(q(q-1)/2\), and the stabilizer in \(\mathrm{PGL}(2,q)\) is the normalizer of the nonsplit torus fixing \(z,\bar z\) individually: that torus identifies with \(E^\times/F^\times\), and the conjugation of \(E\) as a two-dimensional \(F\)-space swaps the eigenlines. Thus this realizes the usual nonsplit dihedral coset action.

Let
\[
 {\cal C}=F^\times/\{\pm1\},
\]
where \(\{\pm1\}=\{1\}\) in characteristic two. Since \(|{\cal C}|=M\) is composite, choose any proper nontrivial subgroup \(H\) of \({\cal C}\), and a set \(K\) of representatives of its cosets. The product map \(H\times K\to{\cal C}\) is bijective. It is also bijective if \(K\) is replaced by any translate of any field-power image of \(K\), since \(H\) is preserved by such powers. Brackets \([\,\cdot\,]\) denote classes in \({\cal C}\).

For \(g(z)=(az+b)/(cz+d)\) we use
\[
                g(z)-g(\bar z)
          =\frac{(ad-bc)(z-\bar z)}{\operatorname{N}(cz+d)} . \tag{1}
\]
A field automorphism sends the difference parameter to a field power, up to a common factor in \(F^\times\) if a trace-zero coordinate basis is chosen. Therefore it suffices to count intersections for Möbius transformations, permitting \(K\) to be any transversal as above.

## 2. Even characteristic

A nonsplit pair has difference parameter \(y=z+\bar z\in F^\times\), with \(q/2\) pairs per \(y\). Let \(A\) contain all pairs with \(y\in H\) and \(B\) all with \(y\in K\), so both sizes divide \(|\Omega_q|=(q/2)M\). We count pairs in \(A\) whose image has parameter in \(K\).

If \(c=0\), (1) gives \(y'=(a/d)y\), and \(H\) meets the scalar-translated transversal in exactly one element. There are \(q/2\) pairs. Suppose \(c\ne0\), and put \(\kappa=(ad-bc)/c^2\in F^\times\). For proposed parameters \(y\in H,y'\in K\), the translated pair \(w=z+d/c,\bar w\) must have trace \(y\) and norm \(\kappa y/y'\). There is one such nonsplit pair precisely when
\[
 t^2+yt+\kappa y/y'
\quad\text{is irreducible over }F,\quad\text{i.e.}\quad
 \operatorname{Tr}_{F/\mathbb F_2}\!\left(\frac{\kappa}{yy'}\right)=1.
\]
Indeed, the image of \(x\mapsto x^2+x\) is the trace-zero hyperplane. For each \(y,y'\) this gives zero or one pair, and \(yy'\) runs over \(F^\times\) exactly once. Hence the count is \(q/2\), independently of \(g\).

## 3. Odd characteristic

Choose \(\iota\in E\) with \(\iota^2=D\in F^\times\) nonsquare and \(\bar\iota=-\iota\). Write a pair as \(\{x+\iota t,x-\iota t\}\), \(x\in F,t\in F^\times\), with parameter \([t]\in{\cal C}\). There are \(q\) pairs per class \([t]\). Use \(A,B\) defined by the parameters in \(H,K\), so both sizes divide \(|\Omega_q|=qM\). If \(c=0\), \(t'\) is a scalar multiple of \(t\); again exactly one parameter matches, giving \(q\) pairs.

If \(c\ne0\), fix representatives \(t,u\) of the source and target classes in \(H,K\). The translated pair has form \(\{x+\iota t,x-\iota t\}\). By (1) its norm must be \(x^2-Dt^2=\pm\kappa t/u\), where \(\kappa=(ad-bc)/c^2\). These two right sides are distinct and nonzero. If \(\eta\) is the quadratic character on \(F\), extended by \(\eta(0)=0\), the number of pairs for these two classes is
\[
                     2+\eta\!\left(D+\frac{\kappa}{tu}\right)
                       +\eta\!\left(D-\frac{\kappa}{tu}\right).
\]
The choice of either representative \(t,u\) only permutes the last two terms. The product classes \([tu]\) cover \({\cal C}\) exactly once. Thus the total of the two character terms is \(\sum_{v\in F^\times}\eta(D+v)=-\eta(D)=1\), and the total count is \(2M+1=q\).

## 4. Closing the \(3/2\)-transitive classification

The \(\mathbb Q I\) property always implies spreading: for a nonempty proper subset \(B\), its centered indicator is nonzero and its \(G\)-translates span the rational augmentation module under irreducibility. A constant-intersection multiset \(A\) would have centered vector perpendicular to that span, so it is constant.

An imprimitive transitive action is neither property: a block and a transversal witness non-spreading, and the block-constant vectors give a proper nonzero rational augmentation submodule. For primitive \(3/2\)-transitive actions, [Bamberg–Giudici–Liebeck–Praeger–Saxl, *The classification of almost simple \(3/2\)-transitive groups*, Theorems 1.1–1.2](https://arxiv.org/pdf/1103.6069v3#page=1) reduce to the affine actions, the 2-transitive actions, the actions of \(A_7,S_7\) on unordered pairs, and the nonsplit-pair actions at \(q=2^f\ge8\) (the almost simple groups there are \(\mathrm{PSL}(2,q)\) and, for \(f\) prime, \(\mathrm{P}\Gamma\mathrm L(2,q)\)). In the affine case spreading is already equivalent to \(\mathbb Q I\) by Araújo–Cameron–Steinberg, published Theorem 7.8. Two-transitive actions are \(\mathbb Q I\). In the \(A_7,S_7\) actions take \(A\) to be the seven 2-sets forming a 7-cycle, and \(B\) the star of all pairs containing one point: every translated star meets the cycle in two pairs, and \(7\mid21\). This is the old subset witness in the same survey, valid also for the subgroup \(A_7\).

In even characteristic, if \(q-1\) is composite, §2 proves non-spreading. If \(q-1\) is prime, [Dixon, *Permutation representations and rational irreducibility*, Bull. Austral. Math. Soc. 71 (2005), Theorem 11](https://people.math.carleton.ca/~jdixon/QI-groups.pdf), equivalently BGLPS Corollary 1.6 for these almost simple actions, gives \(\mathbb Q I\). This completes the equivalence.