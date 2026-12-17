# Exact reflected three-deck threshold for every infinite abelian group

**Theorem.** Let \(G\) be an infinite abelian group, with no countability or finite-generation hypothesis. Every finite subset of \(G\) is determined up to translation and inversion by its reflected three-deck if and only if
\[
 \operatorname{Tor}(G)\cong 0,\ C_2,\ C_3,\text{ or } C_5.
\]
Every other infinite abelian group has two finite subsets with equal reflected three-decks which are neither translates nor inverted translates. The negative direction is constructive in specific finite or rank-one subgroups. The argument below is independent of the finite-group classification and its exhaustive small cases.

For a finite set \(A\), put \(d_A(s,t)=\sum_{x\in G}1_A(x)1_A(x+s)1_A(x+t)\) and \(D_A(s,t)=d_A(s,t)+d_A(-s,-t)\). Repetitions are permitted. These data are exactly the usual unoriented multiset three-deck up to redundant factors of two for self-reflected shapes. In a discrete group using \(\widehat A(\alpha)=\sum_{x\in A}\alpha(x)\), its reflected Fourier transform is
\[
 2\operatorname{Re}\big(\widehat A(\alpha)\widehat A(\beta)\overline{\widehat A(\alpha\beta)}\big).
 \tag{1}
\]
In particular equality of decks implies equal cardinality and \(|\widehat A|=|\widehat B|\), either by \(D_A(s,0)\), or setting \(\beta=1\) in (1). We work with nonempty sets; the empty case is immediate.

## 1. Analytic alignment of the free marginal

For two real-analytic complex-valued functions \(U,V\) on a connected real domain, if their real parts and their absolute values agree, then \(V=U\) throughout or \(V=\overline U\) throughout. Indeed
\[
 (\operatorname{Im} V-\operatorname{Im} U)(\operatorname{Im} V+\operatorname{Im} U)=0,
\]
and the identity theorem for real-analytic functions gives the assertion.

Consider \(G=\mathbb Z^r\times T\) with \(T\) finite, \(r\ge1\). On the trivial \(T\)-character let \(F_0(\theta)=\sum_x |A_x|e^{i x\cdot\theta}\), \(G_0(\theta)=\sum_x |B_x|e^{i x\cdot\theta}\), where \(A_x,B_x\subset T\) are the fibers. These are trigonometric polynomials, with \(F_0(0)=G_0(0)>0\). Their zero-sector bispectra are equal or conjugate by the analytic observation applied on all of \(\mathbb R^{2r}\). In the conjugate case first replace \(B\) by \(-B\), which conjugates every bispectrum. In the equal case, near zero the unit phase \(u=G_0/F_0\) obeys \(u(x+y)=u(x)u(y)\). Differentiating in \(y\) at zero shows \(u(x)=e^{i b\cdot x}\) near zero for a real vector \(b\). The identity \(G_0=e^{i b\cdot\theta}F_0\) then holds everywhere by real analyticity. Evaluating at \(0\) and \(2\pi e_j\) gives \(b\in\mathbb Z^r\) by periodicity and \(F_0(0)>0\). Translate \(B\) by \((-b,0)\) to align \(G_0=F_0\). This proves the torsion-free case outright, by Fourier uniqueness, and proves equality of all fiber sizes after alignment in the other cases.

## 2. Positive mixed groups: the three small primes

Take \(T=C_p\), \(p=2,3,5\), and \(\zeta=e^{2\pi i/p}\). Let \(F_j(\theta)=\sum_x e^{i x\cdot\theta}\sum_{h\in A_x}\zeta^{jh}\) and define \(G_j\) similarly. If all \(A_x\) are full or empty, the aligned sizes already give \(B=A\). Otherwise \(F=F_1\) and \(G=G_1\) are nonzero trigonometric polynomials. To see the claim for \(F\), the \(\zeta\)-sum of any nonempty proper subset of \(C_p\) is nonzero: a polynomial with coefficients 0 or 1 and degree at most \(p-1\) can vanish at \(\zeta\) only if it is zero or is \(1+X+\cdots+X^{p-1}\), by the prime cyclotomic polynomial. The claim for \(G\) follows from \(|G|=|F|\).

Apply analytic alignment of signs to the mixed sector \((1,-1,0)\):
\[
 V_A(x,y)=F(x)\overline{F(y)}\,\overline{F_0(x-y)},\qquad
 V_B(x,y)=G(x)\overline{G(y)}\,\overline{F_0(x-y)} .
 \tag{2}
\]
They have the same modulus and the same real part. If \(V_B=V_A\), cancel \(\overline{F_0(x-y)}\) on a neighborhood of the diagonal and then use real analyticity to extend the resulting product identity. Fixing a \(y\) with \(F(y)\ne0\) gives \(G=cF\) everywhere, \(|c|=1\).

If \(V_B=\overline{V_A}\), choose a small ball \(U\) where \(F\ne0\) and \(F_0(x-y)\ne0\) for \(x,y\in U\). With \(h(x)=G(x)/\overline{F(x)}\) on \(U\), (2) gives
\[
 h(x)\overline{h(y)}=R(x-y),\qquad R(z)=F_0(z)/\overline{F_0(z)} .
\]
There are three points \(x,y,z\in U\) with successive differences any sufficiently small prescribed \(u,v\). Multiplying the equations for these two differences shows \(R(u+v)=R(u)R(v)\), since \(|h|=1\). Differentiation therefore gives \(R(w)=e^{i a\cdot w}\) near zero. As in §1, analytic continuation and periodicity give \(F_0(\theta)=e^{i a\cdot\theta}\overline{F_0(\theta)}\) everywhere and \(a\in\mathbb Z^r\). Fixing a point of \(U\) in the equation for \(h\) gives \(G(\theta)=c e^{i a\cdot\theta}\overline{F(\theta)}\) on \(U\), hence everywhere, with \(|c|=1\). Replace \(B\) by \((a,0)-B\). This keeps \(G_0=F_0\) and gives the direct case \(G_1=\overline c F_1\).

It remains to show that a constant \(c\) in the direct case is a \(p\)-th root of unity; merely knowing it is in \(\mathbb Q(\zeta)\) and unimodular would not suffice. Choose a nonempty proper fiber \(A_x\). Coefficient comparison shows that \(A_x,B_x\) have the same size and the same modulus of their first Fourier coefficient. In \(C_p\) for \(p\le5\) this determines a subset up to translation: complement both if necessary to reduce to at most two points, noting that at the nontrivial character complementation changes only the sign. For two points the squared modulus is \(2+2\cos(2\pi d/p)\), which determines the difference \(d\) up to sign, and this determines the unordered pair up to translation. The singleton case is immediate. Thus one such fiber supplies \(B_x=t+A_x\) for some \(t\), and its nonzero coefficient gives \(c=\zeta^t\). Apply \(\zeta\mapsto\zeta^j\) to the *coefficients* of \(G_1=\zeta^t F_1\), for each \(j\in\{1,\ldots,p-1\}\). This yields \(G_j=\zeta^{jt}F_j\); the trivial sector was aligned already. Inverse Fourier transform gives \(B=A+(0,t)\), after the allowed operations.

The same arguments apply if \(r=0\) and \(T\) is one of these small groups: the matched size and first Fourier modulus alone give the single-fiber conclusion.

## 3. Three rank-one obstruction constructions

We call \(S\subset H\) chiral if \(-S\) is not a translate of \(S\) in \(H\).

**An anchored chiral fiber.** If \(H\) is finite abelian and \(S\) is chiral, take the set in \(\mathbb Z\times H\) with fiber \(S\) at level 0 and full fiber \(H\) at level 1, and its competitor with \(S\) replaced by \(-S\). Their marginal is unchanged. For each nontrivial character of \(H\) its free Fourier function is a constant, conjugated in the competitor. A character triple with exactly two nontrivial characters has opposite characters, and their product is a common squared modulus; with all three nontrivial the triple product is just conjugated. The all-trivial triple is unchanged. Thus (1) agrees. The unequal fiber sizes at 0 and 1 force a free translate to be zero and exclude any inverted translate preserving both levels. A torsion translate is excluded by chirality. In \(C_m\) for \(m\ge6\), \(\{0,1,3\}\) is chiral: its three distinct circular gaps \(1,2,m-3\) cannot be reversed by a cyclic permutation. In \(C_p^2\) for every odd prime \(p\), \(\{0,e_1,e_2\}\) is chiral; any reflection preserving this odd-size set must fix one point and exchange the other two, so would make one point the midpoint of the other two, impossible by linear independence.

**The \(C_4\) obstruction.** In \(\mathbb Z\times C_4\) take fibers
\[
 \begin{array}{c|rrrr}
 \text{level}&-1&0&1&4\\ \hline
 A &\{2,3\}&\{0,2\}&\{0,1\}&C_4\\
 B &\{2,3\}&\{1,3\}&\{0,1\}&C_4 .
 \end{array}
\]
The two odd Fourier sectors are \(F_1=(1+i)(e^{i\theta}-e^{-i\theta})\) and \(F_3=(1-i)(e^{i\theta}-e^{-i\theta})\); they are unchanged. The sector \(F_2=2\) changes sign, and the trivial sector is unchanged. A zero-sum triple with an odd number of indices 2 must have indices \((1,1,2)\) or \((3,3,2)\) up to permutation, whose product is purely imaginary because the respective constant square is \((1\pm i)^2\); other products are unchanged. The unique full fiber anchors free level 4, preventing any nonzero free translation and any viable inverted translate (inversion about level 4 would send \(-1\) to 9). Since \(F_1\ne0\) stays unchanged, the torsion translate must be trivial, contradicting the sign flip of \(F_2\).

**The \(C_2^2\) obstruction.** In \(\mathbb Z\times C_2^2\), label the three nontrivial characters \(\chi_1,\chi_2,\chi_3=\chi_1\chi_2\). At levels \(j,-j\), \(j=1,2,3\), use the two half-fibers \(\chi_j^{-1}(1),\chi_j^{-1}(-1)\), respectively. Add a full fiber at level 8. In the competitor interchange the two half-fibers at the levels \(1,-1\). The marginal is unchanged and the nontrivial sectors \(F_{\chi_j}=2(e^{i j\theta}-e^{-i j\theta})\) are purely imaginary, with just the first sector changing sign. A zero-sum triple affected by the sign flip must contain all three different nontrivial sectors, so its real part is zero. As in the previous example the unique full fiber rules out a nonzero free shift and global inversion. No torsion translate can act by \((-1,1,1)\) on these sectors because \(\chi_3=\chi_1\chi_2\).

## 4. Group reduction, including infinite torsion without a finite classification

The property is inherited by subgroups: data for a subset of a subgroup vanish on offset pairs not both in that subgroup; a translation or inverted translation relating two nonempty subsets of the subgroup has its displacement in the subgroup. Consequently the positive assertions in §§1–2 hold for arbitrary infinite \(G\) with one of the four listed torsion subgroups, by applying the finitely generated structure theorem to the subgroup generated by the two finite supports. It has the form \(\mathbb Z^r\times T'\) with \(T'\) trivial or one of the three allowed primes.

If \(G\) has an infinite-order element, then any finite torsion subgroup \(H\) together with that element gives an embedded \(\mathbb Z\times H\). If its torsion has an element of order at least 6 or of order 4, use §3. Otherwise every nonzero torsion element has order \(2,3,\) or \(5\). Two different such primes present would give an element of their product order, already excluded. Thus the torsion is elementary abelian over one of these primes; dimension at least two supplies \(C_2^2\), \(C_3^2\) or \(C_5^2\) in §3. This leaves exactly the stated possibilities.

Here is a short direct treatment of infinite torsion groups. We need two finite obstructions.

(a) If \(H\subset K\) are finite abelian with a chiral subset \(S\subset H\), and \(z+H\) has order \(>2\) in \(K/H\), use
\[
 A=(z+H)\cup S,\qquad B=(-z+H)\cup S.
\]
The Fourier coefficients on characters trivial on \(H\) are conjugated and the others are unchanged (the latter are the coefficients of \(S\) at the restricted character). In a zero-sum triple either no character is nontrivial on \(H\), all three are, or exactly two are, in which case the corresponding restrictions to \(H\) are inverse and their coefficients multiply to a real squared modulus. This proves equality in (1). The unique nonempty partial \(H\)-coset is \(H\), so a comparing translation must belong to \(H\) and cannot exchange \(z+H\) with \(-z+H\); an inverted translation would make \(S\) nonchiral.

(b) In \(C_2^5=C_2\times H\), \(H=C_2^4\), take \(S=\{x:x_1x_2+x_3x_4=1\}\) and \(U=\{x:x_1x_3+x_2x_4=1\}\), and then the two selectors \((\{0\}\times S)\cup(\{1\}\times S^{\mathsf c})\) and similarly for \(U\). Both quadratic level sets have size 6 and all nontrivial Fourier coefficients have modulus 2. For the latter assertion, the squared Walsh modulus of \((-1)^q\) equals \(16\), by summing first over \(x\) in \(q(x+h)+q(x)=q(h)+B_q(x,h)\); the sum vanishes at \(h\ne0\) by nondegeneracy. The selector has zero Fourier coefficients in the even first-character sector except at the identity, and in the odd sector those coefficients are \(2\widehat S(\chi)\) for \(\chi\ne1\) and \(2|S|-16\) at \(\chi=1\). The zero-sum triple can have only zero or two odd sectors, and a nonzero product with two odd sectors uses opposite characters there. Thus all directed triple products, in particular (1), agree. No comparing translate can switch the layers since \(6\ne10\); a translate preserving layers would equate the different polar forms of the two quadratics, which translations cannot change. Inversion is the identity here.

If the torsion group has elements involving infinitely many distinct primes, take \(C_p\times C_q\) for distinct \(p,q\ge7\), obtained from order-\(p\) and order-\(q\) elements, and apply (a) to \(H=C_p\). Otherwise some primary subgroup is infinite. If its exponent is unbounded, take \(K=C_{p^k}\) with a cyclic subgroup \(H\) of order at least 6 and cyclic index at least 3, possible with large enough \(k\), and apply (a). If its exponent is bounded, its subgroup of elements killed by \(p\) is infinite: otherwise iterating multiplication by \(p\) and counting the finite kernel bounds the size of the whole bounded-exponent group. For odd \(p\) it contains \(K=C_p^3\), so apply (a) to \(H=C_p^2\). For \(p=2\) it contains \(C_2^5\) and (b) applies. This completes the proof.

## 5. Continuous analytic specialization

A related statement with no binary-fiber assumption holds on \(\mathbb R^r\). Let \(\mu,\nu\) be finite positive Borel measures, and suppose \(\mu\) has some finite exponential moment. If the laws, with their total masses, of \((X_1-X_0,X_2-X_0)\) symmetrized by global sign agree for \(\mu^{\otimes3}\) and \(\nu^{\otimes3}\), the measures are translates or inverted translates. Indeed the pair marginal is the law of \(Y-X\), already symmetric. It gives the same exponential moment for differences under \(\nu^{\otimes2}\), and hence for \(\nu\) itself by restricting \(Y\) to a ball of positive mass and using \(|X-Y|\ge |X|-|Y|\). Thus both Fourier transforms are real analytic. Apply §1 without the final periodicity condition to their trivial-sector bispectra and use Fourier uniqueness. This includes compactly supported positive measures, with no restriction on the zero set of their Fourier transforms beyond that induced by the exponential moment.

## Prior and scope

Radcliffe–Scott, [Reconstructing Subsets of Reals](https://doi.org/10.37236/1452), reconstruct locally finite real subsets from the **directed** three-deck. [Jaming–Kolountzakis, 2003, Theorem 2.2](https://nyjm.albany.edu/j/2003/9-12.pdf) gives directed three-deck uniqueness for compact or exponential-moment functions on the real line. These works do not reduce to the reflected claim, since the reflected deck gives only the real part of the bispectrum. [Mandereau et al., 2011, §4.2](https://doi.org/10.1080/17459737.2011.608820) explicitly introduce the reflected-deck problem and distinguish the real-part obstacle in a cyclic setting. Domina–Ceriotti [2026, §III A](https://doi.org/10.1063/5.0354408) study the same reflected Fourier representation and finite cyclic collisions in atomistic descriptors. [Edidin–Katz, 2025, Theorem 2.6 and Proposition 3.1](https://arxiv.org/abs/2408.09599) prove generic dihedral orbit recovery from degree-at-most-three invariants in the standard cyclic signal representation (the same reflected bispectrum for real signals), and their Example 4.5 exhibits nongeneric real collisions in length five. Generic signal recovery neither classifies groups nor decides reconstruction on all binary supports. The selector mechanism in §4(b) also follows from Simon's [2017 thesis, Corollary 3.4](https://publications.rwth-aachen.de/record/698365/files/698365.pdf), which treats equal 2-decks of self-complementary sets. Targeted searches did not locate the infinite-abelian threshold above, in particular its sharp four-group torsion criterion. The separate continuous claim only concerns analytic Fourier transforms of the stated positive measures, and not arbitrary infinite subsets or arbitrary integrable functions.

See the [finite abelian classification](finite-abelian-reflection-three-deck.md) for all finite groups. Both the proof and the two rank-one collision fixtures have been independently checked.
