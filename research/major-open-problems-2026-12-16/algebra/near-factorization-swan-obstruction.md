# Swan-module obstructions to near-factorizations

The new step is using a near-factorization to trivialize Swan classes, not the calculation of the Swan subgroup. The old problem is nontrivial near-factorizations of finite groups in the sense of [de Caen–Gregory–Hughes–Kreher (1990)](https://combinatorialpress.com/ars-articles/volume-029-ars-articles/near-factors-of-finite-groups/), motivated by binary group-matrix factorizations of \(J-I\). It is not the unrestricted binary-matrix factorization problem. Current primary comparison: [Kreher–Martin–Stinson](https://link.springer.com/article/10.1007/s10801-026-01542-7) give nonexistence for noncyclic abelian orders below 200 and state that there is no known nontrivial noncyclic abelian example. Their Theorem 4.4, and Theorem 3.1 in [Kreher–Li–Stinson](https://link.springer.com/article/10.1007/s10623-026-01825-x), give the size congruence for an *elementary abelian quotient*; the latter repairs the sharper modulus for \(p=2\). We found no exact application of Swan restriction and prime-power class groups to near-factors in targeted primary and direct solved-conjectures repository searches. The \(p\)-adic logarithmic manuscript has a valid alternative algebraic argument, but its displayed consequences for nonexceptional prime-power groups are superseded by the older class-group input plus the bridge below.

## 1. A near-factorization gives free Swan modules for subgroups and quotients

Let \(G\) have order \(N\) and suppose multiplication sends \(A\times B\) bijectively onto \(G\setminus\{1\}\), with \(r=|A|,t=|B|\). Write \(a=\sum_{g\in A}g,\ b=\sum_{g\in B}g\), and \(\Sigma_G=\sum_{g\in G}g\). The statement is
\[
ab=\Sigma_G-1,\qquad rt=N-1.
\tag{1}
\]
Set \(R=\mathbb Z[G]/(\Sigma_G)\), where the ideal is precisely \(\mathbb Z\Sigma_G\), since \(x\Sigma_G=\Sigma_Gx=\operatorname{aug}(x)\Sigma_G\). The images of \(a,b\) in \(R\) are units: their product is \(-1\), and a one-sided inverse is automatically two-sided in this ring. Indeed \(R\) is free of finite rank as an abelian group (the all-ones vector \(\Sigma_G\) is primitive), and left multiplication shows that a one-sided inverse gives inverse integral matrices and hence the reverse identity on application to \(1\).

Here is the patching/free-module argument, also for noncommutative \(G\). Let \(\bar\epsilon:R\to\mathbb Z/N\) be induced by augmentation. The map
\[
\mathbb Z[G]\ \longrightarrow\ \{(x,z)\in R\times\mathbb Z:\bar\epsilon(x)=z\bmod N\}
\tag{2}
\]
given by quotient and augmentation is a ring isomorphism. A lift of \(x\) can be adjusted by a multiple of \(\Sigma_G\) to achieve any allowed \(z\), and any element in the kernel would be a multiple of \(\Sigma_G\) with augmentation zero, hence zero. For any integer \(r\) prime to \(N\) the Swan ideal \(M_r=(r,\Sigma_G)\) is the left submodule of the right side of (2) consisting of
\[
(r x,z),\qquad x\in R,\quad z\equiv r\bar\epsilon(x)\pmod N.
\tag{3}
\]
One implication follows by forming \(r\) times a lifted pair and adding an integer multiple of \(\Sigma_G\); conversely that freedom gives every pair in (3). Because \(\bar a\in R^\times\) and \(\bar\epsilon(\bar a)=r\bmod N\), the map
\[
(x,z)\ \longmapsto\ (r x\bar a^{-1},z)
\tag{4}
\]
is a left \(\mathbb Z[G]\)-module isomorphism from (2) to (3). Right multiplication by \(\bar a^{-1}\) is important for nonabelian \(G\). Its inverse first divides the first component by \(r\) (the abelian lattice \(R\) is torsion-free), then right-multiplies by \(\bar a\). Thus \(M_r\) is free. The same proof with \(\bar b\) gives \(M_t\) free.

**Subgroup.** If \(H\le G\), identify the restricted left module \(\mathbb Z[G]\) with \(\mathbb Z[H]^d\) using cosets \(Hg_1,\ldots,Hg_d\), \(d=[G:H]\). The restricted ideal is \(r\mathbb Z[H]^d+\mathbb Z(\Sigma_H,\ldots,\Sigma_H)\). Integral elementary row operations subtracting the first coordinate from every other send this norm vector to \((\Sigma_H,0,\ldots,0)\), preserving \(r\mathbb Z[H]^d\). Therefore
\[
\operatorname{Res} M_r\ \simeq\ (r,\Sigma_H)\oplus\mathbb Z[H]^{d-1},
\tag{5}
\]
since multiplying by the nonzero integer \(r\) identifies \(\mathbb Z[H]\) with \(r\mathbb Z[H]\). The left side is free of rank \(d\). Hence the Swan class of \(r\bmod |H|\) is zero, whether or not a near-factorization descends to \(H\). The same holds for \(t\).

**Quotient.** If \(G\twoheadrightarrow Q\) then the projections \(a_Q,b_Q\in\mathbb Z[Q]\) (which may have coefficients greater than one) satisfy \(a_Qb_Q=(N/|Q|)\Sigma_Q-1\), with the same augmentations \(r,t\). The argument (2)–(4) applies unchanged, giving trivial Swan classes for \(Q\), and then (5) does so for every subgroup of \(Q\). More generally one can also descend the Swan class of a subgroup along its quotient by the standard naturality statement, [Nagasaki, Theorem 1.2(ii), p. 255](https://ir.library.osaka-u.ac.jp/repo/ouka/all/7629/ojm24_02_02.pdf#page=4). The subgroup and quotient directions of Theorem 1.2 in that paper concern the class, not descent of the subset-factorization.

## 2. Full prime-power moduli

For a finite \(H\), the Swan homomorphism is the map \((\mathbb Z/|H|)^\times\to \widetilde K_0(\mathbb Z[H])\) sending \(u\) to the reduced class of \((u,\Sigma_H)\); it kills \(1,-1\), and its image is the Swan subgroup \(T(H)\). Our exact class-group input is [M. J. Taylor, Locally Free Classgroups of Groups of Prime Power Order, J. Algebra 50 (1978), §4, Theorem 3 and following remarks, pp. 476–477](https://www.sciencedirect.com/science/article/pii/0021869378901655), also stated in [Nagasaki, Theorems 1.1–1.3, p. 255](https://ir.library.osaka-u.ac.jp/repo/ouka/all/7629/ojm24_02_02.pdf#page=4). The relevant orders are:

* A noncyclic odd \(p\)-group \(H\) of order \(p^s\) has \(|T(H)|=p^{s-1}\).
* A noncyclic 2-group \(H\) of order \(2^s\) not dihedral, generalized quaternion, or semidihedral has \(|T(H)|=2^{s-2}\).
* Cyclic groups and dihedral 2-groups have trivial Swan subgroup. Generalized quaternion and semidihedral 2-groups have Swan subgroup of order 2. Taylor includes the Klein four-group as the order-four dihedral group; the size congruence \(\pm1\bmod4\) holds there tautologically.

The domain has order \((p-1)p^{s-1}\) for odd \(p\), so in the first case every kernel element has order dividing \(p-1\). For the second case the kernel has order two and consists exactly of \(\pm1\) modulo \(2^s\). For a generalized quaternion or semidihedral 2-group, the induced kernel is the index-two subgroup of \((\mathbb Z/2^s)^\times/\{\pm1\}\cong C_{2^{s-2}}\). It consists of the classes with representatives \(u\equiv\pm1\bmod8\): \(\pm1\bmod8\) is itself an index-two subgroup before quotienting and contains \(\pm1\). Thus, for every such subgroup or quotient \(H\) of a near-factorizable \(G\),
\[
\begin{array}{ll}
r^{p-1}\equiv t^{p-1}\equiv1\bmod p^s, &p\text{ odd and }H\text{ noncyclic},\\[2mm]
r\equiv-t\equiv\pm1\bmod 2^s, &H\text{ noncyclic nonexceptional 2-group},\\[2mm]
r\equiv-t\equiv\pm1\bmod8, &H\text{ generalized quaternion or semidihedral}.
\end{array}
\tag{6}
\]
The signs in the second and third lines are linked by \(rt\equiv-1\) modulo the indicated modulus, because \(|H|\mid N\). For \(H=C_2^2\) the second-line congruence holds by oddness and \(4\mid N\). These criteria make no exclusion for an arbitrary cyclic or dihedral 2-group. In particular we do not claim that generalized quaternion or semidihedral 2-groups lack near-factorizations.

The novelty comparison is the bridge in §1 and its near-factor consequences, not either Swan-group order itself. The older elementary-quotient modulus is recovered in all primes as a special case, with the \(p=2\) order-four case trivial; (6) also sees subgroups and full orders of non-elementary \(p\)-groups, not just the sizes of their largest elementary abelian quotients.

## 3. Exact nonexistence results

**The \(2,3\)-supported result.** Suppose that every prime divisor of \(N\) is \(2\) or \(3\), and that each nontrivial Sylow 3-subgroup is noncyclic and the Sylow 2-subgroup, if present, is noncyclic nonexceptional or \(C_2^2\). Then no nontrivial near-factorization exists. By (6) applied to subgroups and by CRT, \(r^2\equiv1\bmod N\). Equation (1) gives \(t\equiv-r\bmod N\). But \(r,t\ge2\) imply \(0<r+t\le rt=N-1\), since \((r-1)(t-1)\ge1\). Contradiction.

In particular this excludes all noncyclic abelian 2-groups, all noncyclic 3-groups, and all pure 2-groups outside the cyclic/dihedral/quaternion/semidihedral list (and separately \(C_2^2\)). It also applies to nonnilpotent groups satisfying the Sylow hypotheses. For instance \(A_4\times A_4\) has Sylow 2-subgroup \(C_2^4\), Sylow 3-subgroup \(C_3^2\), and order 144; replacing it by \(A_4^d\) for any \(d\ge3\) gives unbounded nonnilpotent examples.

**The 5-group result.** No noncyclic 5-group has a nontrivial near-factorization. Here \(N=5^s\), \(s\ge2\), and \(r^4\equiv1\bmod N\) implies \(r^2\equiv1\) or \(-1\bmod N\) since the factors \(r^2-1,r^2+1\) have gcd at most two. In the plus case \(r\equiv\pm1\bmod N\), impossible since \(2\le r\le (N-1)/2\). In the minus case \(t\equiv r\bmod N\) by (1), so \(r=t\) and \(N-1=r^2\). If \(s\) is even, \(N-1\) is strictly between successive positive squares. If \(s\ge3\) is odd, impossibility is [Lebesgue's 1850 theorem on \(x^m=y^2+1\)](https://www.numdam.org/item/NAM_1850_1_9__178_0/).

## 4. Fixed prime sets and finite direct powers

Fix a finite set of primes \(S\) and a real \(\varepsilon>0\). For each \(p\in S\), optionally select a subgroup or quotient \(H_p\) of a finite group \(G\), where for odd \(p\) the chosen group must be a noncyclic \(p\)-group; at \(p=2\) it must be noncyclic nonexceptional or \(C_2^2\). If none is selected at a prime, put \(m_p=1\), otherwise put \(m_p=|H_p|\). Write \(P=\prod_{p\in S}m_p\). Then, for all \(N=|G|\) above a threshold depending only on \(S,\varepsilon\), the condition
\[
P\ \ge\ N^{1/2+\varepsilon}
\tag{7}
\]
excludes nontrivial near-factorizations.

Indeed \(2\le r=\min(|A|,|B|)\le\sqrt{N-1}\). At odd primes choose the unique \((p-1)\)st root of unity \(\zeta_p\in\mathbb Z_p\) reducing to \(r\bmod p\), if a group is selected. By Hensel's lemma, (6) implies \(|r-\zeta_p|_p\le m_p^{-1}\); in the factorization of \(X^{p-1}-1\), the other roots have distinct residues, hence give unit factors at \(r\). At \(p=2\) choose \(\zeta_2=\pm1\) by (6). For primes with \(m_p=1\), one can choose \(\zeta_p=1\) since the inequality just requires \(|r-1|_p\le1\). At all primes, \(\zeta_p\) ranges over a fixed finite set of algebraic numbers. For any fixed tuple of those numbers, use Schlickewei's \(p\)-adic Subspace Theorem on the integer vector \((r,1)\) with forms \((X,Y)\) at infinity and \((X-\zeta_pY,Y)\) at \(p\in S\). Both forms are independent at every place. The product of absolute values is at most
\[
r\prod_{p\in S}|r-\zeta_p|_p
\le r/P
\le r^{-2\varepsilon}.
\]
The needed theorem is H. P. Schlickewei, *The \(p\)-adic Thue–Siegel–Roth–Schmidt theorem*, Arch. Math. (Basel) 29 (1977), 267–270, in precisely the form of [Evertse's Theorem 11.1.2](https://pub.math.leidenuniv.nl/~evertsejh/Padicsubspace.pdf#page=2). The solutions lie in finitely many proper rational linear subspaces, each containing at most one \((r,1)\). Taking the finite union over the tuples leaves a finite set of integers \(r\). Each \(r\ge2\) is not any of the roots of unity \(\zeta_p\), so the product of \(p\)-adic distances for every pair of fixed \(r\) and tuple is strictly positive. This contradicts \(P\to\infty\) along a hypothetical sequence of unbounded \(N\) satisfying (7), proving the claim.

Consequences (the threshold is not claimed effective):

* For **every fixed prime \(p\)**, all sufficiently large noncyclic \(p\)-groups have no nontrivial near-factorization if \(p\) is odd. At \(p=2\) the same assertion in the nonexceptional class is already exact at every order by §3.
* For **every fixed finite prime set \(S\)**, all sufficiently large groups with prime divisors in \(S\) and each nontrivial Sylow subgroup of the allowed type have no nontrivial near-factorization. There is no assumption that the Sylows are normal.
* For **every fixed nontrivial finite group \(X\)**, every sufficiently large direct power \(X^d\) has no nontrivial near-factorization. Indeed its Sylow \(p\)-subgroups are \(P_p^d\), where \(P_p\) is a Sylow \(p\)-subgroup of \(X\). For \(d\ge3\) every nontrivial such subgroup is noncyclic, since it contains \(C_p^d\). For \(p=2\), its center has at least \(2^d\) elements, so it belongs to none of the exceptional families, whose centers have order two except for the order-four Klein group. Thus \(P=N\) in (7).

No uniform threshold as the prime set varies is asserted. Cyclic Sylows and the exceptional 2-groups can have large order yet supply little or no modulus. The conclusion is not a classification of all finite groups or all noncyclic abelian groups.

## 5. Exact signed-coefficient limitation for abelian groups

The inner obstruction really does forget the \(0/1\) condition. For abelian \(G\), any pair of positive integers \(r,t\) with \(rt=N-1\) is realized by some \(a,b\in\mathbb Z[G]\) of those augmentations and \(ab=\Sigma_G-1\), if and only if the Swan class of \(r\) vanishes. Necessity was shown in §1 for arbitrary integer coefficients as well. Conversely, a zero Swan class means \(M_r\) is stably free of rank one. The group ring is commutative here, so taking the top exterior power of a stable free isomorphism shows \(M_r\) is free of rank one. Its generator \((r u,z)\) in (3) must project onto \(rR\) and \(\mathbb Z\), respectively: those are the coordinate images of (3), since \(\bar\epsilon:R\to\mathbb Z/N\) is surjective and \(r\) is a unit modulo \(N\). Therefore \(u\in R^\times\), \(z=\pm1\), and \(\bar\epsilon(u)=\pm r^{-1}\bmod N\). Inverting and correcting the sign supplies a unit \(\bar a\) of augmentation residue \(r\); set \(\bar b=-\bar a^{-1}\) of augmentation residue \(t\) by (1). Lift them and adjust by integer multiples of \(\Sigma_G\) to attain exactly \(r,t\). The resulting \(ab+1\) is an integer multiple of \(\Sigma_G\), and its augmentation \(rt+1=N\) forces that multiple to be one.

For a concrete remaining case take \(G=C_7^3\), \(N=343,\ r=18,\ t=19\). Then \(18^3=17\cdot343+1\), \(18\cdot19=342\), and \(r\) is in the order-six kernel (the unit group of \(\mathbb Z/343\) is cyclic, or use the unique order-six Hensel lifts). Accordingly an integer-coefficient pair exists; this does not produce subsets. Already the full Swan modulus cannot by itself dispose of this numerical case.
