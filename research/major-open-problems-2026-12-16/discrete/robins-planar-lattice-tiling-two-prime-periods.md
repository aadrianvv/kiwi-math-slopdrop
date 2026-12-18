# Repeated sublattices in planar coset partitions: a mixed-prime period theorem

**Theorem.** Let at least two cosets of full-rank sublattices partition \(\mathbb Z^2\). If their sublattices all contain \(p^a q\,\mathbb Z^2\), where \(p\ne q\) are primes and \(a\ge1\), then two have the same underlying sublattice. Equivalently the repeated-subgroup assertion holds whenever the common scalar period divides a number with two distinct prime factors and at least one of the two valuations is one.

More generally, let \(\alpha=\max_i\exp(\mathbb Z^2/L_i)>1\); the first conclusion holds if \(\alpha=p^u q\) even when the common scalar period is larger. An independent average over primitive characters in §3 gives a sufficient condition for any number of prime factors (in particular if the least prime dividing \(\alpha\) is greater than \(\tau(\alpha)\), the number of divisors). We do not prove the unrestricted planar conjecture.

**Original target.** This addresses a class in Sinai Robins's [Conjecture 7.1, *Problems from the Cottonwood Room* (2005) p.190](https://matthbeck.github.io/papers/cottonwood.pdf#page=12), and [Borodzik–Nguyen–Robins, Question 1.3](https://arxiv.org/pdf/1306.2644v2#page=1) (2013 preprint, revised 2016). The question concerns a nontrivial partition into differing cosets of the same sublattice, not merely the same determinant. The latter conclusion follows from older Herzog–Schönheim results for abelian groups. BNR Theorem 5.5, with their prescribed maximal-exponent ordering, gives repetition if the smaller Smith factor of the first lattice is a prime power; this in particular already handles prime-power \(\alpha\). The mixed-prime result below does not require the smaller Smith factor of that lattice to be a prime power.

## 1. Setup

For a tile \(v_i+L_i\), let \(D_i\) be its finite character group in \((\mathbb Q/\mathbb Z)^2\). If \(\chi\ne1\), Fourier transforming the partition on the finite quotient by the intersection of the \(L_i\) gives
\[
 \sum_{i:\chi\in D_i}\frac{\chi(v_i)}{|D_i|}=0.
 \tag{1}
\]
This is also BNR Theorem 1.6. If \(\chi\) has order \(\alpha=\max_i\exp D_i\), every term has \(\exp D_i=\alpha\): its exponent is divisible by \(\alpha\) but no larger. Such a group has Smith factors \(e_i,\alpha\), with \(e_i\mid\alpha\), so \(|D_i|=\alpha e_i\).

We use the following elementary uniqueness fact, including separately at each prime. In the ambient \(\alpha\)-torsion torus, a subgroup \(D\) with Smith factors \(e,\alpha\) and containing \(z\) of order \(\alpha\) is
\[
 D=\langle z\rangle+(\mathbb Q/\mathbb Z)^2[e].
 \tag{2}
\]
Indeed its \(e\)-torsion already has size \(e^2\), so is the full ambient \(e\)-torsion, and the right side has size \(\alpha e\). In particular a given full-order \(z\) and a given \(e\) determine \(D\). The groups of exponent \(\alpha\) all have \(L_i\supseteq \alpha\mathbb Z^2\); tiles from this subfamily remain disjoint inside the quotient \((\mathbb Z/\alpha)^2\), even if the entire partition does not descend there.

## 2. Two primes, one squarefree factor

Suppose \(\alpha=p^u q\) with \(u\ge1\) and \(p\ne q\), and suppose the tiling has no repeated sublattice. Among all exponent-\(\alpha\) tiles let \(b\) be the greatest \(p\)-valuation of their smaller Smith factor \(e_i\). Pick one such top tile and denote its \(p\)-primary dual group by \(D_p\cong C_{p^u}\times C_{p^b}\). Fix any \(z_p\in D_p\) of order \(p^u\). For each nonzero \(q\)-character \(w\) apply (1) to \(z_p w\). Multiply by \(p^{u+b}q^2\) and reduce modulo \(p\), specifically using
\[
 R=\mathbb F_p^{\,\mathrm{alg}}[\epsilon]/(\epsilon^{p^{u-1}(p-1)}),\qquad
 \zeta_{p^u}\longmapsto1+\epsilon,\qquad
 \zeta_q\longmapsto\eta
 \tag{3}
\]
with \(\eta\) of order \(q\) in the coefficient field. The substitution is valid on the ring of the complex roots in (1): the two cyclotomic rings tensor to \(\mathbb Z[\zeta_{p^uq}]\) (the natural map is surjective between free \(\mathbb Z\)-modules of equal rank), and \(\Phi_{p^u}(X)\) reduces to \((X-1)^{p^{u-1}(p-1)}\). Multiplying (1) clears all denominators of its terms, since their exponents are exactly \(\alpha\).

Terms with smaller \(p\)-valuation of \(e_i\) vanish. By (2) all surviving terms have this same \(p\)-group \(D_p\), since they contain \(z_p\) there and have the same full exponent and secondary factor. Write \(H_p\) for the corresponding common annihilator subgroup in \((\mathbb Z/p^u)^2\). Their \(q\)-parts are cosets in \(\mathbb F_q^2\). The \(q\)-component of the dual group is either a line or the full dual plane, since its exponent is \(q\); thus on the primal side there is at most one point tile and at most one affine line of each direction among these survivors. Two of the same type would repeat the whole underlying subgroup, since \(H_p\) is fixed.

For a fixed nonzero \(w\), the only surviving \(q\)-parts eligible in (1) are the point (if present) and the line of direction \(\ker w\) (if present). Their coefficients after multiplication are respectively 1 and \(q\), units in \(R\). Since at least one top tile with the prescribed \(D_p\) exists, a unit from some such \(w\) forces the point as well as one line, and then the point forces a line in each of the \(q+1\) directions. Let \(y_0\) be the \(q\)-point and \(y_\ell\) a representative of the affine line in direction \(\ell\). Write their \(p\)-translation phases at \(z_p\) as \(u_0,u_\ell\pmod {p^u}\). The precise remaining equation for every \(w\) annihilating \(\ell\), \(w\ne0\), is
\[
 (1+\epsilon)^{u_0}\eta^{w(y_0)}
 +q(1+\epsilon)^{u_\ell}\eta^{w(y_\ell)}=0.
 \tag{4}
\]
Here \(w(y)\) denotes the corresponding additive exponent in \(\mathbb F_q\).

At \(\epsilon=0\) equation (4) implies \(\eta^{w(y_0-y_\ell)}=-q\) in characteristic \(p\). For \(q>2\), compare \(w\) and \(2w\): an invertible value equal to its square is 1. For \(q=2\) we have \(p\) odd, and the possible value \(-1\) would require \(q\equiv1\bmod p\), impossible at \(q=2\). Therefore in every case \(q\equiv-1\pmod p\), and every affine line passes through \(y_0\).

Returning to (4), \((1+\epsilon)^{u_\ell-u_0}=1\). For a nonzero residue \(d\pmod {p^u}\), the order of vanishing of \((1+\epsilon)^d-1\) in \(\epsilon\) is \(p^{v_p(d)}\), by the characteristic-\(p\) binomial identity and the nonzero first coefficient of the remaining prime-to-\(p\) power. Thus \(u_\ell=u_0\pmod {p^u}\) if \(p\) is odd, and \(u_\ell=u_0\pmod {2^{u-1}}\) if \(p=2\). This reasoning applies to *every* \(z_p\in D_p\) of full order; the family of surviving top tiles is the same, by (2) and the global maximum choice of \(b\). Those characters generate \(D_p\): a full-order first generator and its sums with elements of the smaller invariant factor do so. It follows that the \(p\)-translation differences vanish in \((\mathbb Z/p^u)^2/H_p\) if \(p\) is odd, and are killed by 2 if \(p=2\).

Now all \(q+2\) of these tiles contain \(y_0\) in their \(q\)-part. Hence their \(p\)-cosets of the single subgroup \(H_p\) have to be distinct. For odd \(p\) they were all equal. For \(p=2\) they lie in one coset of the 2-torsion subgroup of the two-generated quotient, so at most four are distinct. But \(q\ge3\) in this case and \(q+2\ge5\). This is the required contradiction.

If the common scalar period divides \(p^a q\), \(\alpha\) divides that period, and it is either a prime power or of the form treated above. The prime-power case follows from BNR Theorem 5.5 when the largest smaller Smith factor is nontrivial. If it is one, (2) forces exactly one contributing tile at any full-order character in a maximal-exponent tile, contradicting (1). A nontrivial partition cannot have \(\alpha=1\).

## 3. General criterion by averaging primitive characters

This independent criterion uses arbitrary prime exponents, with no condition about the number of primes. Let \(P\) be the least prime divisor of \(\alpha>1\), and let \(e_*\) be the least smaller Smith factor among the tiles of exponent \(\alpha\). If
\[
 \sum_{\substack{e\mid\alpha\\ e>e_*}}\frac{e_*}{e}<P-1 ,
 \tag{5}
\]
then there must be a repeated sublattice. It is enough in (5) to sum over actual distinct smaller Smith factors of the exponent-\(\alpha\) tiles. In particular \(P>\tau(\alpha)\) suffices.

To prove it, assume no repeated sublattice and choose tile 0 of exponent \(\alpha\) and smaller factor \(e_*\). Let \(\chi\) be uniform among the elements of order \(\alpha\) in \(D_0\), and multiply (1) by \(\alpha e_*\chi(-v_0)\). Its leading term is 1. For every other tile that can contribute, write \(E_i=D_i\cap D_0\) and \(v=v_i-v_0\). Since its coset and the 0-coset are disjoint, \(v\notin L_i+L_0\), i.e. \(v\) does not annihilate all of \(E_i\). Decompose at the primes \(p\mid\alpha\). The event of membership in \(E_i\) together with order \(\alpha\) asks that the \(p\)-primary character belong to a local group \(E_{i,p}\) and have full order \(p^{a_p}\) for each prime. If the event is nonempty, conditional on it these primitive local characters are independently uniform.

At a prime where \(v\) does not annihilate \(E_{i,p}\), the character sum over all of \(E_{i,p}\) is zero. Subtract the sum over its subgroup \(E'_{i,p}\) of elements of order dividing \(p^{a_p-1}\) to get the sum over its full-order characters. The absolute value of the resulting conditional mean is at most
\[
 |E'_{i,p}|/(|E_{i,p}|-|E'_{i,p}|)\le1/(p-1).
\]
There is at least one such prime by disjointness; the other factors have absolute value at most one. Consequently
\[
 \left|\mathbb E[\mathbf1_{\chi\in D_i}\chi(v_i-v_0)]\right|
 \le\frac{1}{P-1}\Pr(\chi\in D_i).
\]
At a fixed full-order \(\chi\) each smaller factor occurs at most once, by (2) and no repeated subgroup. In particular no other \(e_*\)-tile matches this \(\chi\). Taking expectations in (1) and applying the preceding bounds therefore gives
\[
 1\le\frac{1}{P-1}\sum_{i\ne0}(e_*/e_i)\Pr(\chi\in D_i)
 \le\frac{1}{P-1}\sum_{e\mid\alpha,\ e>e_*}(e_*/e).
\]
Here all indices in the intermediate sum are exponent-\(\alpha\) tiles; the preceding formula omits terms which cannot contribute. This contradicts (5).

**Priority.** [BNR §§4–5](https://arxiv.org/pdf/1306.2644v2#page=13) provide the character equation, same-subgroup criterion at fixed full-order character and smaller factor, and the single-prime-divisibility argument. They do not state the mixed-prime period conclusion or this primitive-character average; the nilpotent coefficient ring is needed in §2 to retain the information about translated cosets after reduction. [Feldman–Propp–Robins 2011](https://doi.org/10.1007/s00454-010-9272-1) study Cartesian-product tiles (and higher-dimensional negative examples), and [their second paper](https://arxiv.org/abs/1006.0472) gives an alternative proof in the same Cartesian class; arbitrary orientations in the Sylow planes are allowed here. [On covering systems over finite nilpotent groups and lattices (2026)](https://arxiv.org/abs/2611.03290) studies density and covering with distinct indices or bounded multiplicity; that is different from distinct subgroups with arbitrary repeated indices in exact partitions. No claim is made for general common period \(p^a q^b\) with \(a,b\ge2\), or for all squarefree periods.