# A p-adic quotient obstruction to near-factorization

**Priority hold.** Taylor’s older Swan-subgroup computation, as cited by [Nagasaki](https://ir.library.osaka-u.ac.jp/repo/ouka/all/7629/ojm24_02_02.pdf#page=4), may imply a stronger odd-prime congruence on the relevant augmentation units. The congruence and potentially covered consequences are not asserted as novel while we check the exact scope. The draft proof is retained for comparison.

The old target is nontrivial near-factorizations of finite groups, not arbitrary binary-matrix factorizations. A near-factorization is a pair of subsets \(A,B\subset G\) such that multiplication \(A\times B\to G\setminus\{1_G\}\) is bijective; it is nontrivial if \(r=|A|\) and \(t=|B|\) are at least two. This is the convention of [de Caen–Gregory–Hughes–Kreher, Near-factors of finite groups, Ars Combinatoria 29 (1990), 53–63](https://combinatorialpress.com/ars-articles/volume-029-ars-articles/near-factors-of-finite-groups/). Their Theorem 3 gives the congruence below for elementary abelian quotients, as also summarized in Theorem 4.4 of [Kreher–Martin–Stinson, Uniqueness and explicit computation of mates in near-factorizations](https://link.springer.com/article/10.1007/s10801-026-01542-7). The proof of the sharper \(p=2\) elementary-quotient modulus was repaired in Theorem 3.1 of [Kreher–Li–Stinson, λ-fold near-factorizations of groups](https://link.springer.com/article/10.1007/s10623-026-01825-x); that proof still assumes an elementary abelian quotient. The new scope is non-elementary, including nonabelian quotients, and the eventual exclusion using both factor sizes. No exact priority overlap appeared in targeted primary or direct solved-conjectures repository searches. The logarithmic and Diophantine tools themselves are classical.

## 1. The quotient obstruction

Let \(H\) be a nontrivial quotient of \(G\) of order \(p^s\), with \(p\) prime. Suppose every augmentation-one element of \(\mathbb F_p[H]\) has order dividing \(p^\ell\). One may always take \(1\le\ell\le s\). Write \(K=s+1-\ell\). Then a near-factorization necessarily satisfies
\[
r^{p-1}\equiv t^{p-1}\equiv1\pmod{p^K}\quad(p\text{ odd}),\qquad
r,t\equiv\pm1\pmod{2^K}\quad(p=2),
\tag{1}
\]
with opposite signs when \(K\ge2\) in the latter assertion, as follows from \(rt\equiv-1\pmod{2^K}\).

For an abelian \(H\) of exponent \(p^e\), one can take \(\ell=e\). For arbitrary \(H\), one can take \(\ell=\lceil\log_p D_H\rceil\), where \(D_H\) is the nilpotence index of its modular augmentation ideal. In particular the earlier elementary abelian theorem is exactly the special case \(\ell=1\).

**Integral augmentation-lattice step.** Write \(N=|G|\) and let \(a,b\in\mathbb Z[H]\) be the projections of the two indicator sums. Put \(S_H=\sum_{h\in H}h\). Then
\[
ab=(N/p^s)S_H-1_H,\qquad rt=N-1.
\tag{2}
\]
On the integral augmentation lattice \(I=\ker(\mathbb Z[H]\to\mathbb Z)\), left multiplication by \(S_H\) is zero, since \(S_H x=\operatorname{aug}(x)S_H\). Thus \(L_aL_b=-I\) on that lattice. The individual restrictions have integer determinants with product \(\pm1\), hence determinants \(\pm1\). On the quotient \(\mathbb Z[H]/I\cong\mathbb Z\), \(L_a\) acts by \(r\); on the full regular module \(\det L_a=\pm r\). The same holds for \(b,t\). This uses no commutativity of \(H\) and no assumption that the projections of \(A,B\) have no repeats.

**Logarithmic step.** As \(p\mid N\), \(p\nmid r\). Put \(u=a/r\in\mathbb Z_p[H]\) of augmentation one. Our exponent assumption gives \(u^{p^\ell}=1+p w\) with \(w\in\mathbb Z_p[H]\). Put \(Q=p^s\). For the regular representation, \(\operatorname{tr} L_{w^j}=Q[w^j]_{1_H}\), since a nonidentity group element permutes the basis without fixed points. Therefore, using the usual \(p\)-adic logarithm on units, extended to kill the torsion units,
\[
p^\ell\log\det L_u
=\log\det(1+pL_w)
=\sum_{j\ge1}\frac{(-1)^{j+1}p^j}{j}\operatorname{tr} L_{w^j}
\in p^{s+1}\mathbb Z_p.
\tag{3}
\]
Indeed the determinant/trace identity holds in \(\mathbb Q_p[[x]]\) with \(xL_w\) in place of \(pL_w\), by differentiating and matching constant terms, and both series converge at \(x=p\). Here \(j-v_p(j)\ge1\) and tends to infinity, also for \(p=2\). Since \(\det L_u=\pm r^{1-Q}\) and \(p\nmid(1-Q)\), (3) implies \(v_p(\log r)\ge K\). For odd \(p\), \(\log(r^{p-1})\) has valuation \(v_p(r^{p-1}-1)\) because \(r^{p-1}\in1+p\mathbb Z_p\); the factor \(p-1\) is a unit. For \(p=2\) choose the sign with \(\pm r\in1+4\mathbb Z_2\), and use \(v_2(\log(\pm r))=v_2(\pm r-1)\). This proves (1), and interchanging \(a,b\) gives it for \(t\).

**Existence of \(\ell\).** Let \(J\) be the augmentation ideal of \(\mathbb F_p[H]\). Induct along a central element \(z\) of order \(p\) (a nontrivial finite \(p\)-group has nontrivial center). The kernel of the map to \(\mathbb F_p[H/\langle z\rangle]\) is the central-principal ideal \((z-1)\), whose \(p\)th power vanishes. If the quotient augmentation ideal has \(D\)th power zero, \(J^{pD}=0\). Thus \(D_H\le p^s\). In characteristic \(p\) even in a noncommutative algebra \((1+x)^{p^\ell}=1+x^{p^\ell}\), since only powers of the single element \(x\) are involved. For abelian \(H\) the Frobenius identity on the whole algebra gives \(u^{p^e}=\sum_h u_h^{p^e}h^{p^e}=1\) for augmentation one. In a direct power \(P^d\) of a fixed finite \(p\)-group \(P\), the augmentation ideal is the sum of the \(d\) commuting tensor-factor ideals. Any product of \(d(D_P-1)+1\) terms from the sum contains at least \(D_P\) from a single factor. Consequently
\[
D_{P^d}\le d(D_P-1)+1.
\tag{4}
\]

## 2. Effective pure-group examples

Suppose first that \(G\) itself is an abelian \(p\)-group of order \(N=p^s\) and exponent \(p^e\).

* If \(p=2\) or \(3\) and \(s\ge2e-1\), the group has no nontrivial near-factorization. Put \(M=p^{s+1-e}\). At \(p=3\) the roots of the square congruence in (1) are precisely \(\pm1\), since \(3\) cannot divide both factors of \(r^2-1\). Thus for either prime both nontrivial factor sizes are \(\ge M-1\). For \(e=1\), \(M=N\), so \(N=2\) is immediate and \((N-1)^2>N-1\) for \(N\ge3\). For \(e\ge2\), \(M\ge4\) and \(M^2\ge pN\), whence \((M-1)^2\ge(9/16)M^2>N-1\). This contradicts (2). For example \(C_{32}\times C_{32}\) is excluded by the modulus \(64\); the old elementary-quotient modulus \(4\), and even the modulus \(32\) from the exponent-eight Parseval quotient in the companion note, permit the numerical pair \(31,33\).
* If \(p=5,\ s\ge3e-2,\ s\ge2\), there is likewise no nontrivial near-factorization. With the same \(M\), one has \(M^2\ge5N\) and \(M^3\ge5N^2\). The congruence \(r^4\equiv1\) mod \(M\) implies \(r^2\equiv\pm1\) mod \(M\). Take the smaller factor \(r\). The plus case forces \(r\ge M-1>\sqrt{N-1}\), impossible. In the minus case \(r^2\ge M-1\), and
\[
t=(N-1)/r\le (N-1)/\sqrt{M-1}<M
\]
by \(M^2(M-1)\ge(4/5)M^3\ge4N^2\). Also \(r<M\). Since \(rt\equiv-1\) and \(r^2\equiv-1\) mod \(M\), \(t\equiv r\) mod \(M\), hence \(t=r\). But \(5^s-1\) is not a square for \(s\ge2\): for even \(s\) it is immediately below a nontrivial square, and for odd \(s\ge3\) use [Lebesgue's 1850 theorem on \(x^m=y^2+1\)](https://www.numdam.org/item/NAM_1850_1_9__178_0/). In particular this covers \(C_{25}\times C_{25}\) and every homocyclic \(5\)-group of rank at least three. The condition \(s\ge2\) matters: \(C_5\) has a nontrivial near-factorization.

For a nonabelian exact example, the fourth direct power of the dihedral group \(P\) of order \(32\) has \(s=20\), and \(D_P\le32\) in (4) gives \(\ell\le\lceil\log_2(125)\rceil=7\), hence \(K\ge14\). This excludes every pair of sizes by the same \(p=2\) square-root comparison. The elementary abelian quotient has rank \(8\), and its modulus \(256\) permits \(1023,1025\). This comparison concerns those congruences, not a claim that every other earlier technique fails for that particular group.

## 3. Joint approximation: an eventual classification of the only possible sizes

Fix \(p\) and \(\varepsilon>0\). For all sufficiently large \(N\) (ineffective threshold depending only on \(p,\varepsilon\)), if a quotient as in §1 satisfies
\[
K+\min(s,2K)\ \ge\ (1+\varepsilon)\log_p N,
\tag{5}
\]
then the only possible nontrivial near-factor sizes are
\[
\{r,t\}=\{\sqrt N-1,\sqrt N+1\},\qquad N\text{ is a square},\qquad v_p(\sqrt N)\ge K .
\tag{6}
\]
No assertion of existence is made in case (6). In particular (5) excludes all nontrivial near-factorizations if \(K>\tfrac12\log_p N\), regardless of how small that last strict gap is.

**The Diophantine input.** Use the \(p\)-adic Subspace Theorem of H. P. Schlickewei, *The \(p\)-adic Thue–Siegel–Roth–Schmidt theorem*, Arch. Math. (Basel) 29 (1977), 267–270; see [Evertse's exact Theorem 11.1.2 formulation and its dimension-two application](https://pub.math.leidenuniv.nl/~evertsejh/Padicsubspace.pdf#page=2). The needed form puts all integer vectors with product of the absolute values of linearly independent algebraic linear forms at each of \(\infty,p\) at most \(\|\mathbf x\|^{-\delta}\) in finitely many proper rational linear subspaces. In particular, for any algebraic \(\zeta\in\mathbb Q_p\) and any \(\delta>0\), there are only finitely many integers \(r\ge2\) with
\[
|r-\zeta|_p\le r^{-1-\delta}.
\tag{7}
\]
Use \((r,1)\), forms \((X,Y)\) at infinity and \((X-\zeta Y,Y)\) at \(p\), then note that a proper rational subspace contains at most one point on the affine integer line \((r,1)\).

**Joint forms.** For \(p\) odd, Hensel's lemma applied to (1) gives roots of unity \(\zeta,\eta\in\mathbb Z_p\) of \(X^{p-1}-1\) with \(v_p(r-\zeta),v_p(t-\eta)\ge K\). In detail the polynomial has simple roots mod \(p\); after fixing the residue class, the other factors are units, so the valuation of the difference from its uniquely lifted root is at least \(K\). For \(p=2\) take \(\zeta,\eta\) in \(\{1,-1\}\) by (1). For odd \(p\), \(\zeta\eta=-1\) since their product is a root of unity with residue \(-1\) mod \(p\), using (2). At \(p=2\) the same follows once \(K\ge2\) by reduction mod \(4\), since \(K\le s\) and \(2^s\mid N\). This restriction discards at most bounded \(N\) by (5).

Write \(a_0=r-\zeta,\ b_0=t-\eta\). The tangent cancellation is
\[
\zeta b_0+\eta a_0=N-a_0 b_0,\qquad
v_p(\zeta b_0+\eta a_0)\ge\min(s,2K).
\tag{8}
\]
For each of the finitely many choices of \(\zeta,\eta\), apply the Subspace Theorem to \((r,t,1)\), using \((X,Y,Z)\) at infinity and
\[
(X-\zeta Z,\ \eta X+\zeta Y+2Z,\ Z)
\]
at \(p\), where both triples are linearly independent. Their product at the two places is at most
\[
rt\,p^{-K-\min(s,2K)}\le N^{-\varepsilon}\le \|(r,t,1)\|_\infty^{-\varepsilon}.
\]
Thus all such size pairs lie in finitely many rational planes through the origin in the homogeneous variables. A smaller exceptional linear subspace can be enlarged to a plane.

**Exceptional planes.** It suffices to rule out an unbounded sequence of exceptions to (6). Choose a fixed plane and fixed \(\zeta,\eta\) on such a sequence. By (5), \(K\to\infty\). Both \(r,t\to\infty\), since no integer \(\ge2\) equals a root of unity, and on each finite bounded set the valuations of differences to the fixed roots are bounded. The plane must therefore have equation \(t=\lambda r+\beta\) with rational \(\lambda>0,\beta\). Passage to the \(p\)-adic limit gives \(\eta=\lambda\zeta+\beta\), and then (2) becomes exactly
\[
N=(\zeta\lambda+\eta)(r-\zeta)+\lambda(r-\zeta)^2 .
\tag{9}
\]
If \(c=\zeta\lambda+\eta\ne0\), for all sufficiently large \(N\) we have \(v_p(c+\lambda(r-\zeta))=v_p(c)\). Hence \(v_p(r-\zeta)\ge s-v_p(c)\). Since \(K\le s\), (5) gives \(2s\ge(1+\varepsilon)\log_p N\). Also \(N=rt+1\asymp r^2\) on this plane. Therefore \(|r-\zeta|_p\le C r^{-1-\varepsilon}\) for a fixed plane-dependent \(C\); for large \(r\), (7) with \(\delta=\varepsilon/2\) contradicts an unbounded sequence.

If \(c=0\), then \(\beta=2\eta\) is rational; hence \(\eta=\pm1\), \(\zeta=-\eta\), and \(\lambda=1\). Thus \(t=r+2\eta\) and \(N=(r+\eta)^2\) with \(r+\eta>0\). Since \(r+\eta=r-\zeta\), its \(p\)-valuation is at least \(K\), exactly (6). This proves the theorem. In (5) and (8), \(s\) is the logarithmic quotient order, not necessarily the full valuation of \(N\); we use only \(p^s\mid N\).

## 4. Consequences for \(p\)-groups

For a pure \(p\)-group \(G=H\), \(s=\log_p N\). If \(K\ge(1/3+\delta)s\) for any fixed \(\delta>0\), (5) holds with a fixed \(\varepsilon>0\); for example one can choose \(\varepsilon=\min(3\delta,1/3)\) by separating \(2K\le s\) and \(2K>s\). Thus at fixed \(p,\delta\), every large group in this regime has no nontrivial near-factorization except possibly the sizes in (6). In particular:

1. Every sufficiently large finite \(p\)-group with \(K>s/2\) has no nontrivial near-factorization (use (5) with \(\varepsilon=1/2\)). For an abelian group it suffices that its exponent \(p^e\) satisfy \(e\le\lceil s/2\rceil\). This includes **all noncyclic homocyclic groups \(C_{p^e}^d\), \(d\ge2\), of sufficiently large order at each fixed prime \(p\)**, uniformly in \(e,d\).
2. More generally in the displayed \((1/3+\delta)s\) regime, odd \(s\) rules out (6), without the stronger \(K>s/2\) assumption.
3. For any fixed nontrivial finite \(p\)-group \(P\), commutative or not, **every sufficiently large direct power \(P^d\)** has no nontrivial near-factorization: (4) gives \(\ell=O_P(\log d)\) while \(s=d\log_p|P|\).

Neither §3 nor §4 is an effective complete classification of finite \(p\)-groups. In particular bounded \(K\) or large exponent remain outside the method, and the exact small-prime bounds in §2 do not imply an all-prime effective threshold. The exponent-eight/ten/twelve Parseval result has a different mechanism and is in the separate same-project note.
