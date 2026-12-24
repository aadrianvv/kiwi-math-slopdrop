# Equality in Meshulam's linear uncertainty bound for every finite abelian p-group

Let \(G\) be a finite abelian group of order \(p^r\) with \(r\ge1\) (the trivial group is immediate), and write
\[
 u_r(k)=p^{r-j-1}(p+1-k/p^j)\quad(p^j\le k\le p^{j+1})
\]
for the piecewise linear lower envelope of [Meshulam's uncertainty inequality](https://arxiv.org/abs/math/0312407). The Fourier transform convention is \(\widehat f(\xi)=\sum_x f(x)\overline{\xi(x)}\); normalization does not affect supports.

**Theorem.** For \(f\ne0\), equality
\[
 |\operatorname{supp}\widehat f|=u_r(|\operatorname{supp}f|)
\]
holds exactly as follows:
- If \(|\operatorname{supp}f|=p^j\), these are the usual translated and modulated subgroup indicators, scaled by a nonzero scalar.
- Otherwise necessarily \(|\operatorname{supp}f|=a p^j\) with an integer \(2\le a\le p-1\). There are subgroups \(L<M\le G\) of orders \(p^j,p^{j+1}\), a translate \(x_0+M\), an ambient character \(\gamma\), and a prime-group extremizer \(h\) on \(M/L\) with \(|\operatorname{supp}h|=a\), \(|\operatorname{supp}\widehat h|=p+1-a\), such that
\[
 f(x_0+m)=\gamma(x_0+m)h(m+L)\quad(m\in M),\qquad
 f=0\ \text{outside }x_0+M.
\]
Conversely all these functions give equality. Thus there are no other equality shapes for elementary abelian groups in any rank or for arbitrary mixed cyclic \(p\)-power factors either.

**Scope and priority.** This is a classification of exact equality in the **linear envelope**, not of equality in the integer support function on its plateaus strictly above the envelope. Delvaux–Van Barel already compute the numerical Fourier Hamming function for cyclic prime powers (2008, Theorem 9, [source](https://doi.org/10.1016/j.laa.2008.04.043)) and for arbitrary finite abelian groups (2007, Theorem 20 and Corollary 21, [source](https://doi.org/10.1016/j.laa.2007.05.009)). Bonami–Ghobber make the all-extremizers question explicit in §1 of [*Equality cases for the uncertainty principle in finite Abelian groups*](https://arxiv.org/abs/1003.5060), solve \(\mathbf Z_p^2\) and \(\mathbf Z_{p^2}\) in Sections 4–5 (including issues on the plateaus), and credit much of the cyclic prime-power analog to the Delvaux–Van Barel matrix arguments. The extension here is the uniform rigidity in all elementary ranks and arbitrary mixed abelian \(p\)-groups; no claim that the numerical function itself, cyclic case, or rank-two cases are new. The known Biro–Lev [finite-plane structural inequalities](https://arxiv.org/abs/1808.07424) are also compatible with this scope.

## 1. Equality under a prime-index restriction

For an index-\(p\) subgroup \(H\), choose representatives \(x_i\) of the occupied \(H\)-cosets; let \(t\) denote their number. Let \(f_i(h)=f(x_i+h)\), \(s=\min_i|\operatorname{supp}f_i|\), \(k=|\operatorname{supp}f|\), and let \(U\) be the union of the supports of these \(H\)-Fourier transforms. For each \(\xi\in\widehat H\), fix an extension \(\chi\in\widehat G\). The values of \(\widehat f\) above \(\xi\), as one twists \(\chi\) by characters of \(G/H\), are the prime-group Fourier transform of the vector with entries
\[
 A_i(\chi)=\sum_{x\in x_i+H} f(x)\overline{\chi(x)}.
\]
This vector is nonzero iff \(\xi\in U\), and has at most \(t\) entries. The prime uncertainty theorem (Biró–Tao/Chebotarev, [Tao](https://arxiv.org/abs/math/0308286)) and Meshulam on \(H\) give
\[
 |\operatorname{supp}\widehat f|\ge (p+1-t)|U|
 \ge (p+1-t)u_{r-1}(s)\ge(p+1-t)u_{r-1}(k/t).                 \tag{1}
\]
Suppose \(k=a p^j\) with \(1<a<p\), initially not requiring \(a\) to be integral. If \(t\le a\), then \(k/t\) is in the \(j\)-th interval of the smaller group's envelope (unless its right-order boundary requires the adjacent formula at the endpoint). Dividing the difference from \(u_r(k)\) by \(p^{r-j-2}\) gives
\[
 (p+1-t)(p+1-a/t)-p(p+1-a)=(p+1)(t-1)(a-t)/t.
\]
If \(t\ge a\), then \(k/t\) is in the \((j-1)\)-st interval, and dividing the difference by \(p^{r-j-1}\) gives
\[
 (p+1-t)(p+1-pa/t)-(p+1-a)=(p+1)(p-t)(t-a)/t .
\]
These are nonnegative. For \(j=0\) only \(t\le a\) is possible, and when \(j=r-1\), \(t<a\) is infeasible because \(k/t>|H|\). The formulas at common boundary agree.

When there is equality in the theorem, all inequalities in (1) and both relevant comparisons are equalities. In particular
\[
 t\in\{1,a,p\};\quad
 |\operatorname{supp}f_i|=k/t\ \text{for every occupied }i;\quad
 \operatorname{supp}\widehat f_i=U\ \text{for all }i;           \tag{2}
\]
each \(f_i\) attains the smaller-group envelope, and above each \(\xi\in U\) there are exactly \(p+1-t\) nonzero Fourier entries. The size statement follows from strict decrease of \(u_{r-1}\) and \(s\le k/t\); then each separate transform has at least the size of the union, so the supports coincide. The integrality of \(a\) follows by induction on \(r\): either some \(t=a\), or one may take any \(H\) with \(t\in\{1,p\}\), where \(k/t\) has the same \(a\) interior parameter for the smaller group and is an envelope extremizer. For \(r=1\) integrality is automatic. At \(k=p^j\), classical equality in Donoho–Stark applies, e.g. [Matusiak–Özaydın–Przebinda](https://www.iam.fmph.uniba.sk/amuc/_vol-73/_no_2/_matusiak/matusiak.pdf).

The displayed subgroup flags have the announced supports by Fourier inversion on \(M/L\): time support \(a|L|\), spectral support \((p+1-a)|G/M|\). The Fourier transform of a flag on \(L<M\) is itself a flag on the dual chain \(M^\perp<L^\perp\), allowing modulation and translation, with its prime function Fourier transformed. This follows by summing over the \(L\)-cosets in \(M\), which discards characters off a coset of \(L^\perp\), and noting that in \(L^\perp\) each of the \(p+1-a\) selected restrictions on \(M/L\) extends with an \(M^\perp\)-coset of choices.

## 2. The small-support case on arbitrary p-groups

Suppose \(j=0\), so \(k=a<p\). For prime order the statement is just the prime uncertainty criterion. If some index-\(p\) subgroup has \(t=1\), translate into \(H\) and use induction on group order in this small-support case; the extension from \(H\) by zero multiplies the transform support size by \(p\). Otherwise take any \(H\), where \(t=a\) and every nonzero coset fiber is a singleton, at \(x_i\). Here \(U=\widehat H\).

Fix a primitive \(p\)-th root \(\omega\). For every \(\chi\in\widehat G\), the \(a\) numbers \(A_i(\chi)=f(x_i)\overline{\chi(x_i)}\) are all nonzero, and the prime transform on \(G/H\) has exactly \(a-1\) zero entries. The equations on its zero coordinates give an \((a-1)\times a\) matrix of powers of \(\omega\), of rank \(a-1\) over \(\mathbf Q(\omega)\) by the prime minor theorem. Its complex nullspace is a line generated by a vector over \(\mathbf Q(\omega)\), so all ratios \(A_i(\chi)/A_0(\chi)\) are in that field. Divide the ratios for \(\chi\) by those for the trivial character to deduce \(\chi(x_i-x_0)\in\mathbf Q(\omega)\) for every \(\chi\). A root of unity of \(p\)-power order \(p^e\) in that field must have \(e\le1\), by the cyclotomic degree \(p^{e-1}(p-1)\). Characters separate points, hence \(x_i-x_0\in G[p]\).

After translation, restrict \(f\) to the elementary abelian \(p\)-socle \(G[p]\). The Fourier support scales by its index, so the restricted function still attains its small-support linear envelope. For every nonzero linear functional on this elementary group the support image has size 1 or \(a\), by (2). Choose a nonzero difference \(d\) of support points. Every linear functional annihilating \(d\) causes two points to have the same image, so it is constant on the support. The support therefore lies in an affine line parallel to \(\mathbf F_p d\). Restriction to that line gives exactly a prime-group extremizer. This proves the base small-support case uniformly, without assuming a cyclic direct summand containing the support.

## 3. General flag rigidity

Induct on \(r\), using the independently established small-support case at the current order when needed.

If some \(H\) has \(t=1\), restrict to its single occupied coset and apply induction as above. If \(t=a\), the \(H\)-fibers each have support size \(p^j\) and their spectral support \(U\) has size \(p^{r-j-1}\), so each is a Donoho–Stark equality function on \(H\). By the common \(U\), their support subgroups agree, say \(L\), since \(U\) is a coset of \(L^\perp\) inside \(\widehat H\) and its translation stabilizer is precisely \(L^\perp\). Their modulation restrictions to \(L\) agree as well, determined by the same coset. After removing an extension to \(G\) of that restriction, \(f\) is constant on every \(L\)-coset. On \(G/L\) it then has support \(a\), spectral support unchanged, and attains its small-support envelope. The preceding case gives the required flag upon lifting.

It remains to treat the regime in which every index-\(p\) subgroup has \(t=p\); necessarily \(j\ge1\). Fix any such \(H\). Each \(f_i\) attains its envelope at support size \(a p^{j-1}\), so induction gives a flag \(L_i<M_i\le H\) of orders \(p^{j-1},p^j\); its common spectrum \(U\) is a union of \(b=p+1-a\) cosets of \(M_i^\perp\) inside a coset of \(L_i^\perp\). Since \(2\le b\le p-1\),
\[
 \operatorname{Stab}_{\widehat H}(U)=M_i^\perp,\qquad
 \langle U-U\rangle=L_i^\perp.
\]
Indeed a nonempty proper subset of a prime quotient has no nontrivial period and, with at least two points, generates that quotient by differences. Thus all the \(L_i,M_i\) and restrictions of modulations to \(L_i\) agree. If \(j\ge2\), remove the common modulation on the nontrivial subgroup \(L\), pass to \(G/L\), and apply induction (the quotient still attains its envelope, at support \(ap\)). Its flag lifts back to \(G\).

Finally, suppose \(j=1\). The case \(r=2\) is the small-support theorem on the dual. For \(r\ge3\), the fixed \(H\) from the preceding paragraph has common \(M\) of order \(p\), with each fiber supported on a translate \(x_i+M\). For any \(\chi\) whose \(H\)-restriction lies in \(U\), the quotient transform has exactly one nonzero coordinate by (2) and \(t=p\). So \(A_i(\chi)/A_0(\chi)\) is a \(p\)-th root of unity (it is the ratio of a single character's values). For every \(\eta\in M^\perp\subset\widehat G\), \(\chi\eta\) is still such an extension, since \(U\) is periodic by the \(H\)-annihilator of \(M\), and
\[
 A_i(\chi\eta)=\overline{\eta(x_i)}\,A_i(\chi)
\]
because \(\eta\) is constant on \(x_i+M\). Dividing ratios yields \(\eta(p(x_i-x_0))=1\), hence \(p(x_i-x_0)\in M\). Therefore the support lies in \(x_0+p^{-1}(M)\). A proper subgroup would fit in some maximal subgroup of index \(p\), contrary to all \(t=p\). Thus \(pG\subset M\) and \(|G[p]|\ge p^{r-1}\).

On the other hand for **every** order-\(p\) subgroup \(K\) of \(\widehat G\), its annihilator has index \(p\) and uses \(t=p\), so there is at most one spectral point in each \(K\)-coset. Hence no pair of distinct spectral points has difference of order \(p\). The spectral support therefore injects into \(\widehat G/\widehat G[p]\), of size \(|pG|\le p\). This contradicts its required size \(b p^{r-2}>p\) for \(r\ge3\). This exhausts the argument.
