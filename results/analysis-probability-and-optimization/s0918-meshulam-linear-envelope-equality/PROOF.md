# All equality cases in Meshulam's envelope, for arbitrary finite abelian groups

For a finite abelian group \(G\) of order \(n\), let \(u_n\) be the piecewise linear function joining the points \((d,n/d)\) for divisors \(d\mid n\), in increasing order. Meshulam's inequality gives \(|\operatorname{supp}\widehat f|\ge u_n(|\operatorname{supp}f|)\) for \(f\ne0\).

**Theorem.** Its exact envelope equality cases are the translated and modulated subgroup indicators at divisor supports, and only the following at non-divisor supports. The two adjacent divisors enclosing \(|\operatorname{supp}f|\) are necessarily \(d,pd\) for a prime \(p\). For some integer \(2\le a\le p-1\) the two support sizes are \(ad\) and \((p+1-a)n/(pd)\). There is a subgroup flag \(L<M\le G\) with \(|L|=d\), \([M:L]=p\), a coset \(x_0+M\), a character \(\gamma\), and a prime-group extremizer \(h\) on \(M/L\) with supports \(a,p+1-a\), such that
\[
 f(x_0+m)=\gamma(x_0+m)h(m+L),\quad m\in M,\qquad f=0\text{ off }x_0+M.
\]
Every listed case at adjacent \(d,pd\) is an equality case. A flag prime step whose endpoints are not adjacent does not give equality at any strictly interior \(a\).

This companion to the [separate all-\(p\)-groups proof](meshulam-envelope-all-abelian-p-groups.md) closes the arbitrary-mixed-prime case. It classifies the witnesses for the **linear envelope**, not the equality cases of the discrete Hamming function for values lying strictly above that envelope. The numerical Hamming function for arbitrary finite abelian groups is already due to Delvaux–Van Barel ([Theorem 20 and Corollary 21](https://doi.org/10.1016/j.laa.2007.05.009)). Bonami–Ghobber ([arXiv:1003.5060](https://arxiv.org/abs/1003.5060)) treat equality classification for order \(p^2\) and much of \(pq\), and credit earlier cyclic prime-power coverage. The new general rigidity uses the all-\(p\)-groups theorem plus a mixed-prime cofactor argument; a targeted priority search found no matching all-finite-abelian envelope classification.

## 1. Equality of the numerical factorization bound

If \(n=n_1n_2\) and \(s\in[1,n_1]\), \(t\in[1,n_2]\), take independent random variables \(S,T\) supported on the two adjacent divisors of \(n_1,n_2\) enclosing their means \(s,t\), or deterministic if the mean is a divisor. Thus
\[
 u_{n_1}(s)u_{n_2}(t)
   =\mathbb E\frac{n}{ST}
   =\mathbb E u_n(ST)
   \ge u_n(st).                                                 \tag{1}
\]
The equality requirement is that all values of \(ST\) lie in one affine segment of \(u_n\). The slopes of adjacent segments at divisors are \(-n/(d_1d_2)\), and strictly increase through each interior divisor. If both \(S,T\) are nondegenerate, there are product divisors strictly between the least and the greatest product divisors, violating equality. If just one is nondegenerate, equality requires that its two endpoints, multiplied by the deterministic divisor from the other factor, are adjacent divisors of \(n\).

For a subgroup \(H\le G\), take \(s\) to be the minimum size of any nonzero \(H\)-coset fiber of \(f\), and \(t\) the number of nonzero fibers. Let \(U\) be the union of their \(H\)-Fourier supports. For each \(\xi\in U\) the full Fourier support over \(\xi\) comes from the Fourier transform of a nonzero function on \(G/H\) supported in at most \(t\) cosets, by twisting an extension of \(\xi\) as usual. Thus, with \(k=|\operatorname{supp}f|\),
\[
 |\operatorname{supp}\widehat f|\ge |U|u_{|G/H|}(t)
   \ge u_{|H|}(s)u_{|G/H|}(t)\ge u_n(st)\ge u_n(k).              \tag{2}
\]
If equality holds, strict decrease gives \(st=k\), every occupied \(H\)-coset fiber has size \(s\), all have identical \(H\)-Fourier support \(U\) of size \(u_{|H|}(s)\), and every nonzero quotient slice attains its bound with support of size \(t\).

For clarity, the adjacent-prime segment requirement can be deduced directly from (1)–(2), or from the known numerical theorem. Take \(H\) of any prime index \(q\) and induct on \(|G|\), assuming \(k\) is not a divisor. If \(1<t<q\), (1) forces \(s\) to divide \(|H|\), and \(s,qs\) to be adjacent divisors of \(n\); then \(k=st\) and the prime parameter is \(a=t\). Otherwise \(t=1\) or \(q\). The occupied fiber is itself an exact envelope extremizer on \(H\), at a non-divisor size \(s\) (else \(st\mid n\)). By induction \(s=a d'\) is strictly between adjacent divisors \(d',pd'\) of \(|H|\), a prime ratio; (1) forces \(td',tpd'\) adjacent in \(n\). The prime-order base case is immediate. The alternatives at divisor \(k\) are classical Donoho–Stark equality and are excluded below.

## 2. Sylow split and common primal flags

Write uniquely \(G=P\times Q\), where \(P\) is its \(p\)-Sylow factor and \(p\nmid |Q|\). Write \(d=p^j d_Q\) with \(d_Q\mid |Q|\); the adjacent divisors being used are \(d,pd\). If \(Q\) is trivial use the separate \(p\)-group theorem. Otherwise use (2) with \(H=P\). Exactly one coordinate is nondegenerate in (1), since \(k\) is not a divisor of \(n\). It cannot be the \(Q\)-coordinate: in that case the ratio of the adjacent divisor endpoints would be a ratio of \(p\)-free integers, not \(p\). Hence \(t=d_Q\) and \(s=a p^j\): the deterministic \(t\) and the \(p\)-power lower endpoint must multiply to \(d\).

Write \(f_b(x)=f(x,b)\) on active \(b\in Q\), and \(A_\xi(b)=\widehat f_b(\xi)\) for \(\xi\in U\). Each \(P\)-fiber is an envelope extremizer with common spectrum \(U\). Its prime flag \(L_b<M_b\le P\) from the \(p\)-group theorem is recovered from \(U\): its annihilators \(M_b^\perp\) and \(L_b^\perp\) are respectively the translation stabilizer and the subgroup generated by differences of \(U\), because \(U\) selects between 2 and \(p-1\) cosets in a prime quotient. Thus all share \(L,M\) and the same modulation restriction to \(L\). Their supporting \(M\)-cosets \(x_b+M\) may initially vary.

For each \(\xi\in U\), the \(Q\)-function \(A_\xi\) has support all the active \(b\), with size \(t=d_Q\), and attains Donoho–Stark equality on \(Q\). Hence the active set is a single common coset \(b_0+N\), \(|N|=d_Q\), and
\[
 A_\xi(b)/A_\xi(b_0)\quad\text{is a character on }b-b_0\in N.
                                                               \tag{3}
\]
In particular each ratio is a root of unity of order dividing \(|Q|\). If \(\zeta\in M^\perp\subset\widehat P\) and \(\xi\in U\), then \(\xi\zeta\in U\), and
\[
 A_{\xi\zeta}(b)=\overline{\zeta(x_b)}A_\xi(b).
\]
Taking the quotient of (3) for \(\xi\zeta\) and \(\xi\) shows that \(\zeta(x_b-x_{b_0})\) has \(p'\)-order; it also has \(p\)-power order. Therefore it is one for every \(\zeta\in M^\perp\) and all \(x_b+M\) agree.

Remove the common \(P\)-translation and modulation on \(L\), and restrict to \(M/L\simeq\mathbf Z/p\). The resulting prime functions \(h_b\) all have the same spectral support \(Y\), \(|Y|=p+1-a\), though their time supports may initially differ. For each \(\eta\in Y\) choose a common extension in the original spectrum \(U\). The translation and modulation factors in \(A_\xi\) are independent of \(b\), so the ratios \(\widehat h_b(\eta)/\widehat h_{b_0}(\eta)\) remain the \(p'\)-roots of (3). The only issue is to rule out a changing character in (3) as \(\eta\) varies.

## 3. A prime cofactor invariant and removal of phase coupling

Let \(\omega=e^{2\pi i/p}\), let \(K=\mathbf Q(\omega)\), and use the localization of the cyclotomic integers at \(\pi=\omega-1\), whose residue field is \(\mathbf F_p\). For lists of distinct residues \(X=(x_1,\ldots,x_m), Z=(z_1,\ldots,z_m)\) with \(m<p\), the Fourier minor satisfies
\[
 \frac{\det(\omega^{x_i z_j})_{i,j=1}^m}{\pi^{m(m-1)/2}}
 \ \equiv\
 \frac{\prod_{i<j}(x_j-x_i)\prod_{i<j}(z_j-z_i)}
      {\prod_{\ell=0}^{m-1}\ell!}\pmod{\pi}.                       \tag{4}
\]
All factors on the right are units mod \(p\). Here is an elementary proof. For variables \(u_j\), the determinant \(\det(u_j^{x_i})\) (use representatives \(0,\ldots,p-1\)) is alternating in its columns, so divide it by the Vandermonde \(\prod_{i<j}(u_j-u_i)\) in the integer polynomial ring. At all \(u_j=1\) the quotient is \(\det(\binom{x_i}{\ell})_{i=1,\ldots,m;\ \ell=0,\ldots,m-1}\): expand at \(u_j=1+v_j\) and read the coefficient of the lowest nonzero total degree \(m(m-1)/2\). This binomial-polynomial determinant is \(\prod_{i<j}(x_j-x_i)/\prod_\ell\ell!\) from the leading coefficients of the column polynomials. Substitute \(u_j=\omega^{z_j}\), for which \((u_j-u_i)/\pi\equiv z_j-z_i\pmod{\pi}\). This proves (4), including the cofactor signs by keeping fixed list order.

Now \(\widehat h_b\), restricted to \(Y\), is a null vector of the \((|Y|-1)\times |Y|\) matrix of inverse Fourier rows at the missing time positions of \(h_b\). These positions are distinct, with cardinality \(p-a=|Y|-1\). The cofactor vector spans the nullspace, and (4) shows that its nonzero coordinate ratios are in \(K\) and are units locally. For fixed ordered \(Y\) and base \(\eta_0\in Y\), the reduction modulo \(\pi\) of each ratio
\[
 \widehat h_b(\eta)/\widehat h_b(\eta_0)
\]
depends **only** on \(Y,\eta,\eta_0\), because the Vandermonde in the missing time coordinates and the factorials cancel between cofactors. In particular
\[
 \frac{\widehat h_b(\eta)/\widehat h_{b_0}(\eta)}
      {\widehat h_b(\eta_0)/\widehat h_{b_0}(\eta_0)}
\]
is in \(K\), is a root of unity of order dividing \(|Q|\), and reduces to one modulo \(\pi\). Such a root is one: otherwise if \(z^m=1\), \(p\nmid m\), the factor \(1+z+\cdots+z^{m-1}\) is a unit mod \(\pi\), so \((z-1)(1+z+\cdots+z^{m-1})=0\) forces \(z=1\). This deals in particular with possible even-order sign coupling when \(Q\) has even order.

The ratios in (3) are consequently independent of \(\eta\). Fourier inversion yields \(h_b=\beta(b-b_0)h_{b_0}\), with one character \(\beta\) of \(N\) (extend it to \(Q\)). The original \(f\) is precisely a modulated flag on \(L\times N<M\times N\) in the stated coset, with \(|L\times N|=d\) and index \(p\). Conversely summing over the subgroup cosets computes its two supports as claimed. For non-adjacent prime-step endpoints, strict convexity at an intermediate divisor forces the endpoint chord to lie strictly above the envelope at every strictly interior point, completing the exact characterization.
