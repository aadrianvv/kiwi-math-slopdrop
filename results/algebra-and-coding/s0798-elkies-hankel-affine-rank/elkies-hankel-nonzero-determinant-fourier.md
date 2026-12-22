# Elkies's nonzero Hankel-determinant Fourier transforms

## 1. Scope and statements

At the end of [Elkies, *On Finite Sequences Satisfying Linear Recursions*, NYJM 8 (2002), §4, pp. 96–97](https://nyjm.albany.edu/j/2002/8-5.pdf#page=13), after his zero-determinant formula (35), he asks for an analogous formula or estimate for each fixed nonzero determinant level. We give an explicit arithmetic formula over every finite field. Over odd fields, the quadratic component has a factorized formula and two distinct exponential scales. In particular over \(\mathbb F_3\) this describes the whole nonzero spectrum, not just one component. Elkies did not conjecture that the same uniform bound as for the zero level would hold.

Let \(k=\mathbb F_q\), \(N\ge1\), \(H(x)=(x_{i+j})_{0\le i,j<N}\) for \(x\in k^{2N-1}\), and \(P(T)=\sum_{i=0}^{2N-2}p_i T^i\). Fix a nontrivial additive character \(\psi\) of \(k\); all Fourier transforms here are unnormalized with the plus sign. Write
\[
 F_{N,c}(P)=\sum_{\det H(x)=c}\psi\!\left(\sum_i p_i x_i\right),\qquad
 S_{N,\chi}(P)=\sum_x \chi(\det H(x))\psi\!\left(\sum_i p_i x_i\right).
\]
Every multiplicative character, including the principal one, is extended by zero at zero. Then for \(c\ne0\),
\[
 F_{N,c}(P)=\frac1{q-1}\sum_\chi \overline{\chi(c)}\,S_{N,\chi}(P). \tag{1}
\]
An all-character formula for \(S\), with local Gauss sums over residue **fields**, is in §2.

For odd \(q\) write \(\eta\) for the quadratic character and \(g=\sum_{b\in k}\psi(b^2)\), so \(|g|=\sqrt q\) and \(g^2=\eta(-1)q\). Section 3 gives an Euler product for \(S_{N,\eta}(P)\). In particular for \(P=b\in k^\times\) constant and \(N\ge2\),
\[
 S_{N,\eta}(b)=\eta(b)^N g^N q^{N-1}(1-1/q).                \tag{2}
\]
For fixed odd \(q\), uniformly over nonzero \(P\) in the indicated degree range as \(N\to\infty\),
\[
\begin{array}{ll}
 S_{N,\eta}(P)=O(q^{N+o(N)}),& P\text{ not a scalar times a square},\\[2pt]
 S_{N,\eta}(P)=\eta(b)^N g^N q^{N-1}(1-1/q)+O(q^{N+o(N)}),
      &P=b A(T)^2,\ \ b\in k^\times .
\end{array}                                                    \tag{3}
\]
Here the \(o(N)\) in uniform bounds can be read as any prescribed positive multiple of \(N\) for all sufficiently large \(N\). For \(q=3\), the nonzero determinant levels have exactly these two mechanisms: at nonzero \(P\), \(F_{N,c}(P)=\eta(c)S_{N,\eta}(P)/2+O(q^{N+o(N)})\). For any odd \(q\), (2) implies that the zero-level order \(q^{N+o(N)}\) cannot hold uniformly over all nonzero levels and frequencies. In fact the maximum over \(c\ne0,P\ne0\) is \(q^{(3/2+o(1))N}\), as shown in §4. No conjectural same-scale prediction is attributed to the original paper.

## 2. Rational moments and an all-character formula

For a monic polynomial \(Q\) of degree \(N\), denote \(\lambda_Q(R)=[T^{-1}]R(T)/Q(T)\) in the Laurent expansion at infinity. It is a well-defined functional on \(k[T]/Q\). The canonical pairing \(\lambda_Q(UV)\) in its monomial basis is zero below total degree \(N-1\) and one on that anti-diagonal, hence nondegenerate of discriminant \(\epsilon_N=(-1)^{N(N-1)/2}\). The matrix of \(\lambda_Q(AUV)\) is the Hankel matrix for the moments of \(A/Q\) and has determinant \(\epsilon_N \operatorname{Res}(Q,A)\): multiplication by \(A\) in \(k[T]/Q\) has determinant the resultant, including multiplicities (over a splitting field, the block at each root is triangular). In particular \(A/Q\) gives nonsingular Hankel data just when \((A,Q)=1\).

The map from coprime \(A,Q\), \(\deg A<N,\ Q\) monic of degree \(N\), to the first \(2N-1\) Laurent moments is exactly \(q\)-to-one onto the nonsingular Hankel data. This is [García-Armas–Ghorpade–Ram, arXiv:1011.1760, Theorem 3.5 and proof (published JCTA 2011)](https://arxiv.org/pdf/1011.1760#page=4); directly, append any \(x_{2N-1}\). Solve the \(N\) linear equations with matrix \(H(x)\) for the lower coefficients of the monic length-\(N\) recurrence \(Q\), then take \(A\) to be the polynomial part of \(Q\sum_{i=0}^{2N-1}x_iT^{-i-1}\). The recurrence makes the first \(N\) negative coefficients of that product zero, so dividing by \(Q\) preserves all \(2N\) moments. The nonsingularity just proved ensures coprimality. Conversely every such fraction gives the indicated unique solution for its own appended moment. Thus
\[
 S_{N,\chi}(P)
 =\frac{\chi(\epsilon_N)}q\sum_{\deg Q=N,\ Q\ {\rm monic}}
     \sum_{A\bmod Q}
       \chi(\operatorname{Res}(Q,A))\,\psi(\lambda_Q(PA)).       \tag{4}
\]

For each monic irreducible \(\pi\), let \(d=\deg\pi,\ \rho=q^d,\ k_\pi=k[T]/\pi\), with norm \(\mathcal N_\pi:k_\pi^\times\to k^\times\). For a factor \(\pi^e\parallel Q\) put \(U_\pi=Q/\pi^e\), and set \(t=v_\pi(P)\), with \(t=\infty\) at \(P=0\). Define
\[
 L_{\pi,e}(\chi,P)=
 \begin{cases}
 0,&e>t+1,\\[2pt]
 \rho^{e-1}\displaystyle\sum_{w\in k_\pi^\times}
        \chi(\mathcal N_\pi w)^e\,
        \psi\bigl(\lambda_\pi((P/\pi^{e-1})w)\bigr),&e\le t+1 .
 \end{cases}                                                  \tag{5}
\]
In the second line \(P=0\) means a zero argument. This is a residue-field Gauss sum with no Hankel matrices; if the additive character is trivial, its value inside the prefactor is \(\rho-1\) for a trivial multiplicative character and zero otherwise. If the additive character is nontrivial and the multiplicative character trivial it is \(-1\). For two nontrivial characters its absolute value is \(\sqrt{\rho}\).

The explicit arithmetic formula is
\[
 S_{N,\chi}(P)=\frac{\chi(\epsilon_N)}q
     \sum_{\deg Q=N,\ Q\ {\rm monic}}\ 
       \prod_{\pi^e\parallel Q}\chi(\mathcal N_\pi U_\pi)^e L_{\pi,e}(\chi,P).
                                                                \tag{6}
\]
The argument \(U_\pi\) in the norm is its residue. Indeed write \(A=\sum_\pi U_\pi B_\pi\bmod Q\) with \(B_\pi\bmod\pi^e\). These variables are independent by the Chinese remainder theorem. The additive phase splits into \(\lambda_{\pi^e}(P B_\pi)\), and the norm factor is \(\mathcal N_\pi(U_\pi B_\pi)^e\) at \(\pi\), since the resultant with \(\pi^e\) is the \(e\)-th power of the norm at \(\pi\). The norm weight depends only on \(B_\pi\bmod\pi\). Summing over its lifts kills the term unless \(\pi^{e-1}\mid P\): the additive restriction is \(\psi(\lambda_{\pi^{e-1}}(P\,\cdot))\), nontrivial unless the reduction of \(P\) is zero by nondegeneracy and \(k\)-linearity of the canonical pairing. The \(e=1\) case has no lift condition. In the surviving case the additive character descends to \(k_\pi\), with \(\rho^{e-1}\) lifts, proving (5) and (6). Equations (1), (5), (6) use only the dual polynomial, monic degree-\(N\) polynomials, resultants/norms and finite-field Gauss sums; no transform of an unknown rank event remains.

## 3. The quadratic factorization

For \(\chi=\eta\), the cross resultants in (6) cancel against the quadratic character of the Vandermonde reversal sign:
\[
 \eta(\epsilon_N)\prod_{\pi^e\parallel Q}\eta(\mathcal N_\pi U_\pi)^e
       =\prod_{\pi^e\parallel Q}\eta(\epsilon_{de}).
\]
In fact each pair of different prime-power factors \(U,V\) contributes \(\eta(\operatorname{Res}(U,V)\operatorname{Res}(V,U))=\eta((-1)^{\deg U\deg V})\); the exponents are exactly the cross terms from \(\binom{N}{2}\). Therefore
\[
 S_{N,\eta}(P)=\frac{g^N}{q}[z^N]\prod_{\pi}
       \left(1+\sum_{e\ge1}a_{\pi,e}(P)z^{de}\right),           \tag{7}
\]
where \(a_{\pi,e}=0\) if \(e>t+1\), and the remaining coefficients are
\[
\begin{array}{c|cc}
 & e\le t & e=t+1\\ \hline
 e \text{ even}
 &\rho^{e/2-1}(\rho-1)&-\rho^{e/2-1}\\
 e \text{ odd}
 &0& \rho^{(e-1)/2}\eta(\mathcal N_\pi(P/\pi^t)).
\end{array}                                                   \tag{8}
\]
For \(t=\infty\) only the first column applies. For even \(e\), (8) comes from the trivial multiplicative character in (5) and \(\eta(\epsilon_{de})/g^{de}=\rho^{-e/2}\). For odd \(e=t+1\), abbreviate \(R=P/\pi^t\bmod\pi\ne0\). The field quadratic residue character is \(\eta\circ\mathcal N_\pi\). Thus the residue-field sum in (5) equals \(\sum_{b\in k_\pi}\psi(\lambda_\pi(R b^2))\), because the additive character sums to zero alone and each \(u\) has \(1+\eta(\mathcal N_\pi u)\) square roots (with the correct one at zero). In the monomial basis this is the elementary \(d\)-variable quadratic Gauss sum \(g^d\,\eta(\epsilon_d)\eta(\mathcal N_\pi R)\), using the pairing determinant in §2. Now \(\binom{de}{2}-\binom d2\equiv d(e-1)/2\pmod2\) for odd \(e\), and \(g^{d(e-1)}=(\eta(-1)q)^{d(e-1)/2}\). This gives the last entry in (8) after normalizing by \(g^{de}\). All equalities are formal coefficientwise, involving only finitely many primes for any fixed coefficient.

For a nonzero constant \(P=b\), the local factor is \(1+\eta(b)^d z^d=(1-z^{2d})/(1-\eta(b)^d z^d)\). Unique factorization of monic polynomials therefore gives \((1-qz^2)/(1-\eta(b)qz)\) for the product. Its degree-\(N\) coefficient for \(N\ge2\) is \(\eta(b)^N q^N(1-1/q)\), proving (2). At \(P=0\) the product is \((1-qz^2)/(1-q^2z^2)\) by the even-e geometric series in (8).

## 4. Bounds and the scalar-square resonance

For a nontrivial \(\chi\) and \(P\ne0\), at primes not dividing \(P\) formula (5) is zero unless \(e=1\), with absolute value \(q^{d/2}\) then. Split \(Q=Q_{\rm bad}Q_{\rm good}\) into its prime factors dividing and not dividing \(P\). If \(D=\deg Q_{\rm bad}\), each bad local contribution is at most \(q^{de}\), and there are at most \(q^{N-D}\) good polynomials with that degree, each contribution bounded by \(q^{(N-D)/2}\). The possible bad parts number at most \(\prod_{\pi\mid P}(v_\pi(P)+2)=q^{o(N)}\) uniformly at fixed \(q\): this is bounded by \(\prod_{\pi\mid P}(v_\pi(P)+1)^2\), subexponential by Elkies's elementary [Lemma 7](https://nyjm.albany.edu/j/2002/8-5.pdf#page=11) on polynomial divisors. Thus (6) gives \(|S_{N,\chi}(P)|\le q^{(3/2)N+o(N)}\). At \(P\ne0\) the principal component is minus the Fourier transform of the singular indicator, bounded by \(q^{N+o(N)}\) by Elkies's (35) and Lemma 7, applied to the degree-\((2N-2)\) homogenization of \(P\). Formula (1) gives the upper bound for every nonzero level. At any nonzero constant frequency (2), together with \(S_{N,\eta}=\sum_{c\ne0}\eta(c)F_{N,c}\), proves the lower bound \(q^{(3/2-o(1))N}\) on the maximum over levels for odd \(q\).

Here is the finer quadratic dichotomy (3). Factor \(P=bD A^2\), with \(D\) monic squarefree, \(A\) monic, and \(b\in k^\times\). Write \(\theta_\pi=\eta(\mathcal N_\pi(bD))\), extended by 0 at ramified primes. In (7) one can write the product as
\[
 (1-qz^2)\,L(z)\prod_{\pi\mid P} B_\pi(z),\qquad
 L(z)=\prod_\pi(1-\theta_\pi z^{d})^{-1}.
 \tag{9}
\]
For \(t=v_\pi(P)\ge1\), \(j=\lfloor t/2\rfloor\), \(u=z^d\), the polynomial correction is
\[
 B_\pi(z)=
 \begin{cases}
 \displaystyle\sum_{\ell=0}^{j}(\rho u^2)^\ell,&t\text{ odd},\\[4pt]
 \displaystyle\sum_{\ell=0}^{j}(\rho u^2)^\ell-
       \theta_\pi u\sum_{\ell=0}^{j-1}(\rho u^2)^\ell,&t\text{ even}.
 \end{cases}
\]
This is direct geometric-series algebra: the local factor in (7) is \(B_\pi(1-u^2)/(1-\theta_\pi u)\), also for \(t=0\) with \(B_\pi=1\); if \(t\) is even, the square part of \(P/\pi^t\) is a unit square and its character drops. The divisor bound gives \(\prod|B_\pi(z)|\le q^{o(N)}\) on \(|z|\le q^{-1/2}\), since each is at most \(2(j+1)\).

For \(D\ne1\), \(L(z)=(1-\theta_\infty z)\prod_{i=1}^{2h}(1-\beta_i z)\) for the smooth projective model of \(y^2=bD(T)\), of genus \(h=\lfloor(\deg D-1)/2\rfloor\). Here \(\theta_\infty=0\) for odd degree, and \(\eta(b)\) for even degree. This identity follows by counting the fibers over finite \(T\) and the one or two points over infinity in the zeta function. Equivalently the \(r\)-th logarithmic coefficient is \(r^{-1}\sum_{x\in\mathbb F_{q^r}}\eta_r(bD(x))\), where \(\eta_r\) is the quadratic character over the extension; a degree-\(d\) prime has \(d\) such points exactly when \(d\mid r\), with character lifted by the \((r/d)\)-th power. [Weil's Riemann hypothesis for curves, in this form e.g. Rudnick §2.2](https://www.math.tau.ac.il/~rudnick/papers/acta2010.pdf#page=6) gives \(|\beta_i|=\sqrt q\). Consequently the logarithmic coefficient times \(r\) is bounded by \(\min(q^r,1+2h q^{r/2})\). Fix \(s<q^{-1/2}\). The sum up to any fixed cutoff \(M\) for \(\log|L|\) on \(|z|=s\) is bounded independently of \(N\) by the first estimate, while the remaining series has absolute value \(O(N\sum_{r>M}(\sqrt q\,s)^r/r)\) by the second, since \(2h\le2N-2\). First let \(N\to\infty\), then \(M\to\infty\), giving a uniform upper bound \(\sup_{|z|=s}|L(z)|\le q^{o(N)}\). Cauchy's inequality in (9), with \(s\) arbitrarily close to \(q^{-1/2}\), now proves the first line of (3) after multiplication by \(g^N/q\).

If \(D=1\), put \(\epsilon=\eta(b)\), \(z_0=\epsilon/q\). Then \(L(z)=(1-\epsilon qz)^{-1}\) and \(B_\pi(z_0)=1\) for every prime: now \(t\) is even and the two sums telescope using \(\rho u^2=\theta_\pi u=\rho^{-1}\). Thus \(J(z)=(1-qz^2)\prod B_\pi(z)\) has \(J(z_0)=1-1/q\). Split \(J(z)/(1-\epsilon qz)\) into its pole \((1-1/q)/(1-\epsilon qz)\) plus the polynomial \((J(z)-J(z_0))/(1-\epsilon qz)\). On any fixed circle \(q^{-1}<|z|=s<q^{-1/2}\) the latter is again bounded by \(q^{o(N)}\). Cauchy's inequality gives the same error as before and the pole gives the main term in (3).

## 5. Priority and exact checks

The coprime rational-fraction fiber and the canonical pairing mechanism are standard and explicitly credited to García-Armas–Ghorpade–Ram as above (their proof uses the classical Bézout–Hankel identity). Elkies's rank transform (35) is only for the zero determinant level and does not give (6)–(9). The quadratic Gauss sum and Weil curve inputs are classical. Searches on the exact paper/question, character-weighted Hankel determinants, resultant Fourier transforms, and Cinna, OpenAI Math, aiXiv and Hexagon located the referenced prior ingredients but no exact transform or spectral-resonance overlap.

The coefficient formulas (7)–(8) were independently replayed by comparing exact finite-field elimination and the full Fourier transform with arithmetic in \(\mathbb Z[\omega]\), \(\omega=e^{2\pi i/3}\), for every frequency over \(\mathbb F_3\) and \(N=1,2,3,4\) (2,460 comparisons). With \(\psi(1)=\omega\), the constant-one frequency gives \(1+2\omega,-6,-18-36\omega,162\), respectively. The proof is not conditional on these diagnostics.
