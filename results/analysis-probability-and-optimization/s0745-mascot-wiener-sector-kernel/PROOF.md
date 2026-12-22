# Unimodular Wiener symbols with prescribed corner kernel

**Theorem.** Let \(K\subset\mathbb R^2\) be a planar angular sector of opening \(0<\vartheta<2\pi\), other than a half-plane, and let \(m\ge1\) be any integer. There exists a rational function \(a:\mathbb R^2\to\mathbb C\) with no real poles such that
\[
 |a|=1,\qquad a=1+\widehat u,\quad u\in L^1(\mathbb R^2),\qquad
 \dim\ker\bigl(\chi_K\mathcal F^{-1} a\mathcal F\big|_{L^2(K)}\bigr)=m . \tag{1}
\]
Here \(\widehat u(\xi)=\int e^{i x\cdot\xi}u(x)\,dx\); \(\mathcal F\) denotes the unitary transform with the same Fourier convention. Vectors on \(K\) are extended by zero. The Wiener multiplier \(a^{-1}=\bar a\) is also in the same unital algebra, and \(u\) may be taken with all absolute polynomial moments finite. The full convolution is unitary, while the corner compression is Fredholm of index zero and not invertible. The same symbols have at least \(m\) kernel vectors on every \(L^p(K)\), \(1\le p\le\infty\).

In particular the answer to [Mascarenhas, *On the invertibility of convolution operators on cones*, OTAMP 2012, Problem](https://nsa.fjfi.cvut.cz/problems/02_OTAMP_2012/2012-06/2012-06_OTAMP_Mascarenhas.pdf) is **no** in the exact stated Wiener-algebra class, even for every (nondegenerate) sector that is not a half-plane. Half-plane invertibility is the classical positive case noted in the source.

## 1. A scalar mixed-frequency Toeplitz model with exact kernel

Put \(r=1/\sqrt3\) and write
\[
 b(s)=b_-(s)b_+(s),\qquad
 b_-(s)=\frac{1-rs^{-1}}{1+rs^{-1}},\qquad b_+(s)=\frac{1+rs}{1-rs}.
\]
It is rational and nonvanishing on the circle, \(b(1)=1\), and \(|b(s)|=1\) there: \(b(s)\) is the quotient of the two unimodular Blaschke factors \((s-r)/(1-rs)\) and \((s+r)/(1+rs)\). Also
\[
 b(s)=-1+\frac{2(1-r^2)}{(1-rs)(1+rs^{-1})}.
\]
Since \(2(1-r^2)/(1+r^2)=1\), the Laurent coefficients are \(b_0=0\), \(b_k=r^k\) and \(b_{-k}=(-r)^k\) for \(k\ge1\). In particular they are absolutely summable.

On \(H^2(\mathbb T^2)\), write \(T_h=P_+M_h|_{H^2}\). For positive integers \(M,N\), consider \(B(z,w)=b(z^M w^{-N})\). Its Toeplitz operator decomposes by the two index residues \(0\le a<M\), \(0\le c<N\), and by the reduced total degree \(L=i+j\) of the basis monomial \(z^{a+Mi}w^{c+Nj}\). It preserves each such \(L+1\)-dimensional space, because every Fourier mode of \(B\) translates \((i,j)\) by \((k,-k)\); after orthogonal projection, moves outside the quadrant are discarded. With basis ordered by increasing \(i\), each block is the finite Toeplitz matrix \(T_{L+1}(b)=(b_{i-j})_{i,j=0}^L\).

These blocks are singular only in size one. Indeed for the lower shift \(S\) in dimension \(n\),
\[
 T_n(b)=(I-rS)^{-1}+(I+rS^*)^{-1}-2I .
\]
Multiplying by \(I-rS\) on the left and \(I+rS^*\) on the right, both of determinant one, gives
\[
 rS-rS^*+2r^2SS^*.
\]
The tridiagonal matrix has diagonal \(0,2r^2,\ldots,2r^2\), lower diagonal \(r\), and upper diagonal \(-r\). Its determinants are \(D_1=0,\ D_2=r^2\), and \(D_n=2r^2D_{n-1}+r^2D_{n-2}\) for \(n\ge3\). Thus \(D_n>0\) for all \(n\ge2\). The orthogonal block decomposition now gives
\[
 \ker T_B=\operatorname{span}\{z^a w^c:0\le a<M,\ 0\le c<N\},\qquad
 \dim\ker T_B=MN. \tag{2}
\]

## 2. Normalizing both points at infinity simultaneously

Define the normalized rational symbol on the bidisk boundary by
\[
 h(z,w)=\frac{b(z^M w^{-N})}{b(z^M)b(w^{-N})}. \tag{3}
\]
It is unimodular, and crucially \(h(1,w)=h(z,1)=1\). Neither the numerator's Toeplitz kernel nor its exact dimension is lost in the normalization: in fact \(h=h_- B h_+\), where
\[
 h_-=\bigl(b_-(z^M)b_+(w^{-N})\bigr)^{-1},\qquad
 h_+=\bigl(b_+(z^M)b_-(w^{-N})\bigr)^{-1}.
\]
These are coanalytic and analytic, respectively, in **both** variables, and bounded with bounded inverses in the same classes. The standard projected product rule is \(T_{h_- B h_+}=T_{h_-}T_B T_{h_+}\): multiplication by \(h_+\) preserves the analytic Hardy subspace, and multiplication by \(h_-\) preserves its orthogonal complement because the adjoint multiplier is analytic. The two outside Toeplitz factors are invertible, by the same rule or by taking adjoints of analytic multipliers. Hence (2) becomes
\[
 \ker T_h=h_+^{-1}\operatorname{span}\{z^a w^c:0\le a<M,\ 0\le c<N\}. \tag{4}
\]

## 3. Cayley pullback really belongs to the planar Wiener algebra

Let \(\zeta(\xi)=(\xi-i)/(\xi+i)\), and set \(a(\xi,\eta)=h(\zeta(\xi),\zeta(\eta))\). The one-variable unitary from \(L^2(\mathbb T)\) with normalized angular measure to \(L^2(\mathbb R)\) with Lebesgue measure is \(f\mapsto \pi^{-1/2}(\xi+i)^{-1}f(\zeta(\xi))\). It maps \(H^2(\mathbb T)\) onto the upper half-plane Hardy subspace of boundary functions, by the classical Cayley correspondence (equivalently use the complete Laguerre system after the Fourier transform). With the specified sign of Fourier transform, this upper-half-plane Hardy subspace is \(\mathcal F L^2(\mathbb R_+)\) by the half-line Paley–Wiener theorem. The tensor-square unitary intertwines \(T_h\) with the compression in (1) on the positive quadrant. In particular its kernel dimension there is exactly \(MN\).

We check the load-bearing Wiener condition, which does **not** follow just from continuity or invertibility in the bidisk model. Write \(h-1\) as a quotient of Laurent polynomials with denominator nonvanishing on \(\mathbb T^2\). The numerator vanishes identically at \(z=1\) and also at \(w=1\) by (3), hence is divisible by \((z-1)(w-1)\) in the Laurent polynomial ring. Thus \(h-1=(z-1)(w-1)H(z,w)\) for a smooth rational function \(H\) on \(\mathbb T^2\). The Cayley factors \(\zeta(\xi)-1\) and any fixed number of their derivatives are \(O((1+|\xi|)^{-1})\), and likewise in the other variable. The derivatives of any fixed order of the smooth pulled-back \(H\) are bounded. Therefore \(a-1\) and all its mixed derivatives \(\partial_\xi^i\partial_\eta^j(a-1)\) satisfy \(O_{i,j}((1+|\xi|)^{-1}(1+|\eta|)^{-1})\) and belong to \(L^2(\mathbb R^2)\).

Let \(u\) be the inverse Fourier transform of \(a-1\) in \(L^2\), with the convolution normalization. Plancherel applied to derivatives through order one in each variable gives \((1+x^2)^{1/2}(1+y^2)^{1/2}u\in L^2\). Cauchy–Schwarz with the reciprocal weight, which is in \(L^2(\mathbb R^2)\), gives \(u\in L^1\). Higher mixed derivatives give every absolute polynomial moment by the same argument. Both sides of \(a=1+\widehat u\) are continuous, so the equality holds everywhere. The reciprocal symbol has the same Wiener property since it is the complex conjugate of \(a\).

## 4. Other openings, multiplicities, and \(L^p\)

Every sector with opening in \((0,\pi)\) is an invertible real linear image of the quadrant; change variables in both physical and dual coordinates, replacing \(u(x)\) by \(|\det L|^{-1}u(L^{-1}x)\) and \(a(\xi)\) by \(a(L^\top\xi)\). This preserves all asserted properties and gives unitary equivalence on \(L^2\).

For an opening in \((\pi,2\pi)\), the complementary open sector agrees up to null boundary rays with a convex sector of opening in \((0,\pi)\). For projections \(P\) onto the smaller sector and \(Q=I-P\), and invertible full multiplier \(A\), the map \(x\mapsto Ax\) is a bijection
\[
 \ker(PA|_{P L^2})\ \longrightarrow\ 
 \ker(QA^{-1}|_{Q L^2}).
\]
Indeed \(PAx=0\) is equivalent to \(Ax\in Q L^2\), and then \(QA^{-1}Ax=0\); the converse follows by applying \(A^{-1}\). Thus the reciprocal symbol on the wider sector has the same exact nullity. Choose \(M=m,N=1\) for any prescribed \(m\). The Fredholm and index statements now follow from [Simonenko's theorem](https://doi.org/10.1070/SM1967v003n02ABEH002374), as also recalled in the original question: our symbol is nonvanishing and its limiting constant is 1.

For completeness, each kernel vector in (4) is a tensor product of rational analytic functions whose factors have no poles in the closed unit disk. Under the Cayley unitary the factors are rational with poles strictly below the real axis and decay as \(O(1/|\xi|)\) at infinity. Partial fractions and the elementary Fourier transform of \(x^{j-1}e^{-i\lambda x}\mathbf 1_{x>0}\), with \(\operatorname{Im}\lambda<0\), show that the associated physical functions are in \(L^1\cap L^\infty\). Thus the same independent kernel vectors belong to every \(L^p\) and the \(L^1\) convolution formula agrees with the \(L^2\) one there. For a reentrant sector their images under \(A=I+C(u)\) remain in all \(L^p\) by Young's inequality and give the same lower bound; exactness is asserted only for \(L^2\).

## Priority and the missed normalization

[Douglas–Howe, *On the \(C^*\)-algebra of Toeplitz operators on the quarter-plane*](https://www.mathnet.ru/php/archive.phtml?jrnid=mat&option_lang=eng&paperid=695&wshow=paper) already constructed **discrete** Fredholm noninvertible quarter-plane Toeplitz operators using mixed-degree one-variable symbols and total-degree blocks. [Böttcher, Theorem 13 and the following example](https://doi.org/10.1007/s10958-025-08153-w) gives the mechanism explicitly. [Mascarenhas's thesis, §2.2, pp. 17–18](https://monarch.qucosa.de/api/qucosa%3A18097/attachment/ATT-0/#page=18) even writes down the Cayley transfer of that example, but shows that its unnormalized symbol has different limits at infinity and hence is **not** in \(1+\widehat{L^1(\mathbb R^2)}\) (nor in the unitized algebra with another limiting constant). It leaves the genuine planar convolution problem open there and poses it again in 2012. The discrete noninvertibility idea, Cayley correspondence, and Simonenko Fredholm criterion are therefore not claimed new. The simultaneous normalization (3) does preserve the kernel and meets the missing Wiener-algebra condition; the rational unimodular choice makes its nullity exactly computable in every prescribed finite dimension. Targeted searches for a later resolution, including the recent Böttcher survey and the finite-section literature, did not locate a matching normalized planar counterexample.
