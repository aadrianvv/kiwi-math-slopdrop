# Infinite Fourier-translate rank for hypersurfaces with coprime parts at infinity

Research draft, 18 December 2026. Let \(0\ne f\in L^1(\mathbb R^n)\) have compact support, \(n\ge3\), and put \(F(z)=\int f(x)e^{iz\cdot x}\,dx\). Let \(L_i=Z(P_i)\subset\mathbb C^n\) be reduced algebraic hypersurfaces defined by nonconstant polynomials, and let \(p_i\) be the top homogeneous part of \(P_i\). Transverse means there are smooth points of \(L_1,L_2\) whose tangent spaces together span \(\mathbb C^n\).

**Theorem.** If \(L_1,L_2\) are transverse and \(p_1,p_2\) are coprime, the kernel \((u,w)\mapsto F(u+w)\) on \(L_1\times L_2\) has infinite rank. The same conclusion holds, even without global coprimality or a separate affine transversality hypothesis, if there is \(v\ne0\) with \(p_1(v)=p_2(v)=0\) and linearly independent complex gradients \(\nabla p_1(v),\nabla p_2(v)\).

This covers a Zariski-open dense set of pairs of arbitrary prescribed positive degrees and does not require a real form, an affine factor, or a line on either factor. Two nonzero homogeneous forms of prescribed degrees are generically coprime: noncoprime pairs form the finite union of the closed projective images of the common-factor multiplication maps, and coprime examples exist. A pair with coprime top forms is in fact transverse: otherwise all smooth tangent hyperplanes on both factors have one fixed direction \(H\); at a smooth point, constant tangent direction forces a neighborhood to be an open subset of a translate of \(H\). Its entire affine hyperplane then belongs to the algebraic zero set, and the same argument on each component shows both defining polynomials are products of parallel linear factors. Their leading forms would have a common factor. We have retained the transversality hypothesis for clarity.

The conclusion answers both [Ramm's 2006 Problems 3.1 and 3.2](https://arxiv.org/pdf/math/0603631#page=2), also [2009 §3](https://ajmaa.org/searchroot/files/pdf/v6n1/v6i1p15.pdf#page=3), in the stated scopes. As in the affine/vertical companion, use natural spanning of tangent spaces (two tangent bases cannot literally be disjoint members of one basis for two hypersurfaces when \(n\ge3\)). A nonzero finite evaluation minor implies the same lower bound for the rank of Ramm's integral operator by approximating each evaluation near a regular point by a compactly supported test of integral one in the corresponding positive smooth measure; its matrix of pairings approaches the evaluation matrix. Evaluation rank is also the number of independent translates. There is no conclusion for all pairs with a common top factor. Exact original-identifier and kernel priority searches including the Davis repository yielded no direct overlap. Related primary prior: [Rozenblum–Vasilevski (2016), Theorem 6.3](https://arxiv.org/pdf/1605.06681#page=14), building on [Rozenblum (2009), §6](https://arxiv.org/pdf/0904.0171), proves infinite rank for the fixed-energy Helmholtz sphere in \(n>2\), which is a same-leading-form case, not this generic-at-infinity theorem.

## 1. A finite collection of possible directions at infinity

Assume the kernel rank is at most \(R\); equivalently every \((R+1)\)-square evaluation minor vanishes. Choose smooth points \(u_0,w_0\) with distinct tangent hyperplanes. Choose a generic complex linear \(3\)-plane \(V\subset\mathbb C^n\) and put \(A=u_0+V\). At the chosen points we require \(V\) not to be contained in either tangent hyperplane, and \(V\cap T_{u_0}L_1\) not to be contained in \(T_{w_0}L_2\). These are nonempty open Grassmannian conditions (choose inside \(V\) independent vectors of the two distinguished directions). Then addition on the smooth local part of \((L_1\cap A)\times L_2\) is a submersion at \((u_0,w_0)\). There is a nonempty complex open set of sums \(z\) for which
\[
 C_z=L_1\cap A\cap(z-L_2)
 \tag{1}
\]
has a smooth one-dimensional germ: the submersion chart provides a nearby pair, and the two hypersurface equations restricted to \(A\) have independent differentials there, an open condition. Take the algebraic curve component containing that germ.

For coprime top forms the projective common zero set \(Z(p_1,p_2)\subset\mathbb P^{n-1}\) has dimension \(n-3\), and a generic projective \(2\)-plane \(\mathbb P(V)\) meets it in a finite set \(S\). This additional Grassmannian open condition is compatible with the preceding ones (the Grassmannian is irreducible). By homogenizing each affine equation in (1), every point at infinity of the curve belongs to \(S\), regardless of \(z\) or the translation of \(A\). A positive-dimensional affine algebraic curve has a point at infinity in its projective closure (equivalently, a positive-dimensional projective curve cannot be contained in an affine chart). At such a point choose a branch on the normalization. The affine coordinates, which are meromorphic on the normalization, have convergent Laurent expansions in a local parameter, so on the punctured disk the branch has a parametrization
\[
 u_z(\tau)=v_z\tau^{-d}+\sum_{k<d} b_k\tau^{-k}+O(\tau),
 \qquad d\ge1,\quad v_z\ne0,\quad [v_z]\in S.
 \tag{2}
\]
Here the displayed sum is finite with \(0\le k<d\). By rescaling the local parameter by a nonzero \(d\)-th root, \(v_z\) may be made the previously chosen vector representative of its projective direction.

In the alternative smooth transverse infinity hypothesis, the finite-set reduction is unnecessary. If \(m_i=\deg P_i\), solve the two equations
\[
 t^{m_1}P_1(y/t)=0,\qquad t^{m_2}P_2(z-y/t)=0
\]
near \((t,y)=(0,v)\) by the holomorphic implicit function theorem, with the remaining \(y\)-coordinates held constant. The left sides extend polynomially in \(t,y\), and their \(y\)-gradients at \(t=0\) are the two independent top gradients, one possibly multiplied by a sign. For every fixed \(z\) this gives \(u_z(t)=y(t)/t=v/t+O(1)\) meromorphically and \(z-u_z(t)\in L_2\), so (2) holds with the one prescribed \(v\) and \(d=1\).

## 2. Rank passes to a translated one-dimensional kernel

For any fixed \(z\) and branch in (2), use row points \(u_z((T+s_i)^{-1/d})\) and column points \(z-u_z((T+t_j)^{-1/d})\), choosing consistent roots near positive real \(T\to\infty\). Their sums tend to \(z+(s_i-t_j)v_z\): the leading difference is exactly \((s_i-t_j)v_z\), and each smaller pole contributes
\((T+s_i)^{k/d}-(T+t_j)^{k/d}=O(T^{k/d-1})\to0\). Bounded holomorphic remainders cancel in the limit. The minors therefore vanish in the limit for the one-dimensional translation kernel
\[
 (s,t)\longmapsto F(z+(s-t)v_z).
 \tag{3}
\]
In the coprime case only the finite choices \(v_z\in S\) are possible for the whole open set of sums. For each fixed direction, the condition that (3) has rank at most \(R\) is given by vanishing of its entire minor functions in \(z\). If no direction satisfies this identically, choose one nonzero minor function per direction. Their product is an entire function, not identically zero, yet vanishes on the open set of sums. Thus a single nonzero vector \(v\) gives rank at most \(R\) in (3) for **every** \(z\). In the transverse infinity case we already have this conclusion directly.

## 3. Bounded exponential type makes the frequency equation global

Let \(H_z(s)=F(z+sv)\), and let \(W_z\) be the span of all its complex translates in \(s\). Formula (3) says \(\dim W_z\le R\). This finite-dimensional space is stable under \(d/ds\), by locally uniform difference quotients of translates. Moreover, the cyclic span of \(H_z\) under derivatives equals \(W_z\): derivatives belong to \(W_z\), and their finite span is closed and contains every translate by the convergent Taylor series. Thus if \(r_z=\dim W_z\), the first \(r_z\) derivatives (including order zero) are independent and the monic constant-coefficient annihilator of \(H_z\) has minimal degree \(r_z\). Here \(r_z=0\) if \(H_z=0\).

All roots of this minimal annihilator have absolute value at most \(B=\sup_{x\in\operatorname{supp}f}|v\cdot x|\). Indeed, its solutions are sums of nonzero polynomial multiples of the exponentials \(e^{\lambda s}\) for the roots \(\lambda\); by minimality each root occurs. If a maximal-modulus root \(\lambda_*\) had modulus \(>B\), on the ray \(s=e^{-i\arg\lambda_*}r\) its exponential strictly dominates all other distinct roots. Its nonzero polynomial prefactor contradicts the global bound \(|H_z(s)|\le C_z e^{B|s|}\).

Let \(r=\max_z r_z\), which is positive since \(F\not\equiv0\), and choose \(z_0\) of maximal rank. Choose \(r\) fixed evaluation points in \(s\) making the matrix of the first \(r\) derivatives of \(H_{z_0}\) nonsingular. The same determinant \(\Delta(z)\) is entire in \(z\), and is nonzero at \(z_0\). On its nonzero locus, the coefficients of the monic order-\(r\) equation for \(H_z\) are recovered by evaluating the equation at these points; they are quotients of entire functions. Each is bounded there by the corresponding elementary symmetric bound for \(r\) roots of modulus at most \(B\). On an arbitrary complex line through \(z_0\), the denominator is not identically zero, so its zeros are isolated (or absent). The bounded quotients extend across them and are constant by the one-variable Liouville theorem. Therefore the coefficients agree everywhere on \(\{\Delta\ne0\}\) with their values at \(z_0\). In particular there is a single nonzero monic polynomial \(Q\) with \(Q(D_v)F=0\) on that open set, hence on all of \(\mathbb C^n\) by analyticity.

Restricting to real frequencies gives the zero Fourier transform of \(Q(i v\cdot x)f(x)\). This is an integrable compactly supported function. Since \(v\ne0\), its polynomial multiplier is nonzero and can vanish only on a real measure-zero set (a finite union of level sets of the nonzero complex linear form). Fourier uniqueness forces \(f=0\), the desired contradiction.
