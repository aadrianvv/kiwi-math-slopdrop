# The amenability threshold for nonabelian positive definite coset averages

17 December 2026. Research draft, independently proof-checked.

Let \(G\) be a locally compact group and \(H\) a closed normal subgroup. Use left Haar measure \(dh\) on \(H\) and write
\[
 m_H(Eh)=\Delta_H(h)m_H(E),\qquad
 m_H(gEg^{-1})=\delta(g)m_H(E).
\]
These specify the modular function on \(H\) and the conjugation modulus of \(G\) on \(H\), respectively, without convention ambiguity. If \(H\) is amenable, and \(f:G\to[0,\infty)\) is continuous positive definite with
\[
 A=\int_H f(h)\Delta_H(h)^{-1/2}\,dh<\infty,
\]
then the formula
\[
 P(gH)=\delta(g)^{1/2}\int_H f(gh)\Delta_H(h)^{-1/2}\,dh \tag{1}
\]
defines an everywhere finite nonnegative uniformly continuous positive definite function on \(G/H\), bounded by \(A\). The half-density factor is unnecessary inside the integral when \(H\) is unimodular. The outside factor is unnecessary when conjugation preserves its Haar measure; in particular both disappear in the abelian case.

Conversely, for **every nonamenable locally compact** \(H\), the group \(G=H\times C_2\) admits a continuous nonnegative positive definite \(f\) whose weighted identity coset integral is finite and whose other weighted coset integral is infinite. There are also compactly supported examples with both finite but violating positive definiteness after averaging. Thus amenability is exactly the boundary for a universal pointwise assertion of this kind, even for the two-element quotient test.

This extends the precise coset-continuity result answering [Borisov (1999), §5 Question 1](https://arxiv.org/pdf/math/9906126#page=11) and addresses that aspect of his broader Question 3 in general locally compact groups. It does not propose a full noncommutative analogue of Borisov's entire “good” function theory. The proof uses standard Reiter and Kesten/Hulanicki amenability criteria. No novelty for those criteria is claimed.

## 1. The positive direction

Both moduli are positive continuous homomorphisms; for the continuity of \(\delta\), integrate a nonzero compactly supported continuous function after the conjugation and use uniform compact supports for \(g\) in a compact neighborhood. They satisfy \(\delta(h)=\Delta_H(h)^{-1}\) for \(h\in H\), by left invariance, and conjugation by \(G\) preserves \(\Delta_H\), since it carries a Haar measure to a scalar multiple. Consequently the integral in (1) transforms by \(\Delta_H(h_0)^{1/2}\) when \(g\) is replaced by \(gh_0\), and the outside factor cancels it. The product in (1) is thus well-defined as a possibly infinite function on the quotient.

The right regular representation on \(L^2(H,dh)\) sends a vector \(\rho(t)\) to \(\Delta_H(u)^{1/2}\rho(tu)\). It is conjugate to the left regular representation by the unitary \(\rho(t)\mapsto\Delta_H(t)^{-1/2}\rho(t^{-1})\). By Reiter's \(P_2\) property for amenable locally compact groups (e.g. [Daws–Runde, §2](https://arxiv.org/pdf/0705.3432)), choose a net of nonnegative unit vectors \(\rho_i\) approximately invariant under right regular translations, uniformly on compact sets. They can be taken compactly supported: truncate a nonnegative \(L^2\) vector on a sufficiently large compact set, renormalize, and use unitarity to keep the perturbation bounds uniform. Set
\[
 \psi_i(u)=\Delta_H(u)^{1/2}\int_H \rho_i(t)\rho_i(tu)\,dt .
\]
Then \(0\le\psi_i\le1\); each is compactly supported, continuous and tends to 1 uniformly on any compact subset.

For any finite list \(g_1,\ldots,g_n\in G\) the matrices
\[
 K_i(k,j)=\int_H\int_H f(g_k^{-1}t^{-1}s g_j)\rho_i(t)\rho_i(s)\,ds\,dt
          =\int_H f(g_k^{-1}u g_j)\Delta_H(u)^{-1/2}\psi_i(u)\,du \tag{2}
\]
are positive semidefinite. For the first assertion, write \(f(a)=\langle v,\pi(a)v\rangle\) with the GNS convention linear in the second argument; the first integral is the Gram matrix of \(\int_H \rho_i(t)\pi(tg_j)v\,dt\). Compact support gives absolute norm integrability of these vectors. The second equality uses \(s=tu\) for fixed \(t\) and left Haar invariance.

In the last integral substitute \(u=g_j h g_j^{-1}\); the measure factor is \(\delta(g_j)\), and \(\Delta_H(u)=\Delta_H(h)\). In particular \(K_i(j,j)\le\delta(g_j) A\). Positivity bounds each nonnegative \(K_i(k,j)\) by \(\sqrt{\delta(g_k)\delta(g_j)}A\). On the other hand, the integral tends, as an extended real limit, to
\(\delta(g_j)\int_H f(g_k^{-1}g_j h)\Delta_H(h)^{-1/2}\,dh\), by the bound \(\psi_i\le1\), uniform convergence on compacts and inner regularity of the weighted Haar integral. This proves finiteness on every coset by taking \(g_k=e\). The normalized matrices \(\delta(g_k)^{-1/2}K_i(k,j)\delta(g_j)^{-1/2}\) converge to the matrices \([P((g_k^{-1}g_j)H)]\). This proves positive definiteness and the bound by \(A\).

The pullback of \(P\) is lower semicontinuous by truncating its integral to compact sets, and the same is true on the quotient. Positive definiteness and \(P\ge0\) imply \(P\le P(H)=A\), hence lower semicontinuity at the identity yields continuity there. The usual positive definite GNS inequality \(|P(x)-P(y)|^2\le2A(A-\Re P(x^{-1}y))\) gives uniform continuity (on the left uniformity, and also on the right uniformity by Hermitian symmetry).

## 2. Sharpness for every nonamenable subgroup

Write \(\lambda\) for the left regular representation of \(H\). By the standard Kesten characterization, in the form [Elkiær, arXiv:2411.07710, Corollary 5.5](https://arxiv.org/pdf/2411.07710#page=14), choose a nonnegative norm-one \(L^1\) density whose \(\lambda\) norm is strictly less than 1. Approximate it by a nonnegative norm-one compactly supported continuous \(b\) still with \(\|\lambda(b)\|<1\) and set \(p=b^**b\), where convolution involution is \(b^*(h)=\Delta_H(h)^{-1}\overline{b(h^{-1})}\). This is a nonnegative compactly supported probability density with \(0<r=\|\lambda(p)\|<1\), and \(\lambda(p)\ge0\).

Take any nonnegative \(q\in C_c(H)\) with \(\int q=1\); put \(k_0=q*q^*\) and \(k_n=q*p^{*n}*q^*\) for \(n\ge1\). These are nonnegative continuous compactly supported functions with integral 1, and
\[
 \lambda(k_0\pm r^{-n}k_n)
   =\lambda(q)(I\pm r^{-n}\lambda(p)^n)\lambda(q)^*\ge0. \tag{3}
\]
For clarity about nonunimodular groups: if \(k\in C_c(H)\) and \(\lambda(k)\ge0\), then \(h\mapsto\Delta_H(h)^{1/2}k(h)\) is positive definite. Indeed the kernel of \(\lambda(k)\) at \(x,z\) with respect to left Haar measure is \(k(xz^{-1})\Delta_H(z)^{-1}\), which equals
\(\Delta_H(x)^{-1/2}\Delta_H(z)^{-1/2}F(xz^{-1})\) for \(F=\Delta_H^{1/2}k\). Testing with finite linear combinations of small normalized continuous nonnegative bumps around prescribed \(x_j\), multiplied by \(\Delta_H^{1/2}\), shows by continuity that \([F(x_kx_j^{-1})]\) is positive semidefinite. Inverting the prescribed points gives positive definiteness. Here the Haar factor in the kernel follows from the standard inversion formula \(d(z^{-1})=\Delta_H(z)^{-1}dz\).

For each \(n\ge1\), define \(f_n(h,0)=\Delta_H(h)^{1/2}k_0(h)\) and \(f_n(h,1)=\Delta_H(h)^{1/2}r^{-n}k_n(h)\). Equation (3) and the preceding kernel fact show that the sum and difference of the two fibers are positive definite on \(H\), hence \(f_n\) is positive definite on \(H\times C_2\) by the decomposition into the two characters of \(C_2\). It is also nonnegative. Its weighted coset integral in (1) equals 1 on the identity and \(r^{-n}>1\) on the other element; the conjugation modulus of both quotient representatives \((e,0),(e,1)\) is 1. Thus even compactly supported \(f_n\) shows failure of positivity after averaging. 

All \(f_n\) are uniformly bounded by their common value \(f_n(e,0)=k_0(e)\), by positive definiteness. The series \(f=\sum_{n\ge1} r^{n/2}f_n\) converges uniformly and gives a continuous nonnegative positive definite function. Its two weighted coset integrals, by monotone convergence, are \(\sum_{n\ge1}r^{n/2}<\infty\) and \(\sum_{n\ge1}r^{-n/2}=\infty\), respectively. This establishes the precise failure beyond amenability.
