# Entire Dirichlet data of finite order on nonhyperbolic quadrics: a harmonic solution of no larger order

*AI-generated research draft. It has not been peer reviewed.*

**Source.** J. M. Aldaz, H. Render, *The Dirichlet problem with entire data for non-hyperbolic quadratic hypersurfaces*, [arXiv:2404.16735](https://arxiv.org/abs/2404.16735) (v2, 4 January 2026).

- Theorem 2: "Let \(d\ge2\), and let \(q\) be a nonhyperbolic quadratic polynomial. If \(f\) is an entire function of order \(\rho<1-\beta/2\), then there is a harmonic entire function of order bounded by \(\rho\), which coincides with \(f\) on \(\{q=0\}\)." Here \(q=\sum a_j^2x_j^2+\sum b_jx_j+c\), some \(a_j\ne0\), and \(\beta=1\) if the linear part is nonzero, \(\beta=0\) otherwise.
- The question: "The question whether a version of Theorem 2 holds without any assumptions on the order of \(f\), is both open and interesting."

The companion text [`../aldazrender/PROOF.md`](../aldazrender/PROOF.md) (cited as **[AR+]**; an AI-generated draft of this project, not peer reviewed) gives an entire harmonic solution for every entire \(f\), but says nothing about its order. Here the conclusion "of order bounded by \(\rho\)" is added.

**Verdict: SOLVED (affirmative), subject to refereeing. It depends on [AR+].**

> **Theorem.** Let \(d\ge2\), let \(q\) be a nonhyperbolic quadratic polynomial and \(f\) an entire function on \(\mathbb C^d\) of order \(\rho\in[0,\infty)\). There are entire functions \(h,g\) of order at most \(\rho\) with \(f=qg+h\) and \(\Delta h=0\). In particular \(h\) is an entire harmonic function of order at most \(\rho\) and \(h=f\) on \(\{q=0\}\).

With [AR+] for \(\rho=\infty\), Theorem 2 of the source holds with no hypothesis on the order.

**Not claimed.** Nothing on the type of \(h\). Nothing on uniqueness or on other solutions. The map \(f\mapsto h\) constructed here depends on \(\rho\).

**What is used from elsewhere.** (i) Theorem 2 of the source, for \(\rho<1-\beta/2\), and its Theorem 3 in case C. (ii) From [AR+]: Lemma 1 (coordinates), Lemma 2 (separation), Lemma 3 (form inequalities), the existence parts of Proposition 4, Lemma 5 and Propositions 6, 6′, and Lemma 8 (moments). The quantitative estimates are redone here with explicit dependence on the radius. Already known: ellipsoids, with order and type (Armitage), and existence without order control for slabs (Khavinson–Lundberg–Render).

**Idea.** The solution in [AR+] is a contour integral in a spectral parameter \(\lambda\) with convergence factor \(e^{\lambda/K}\). Two changes give the order. First, for each radius \(A\) the contour is moved to \(|\lambda|\approx K^2/A\) (paraboloid) or \(K^2/A^2\) (cylinder), which gives the correct power of \(A\). Secondly, the factor \(e^{\lambda/K}\) itself can cause growth of order 1 (resp. 2). It is replaced by \(\exp((\sigma\lambda)^s)\) with \(s\) odd, which allows order at most \(\frac{s}{2s-1}\) (resp. \(\frac{2s}{2s-1}\)), and then by products of such factors with \(s\to\infty\).

---

## 0. Reductions

A rigid motion does not change the order of an entire function. So \(q\) may be taken in one of the normal forms of [AR+, §0].

- **Case A**: (parabola or elliptic paraboloid) \(\times\,\mathbb R^l\), \(l\ge0\). Put \(\rho_c=\frac12\).
- **Case B**: \(q=\sum_{j\le p}X_j^2/A_j-1\) up to a factor, \(d=p+l\). Put \(\rho_c=1\).
- **Case C**: \(q=\sum_{j\le m}a_j^2x_j^2\). **Case D**: \(q=\sum_{j\le m}a_j^2x_j^2+\gamma\), \(\gamma>0\).

**Order on \(\mathbb R^d\) and \(\mathbb C^d\).** If \(h=\sum P_N\) is the homogeneous expansion of a harmonic function on \(\mathbb R^d\), then \(\sup_{S^{d-1}}|P_N|\le C(N+1)^{d}\varrho^{-N}\sup_{|x|\le\varrho}|h|\), and by polarisation \(|P_N(z)|\le(e\sqrt2|z|)^N\sup_{S^{d-1}}|P_N|\) for \(z\in\mathbb C^d\). With \(\varrho=8A\), \(\sup_{|z|\le A}|h|\le C\sup_{x\in\mathbb R^d,|x|\le8A}|h|\). So the order of \(h\) may be computed on \(\mathbb R^d\).

**The quotient.** In cases A, B, if \(h=f\) on \(\{q=0\}\), then \(g=(f-h)/q\) is entire by [AR+, §0]. It has order \(\le\rho\) if \(f\) and \(h\) do: \(u\mapsto q(z+ue_1)\) is a quadratic polynomial with leading coefficient \(a_1^2>0\). Its two roots each have modulus within distance \(<\frac12\) of at most one of \(1,2,3\). So on one of the circles \(|u|=1,2,3\) we have \(|q|\ge a_1^2/4\), and the maximum principle gives \(|g(z)|\le4a_1^{-2}\sup_{|u|\le3}|(f-h)(z+ue_1)|\).

**Case C.** By [AR+, §8.C], \(f_N=Qg_{N-2}+h_N\) for the homogeneous parts, with \(\|g_{N-2}\|\le C(N+2d)^2\|f_N\|\) in \(L^2(S^{d-1})\) (Theorem 3 of the source). The loss is polynomial in \(N\), and the order is determined by \(\limsup N\log N/(-\log\|f_N\|)\). So \(g\) and \(h\) have order at most \(\rho\).

**Case D.** As in [AR+, §8.D], the substitution \(x\mapsto ix\) reduces it to case B and preserves orders.

**Small order.** In cases A and B, \(\rho<\rho_c\) is Theorem 2 of the source. **From now on we are in case A or B and \(\rho_c\le\rho<\infty\).**

## 1. Growth of the separated solutions, case A

We use the notation of [AR+, §§1–4]: wall \(2z=\sum x_i^2/A_i-r_0^2\), \(r_0^2=\min A_i\), \(\delta_i=A_i-r_0^2\), \(d_i=r^2+\delta_i\), \(b_i=r^2/d_i\), \(W\), \(V=\sum b_i\omega_i^2\in(0,1]\), \(\mathcal X\), \(B=-\sum_{i<j}\frac{r^2}{d_id_j}L_{ij}^2\), \(\Psi(r,y)=(A(r)y,(|y|^2-r^2)/2)\); \(\mathcal H_n\) harmonics on \(S=S^{p-1}\); \(\varphi_n(s;\lambda,\zeta)\); \(c_0=c_1=1\), \(c_{n+2}=-c_n\frac{\lambda-i\zeta(2n+p)}{(2n+p)(2n+p+2)}\). For \(Y\in\mathcal H_n\), \(\|Y\|_{L^2(S)}=1\),
\[
 H(\Psi(r,y))=\sum_kc_k\varphi_k(|y|^2)\,u_k(r)(y),\qquad H(\Psi(r_0,y))=c_n\varphi_n(|y|^2)Y(y),\quad (\Delta_{x,z}+\zeta^2)H=0, \tag{1.1}
\]
where \(u=\sum u_k\), \(u(r_0)=Y\), solves for \(r>0\) the mode system
\[
 u_k''=-\tfrac{W'}{W}u_k'+Bu_k+\lambda\Pi_k(Vu)-2i\zeta\Pi_k(\mathcal Xu)-\zeta^2r^2u_k , \tag{1.2}
\]
coupling \(k\) only to \(k\pm2\), and is the energy solution on \((0,r_0)\).

**Admissible parameters.** Fix \(\theta\in(0,\pi/3]\). \((\lambda,\zeta)\) is \(\theta\)-admissible if \(\lambda\ne0\), \(|\arg\lambda|\le\pi-\theta\), \(|\lambda|\ge C_0(\theta)|\zeta|^2\). [AR+] uses \(\theta=\pi/3\). For general \(\theta\) the only change is \(|E+\lambda\mathcal V|\ge c_\theta(E+|\lambda|\mathcal V)\) in the coercivity step, with \(C_0\ge1\) depending on \(\theta\). Constants \(C\) below may depend on \(\theta\), the quadric and \(l\), and on nothing else unless said.

**Holomorphy.** The form \(a\) of [AR+, §3] is a polynomial in \((\lambda,\zeta)\) and coercive, so the Lax–Milgram solution is holomorphic in \((\lambda,\zeta)\) in the interior of the admissible set. So are the truncated solutions of [AR+, Lemma 5], and \(u\) and \(H\) are locally uniform limits. Hence \(H\) is holomorphic in \((\lambda,\zeta)\) there. \(H/c_n\) is holomorphic where in addition \(|\lambda|>|\zeta|(2n+p)\).

For \(T\ge\max(2,r_0)\) put
\[ N_c=T\sqrt{|\lambda|}+T^2|\zeta| . \]

**Lemma 1 (inside the wall).** There is \(C\) such that with \(N=n+5+\lceil CN_c\rceil\)
\[ \sum_k(8T)^{2(k-N)^+}\int_0^{r_0}W\bigl(\|u_k'\|^2+\langle Bu_k,u_k\rangle+\|u_k\|^2\bigr)dr\le C(1+n^2+|\lambda|). \]

*Proof.* Repeat the weight argument of [AR+, Prop. 4] with \(e^S=8T\). Let \(w=u-\chi Y\), \(Q=Q_k=\exp(S\min((k-N)^+,J))\) on \(\mathcal H_k\), \(\tilde w=Qw\). Then \(a(w,Q^2w)=a(\tilde w,\tilde w)+R\). The terms of \(R\) couple \(k,k'\ge N-1\), \(|k-k'|=2\), through \(V\) and \(\mathcal X\), with a factor at most \(e^{2S}+1\). By Lemma 3 of [AR+] (in particular \(\langle Bf,f\rangle\ge ck^2\langle Vf,f\rangle\) on \(\mathcal H_k\)),
\[ |R|\le Ce^{2S}\Bigl(\frac{|\lambda|}{N^2}+\frac{|\zeta|}{N}\Bigr)E(\tilde w)\le C'\Bigl(\frac{T^2|\lambda|}{N^2}+\frac{T^2|\zeta|}{N}\Bigr)E(\tilde w), \]
which is a small multiple of \(E(\tilde w)\) if \(N\ge CN_c\) with \(C\) large. For \(p=1\), \(R=0\). Since \(Q=1\) in degrees \(\le n+2\), \(|a(w,Q^2w)|=|a(\chi Y,\tilde w)|\le C(1+n^2+|\lambda|)^{1/2}(E+|\lambda|\mathcal V)(\tilde w)^{1/2}\) (note \(|\zeta|^2\le|\lambda|\)). So \(E(\tilde w)\le C(1+n^2+|\lambda|)\) uniformly in \(J\). Let \(J\to\infty\), use \(\int W\|\tilde w\|^2\le r_0^2\int W\|\tilde w_r\|^2\), and add \(\chi Y\). \(\square\)

**Lemma 2 (outside the wall).** For \(r_0\le r\le T\) and all \(k\): \(\ \|u_k(r)\|\le 4^{-k}\,C^{n+1}\,T^{n}\,T^{C(1+N_c)}\).

*Proof.* Let \(\kappa_k=\max(k,N)+p\), \(e_k=\|u_k'\|^2+\kappa_k^2r^{-2}\|u_k\|^2\), \(\Omega_k(r)=(4T/r)^{2\max(k,N)}\), \(\Sigma(r)=\sum_k\Omega_ke_k\).

*Initial value.* On \(I=[r_0/2,r_0]\), (1.2) bounds \(\|u_k''\|_{L^2(I)}\) by \(C((k+1)^2+|\lambda|+|\zeta|(k+1)+|\zeta|^2)\) times the \(L^2(I)\) norms of \(u_{k'},u_{k'}'\), \(|k'-k|\le2\). So Lemma 1 gives bounds for \(u_k,u_k'\) at \(r_0\). Passing from \(k\) to \(k'\) costs a fixed power of \(T\) in the weight. The powers of \(k\) are absorbed by \((4/8)^{2(k-N)^+}\) and by powers of \(N\). Hence \(\Sigma(r_0)\le(CT)^{2N+C}(1+n+|\lambda|)^C\).

*Growth.* Since \(r^2/(d_id_j)\le r^{-2}\), \(0\le B\le k(k+p-2)r^{-2}\le\kappa_k^2r^{-2}\) on \(\mathcal H_k\), and \(W'\ge0\). So
\[ e_k'\le4\kappa_k^2r^{-2}\|u_k\|\|u_k'\|+2\|u_k'\|\|g_k\|\le\frac{2\kappa_k}re_k+2\|u_k'\|\|g_k\|, \]
with \(g_k\) the sum of the last three terms of (1.2). As \(\Omega_k'=-\frac{2\max(k,N)}r\Omega_k\), the first term and \(\Omega_k'e_k\) together leave \(\frac{2p}r\Omega_ke_k\). For the source: \(\|u_{k'}\|\le\frac r{\kappa_{k'}}e_{k'}^{1/2}\); \(0\le V\le1\); and \(\|\Pi_k\mathcal Xu_{k'}\|\le Cr^{-2}(k'+1)\|u_{k'}\|\), because \(\mathcal X\) involves only the differences \(b_i-b_j=O(r^{-2})\) (for its zero order part use \(\sum_i(1-p\omega_i^2)=0\)). Also \((\Omega_k/\Omega_{k'})^{1/2}\le(4T/r)^2\) for \(|k-k'|\le2\). Therefore
\[
 \Omega_k\|u_k'\|\|g_k\|\le C\sum_{|k'-k|\le2}\Bigl[\frac{|\lambda|r}{N}\frac{T^2}{r^2}+\frac{|\zeta|}{r}\frac{T^2}{r^2}+\frac{|\zeta|^2r^3}{N}\Bigr](\Omega_ke_k)^{1/2}(\Omega_{k'}e_{k'})^{1/2}.
\]
Because \(N\ge N_c\ge\max(T\sqrt{|\lambda|},T^2|\zeta|)\) and \(r_0\le r\le T\), the bracket is at most \(CN_c/r\). So \(\Sigma'\le\frac{C(1+N_c)}r\Sigma\) and \(\Sigma(r)\le CT^{C(1+N_c)}\Sigma(r_0)\). (The computation is done for the truncated systems of [AR+, Lemma 5], for which \(\Sigma\) is a finite sum, uniformly in the truncation.) Finally \(\|u_k\|\le r\Omega_k^{-1/2}\Sigma^{1/2}\), \(\Omega_k^{-1/2}\le4^{-k}\), \(N\le n+6+CN_c\), and \((1+n+|\lambda|)^C\le C^{n+1}T^{C(1+N_c)}\). \(\square\)

**Proposition 3.** Let \(A\ge1\), \(T^2=\max(2(A+1),4,r_0^2)\), and let \((\lambda,\zeta)\) be \(\theta\)-admissible with \(|\zeta|(2n+p)\le\frac12|\lambda|\). Then
\[
 \sup_{|(x,z)|\le A}\Bigl|\frac{H(x,z)}{c_n}\Bigr|\le C^{n+1}\,T^{n}\,\Bigl(T^n+\max_{k<n}T^k\Bigl|\frac{c_k}{c_n}\Bigr|\Bigr)\,T^{C(1+N_c)} .
\]
*Proof.* If \(|(x,z)|\le A+1\) then \(|y|,r\le T\) ([AR+, Lemma 1]).

*Size of \(\varphi_k\).* \(\vartheta(w)=\varphi_k(w^2)\) satisfies \(\vartheta''+\frac{2k+p-1}w\vartheta'+(\lambda+\zeta^2w^2)\vartheta=0\), \(\vartheta(0)=1,\vartheta'(0)=0\). With \(m(w)=\sqrt{|\lambda|}+|\zeta|w\) and \(e=|\vartheta'|^2+m^2|\vartheta|^2\), \(e'\le(2m+2m'/m)e\). So \(|\vartheta(w)|\le\exp\int_0^wm\), and \(|\varphi_k(|y|^2)|\le e^{N_c}\) for \(|y|\le T\).

*Size of \(c_k\), \(k\ge n\), \(k-n=2I\).* With \(m_i=2(n+2i)+p\ge4i+1\),
\[ T^{k-n}\Bigl|\frac{c_k}{c_n}\Bigr|\le\prod_{i<I}\frac{(|\lambda|+|\zeta|m_i)T^2}{m_i(m_i+2)}\le\prod_{i<I}\Bigl(1+\frac{N_c}{m_i}\Bigr)^2\le(1+N_c)^2\binom{I+\lceil N_c\rceil}{I}^2\le2^ke^{C(1+N_c)} . \]
As \(|U(y)|\le(\dim\mathcal H_k)^{1/2}|y|^k\|U\|\) for \(U\in\mathcal H_k\), the series (1.1) divided by \(c_n\) is, for \(r_0\le r\le T\), at most
\(\bigl(T^n+\max_{k<n}T^k|c_k/c_n|\bigr)e^{C(1+N_c)}\sum_k(1+k)^{C}2^k\|u_k(r)\|\), and Lemma 2 gives the claim there. For \(r\le r_0\) the same estimate with Lemma 1 and Cauchy–Schwarz bounds \(\int_0^{r_0}W\int_{|y|\le T}|h/c_n|^2dy\,dr\) by the square of the right side. The volume density is at most \(CT^CW\) there. Finally \(H(x,z)e^{\zeta\tau}\) is harmonic, so \(|H|\) at a point of \(\{|(x,z)|\le A\}\) is at most \(Ce^{2|\zeta|}\) times its \(L^2\) norm over the concentric unit ball. \(\square\)

## 2. Growth of the separated solutions, case B

Notation of [AR+, §7]: \(X=A(r)\omega\in\mathbb R^p\), wall \(r=r_0\), \(U^\lambda=U^\lambda_Y\) with \((\Delta-\lambda)U^\lambda=0\), \(U^\lambda(A(r)\omega)=\sum u_k(r)(\omega)\), \(U^\lambda(A(r_0)\omega)=Y(\omega)\). The \(u_k\) solve (1.2) with \(\zeta=0\).

**Proposition 3′.** Let \(A\ge1\), \(T=\max(A+1,2,r_0)\), \(\lambda\ne0\), \(|\arg\lambda|\le\pi-\theta\), \(N_c=T\sqrt{|\lambda|}\). Then \(\sup_{|X|\le A}|U^\lambda_Y(X)|\le C^{n+1}T^nT^{C(1+N_c)}\), and \(U^\lambda_Y\) is holomorphic in \(\lambda\) for \(\lambda\neq0\), \(|\arg\lambda|<\pi\).

*Proof.* Lemmas 1 and 2 hold with \(\zeta=0\) and the same proof. If \(|X|\le A+1\) then \(r\le T\). Sum \(|u_k(r)(\omega)|\le C(1+k)^C\|u_k(r)\|\) for \(r\ge r_0\). For \(r\le r_0\) use Lemma 1 and the mean value property of \(U^\lambda(X)e^{i\sqrt\lambda\tau}\), at the cost of a factor \(Ce^{2\sqrt{|\lambda|}}\). \(\square\)

## 3. Coefficient extraction with general convergence factors

Let \(s_1<s_2<\dots<s_m\) be odd positive integers and \(\sigma_1,\dots,\sigma_m>0\). Put
\[
 \mathsf E(\lambda)=\exp\Bigl(\sum_{i\le m}(\sigma_i\lambda)^{s_i}\Bigr),\qquad \mathsf T_j=\text{Taylor polynomial of degree }j\text{ at }0\text{ of }1/\mathsf E .
\]
Let \(0<\theta\le\pi/(3s_m)\), and let \(\Gamma=\Gamma_{\theta,\Lambda}\) come from infinity along \(\arg\lambda=-(\pi-\theta)\) to \(|\lambda|=\Lambda\), follow the arc \(|\arg\lambda|\le\pi-\theta\), and return to infinity along \(\arg\lambda=\pi-\theta\). Put \(\mathsf L_jF=\frac1{2\pi i}\int_\Gamma F(\lambda)\mathsf E(\lambda)\mathsf T_j(\lambda)\lambda^{-j-1}d\lambda\).

**Lemma 4.** (a) For \(\pi-\theta\le|\arg\lambda|\le\pi\): \(\operatorname{Re}(\sigma_i\lambda)^{s_i}\le-\frac12(\sigma_i|\lambda|)^{s_i}\) for all \(i\le m\).
(b) If \(F=\sum F_j\lambda^j\) is entire with \(|F|\le Ce^{C|\lambda|^{1/2}}\), then \(\mathsf L_jF=F_j\).
(c) For \(|\lambda|\ge\Lambda\): \(|\mathsf T_j(\lambda)\lambda^{-j-1}|\le\Lambda^{-j-1}e^{P}\), \(P=\sum_i(\sigma_i\Lambda)^{s_i}\). On the arc \(|\mathsf E|\le e^P\).

*Proof.* (a) \(\lambda=-|\lambda|e^{i\psi}\) with \(|\psi|\le\theta\), so \((\sigma_i\lambda)^{s_i}=-(\sigma_i|\lambda|)^{s_i}e^{is_i\psi}\) as \(s_i\) is odd, and \(|s_i\psi|\le\pi/3\). (b) By (a) and \(s_i\ge1\) the contour can be closed through the negative axis. \(\mathsf E\mathsf T_j=1+O(\lambda^{j+1})\) at \(0\). (c) The Taylor coefficients of \(1/\mathsf E\) are bounded in modulus by those of \(\exp(\sum(\sigma_i\lambda)^{s_i})\), and \(|\lambda|^{\nu-j-1}\le\Lambda^{\nu-j-1}\) for \(\nu\le j\). \(\square\)

**The basic solutions.** Let \(Y\in\mathcal H_n\), \(\|Y\|=1\), \(v\in\mathbb R^l\) a unit vector, \(\kappa\ge0\) (\(\kappa=0\) if \(l=0\)).

*Case A.* Let \(k\ge0\), \(D=n+k+\kappa\), \(K=2D+p+1\). With the moments \(\mathsf m_e\) of [AR+, Lemma 8], \(|\mathsf m_e|\le8^{k+2e}K^{2k+2e+\kappa}\), put
\[
 G=\sum_{0\le e\le\kappa/2}\mathsf m_e\frac1{2\pi i}\oint_{|\zeta|=R}\frac{d\zeta}{\zeta^{\kappa-2e+1}}\,\mathsf L_{k+2e}\Bigl[\frac{H^{\lambda,\zeta}_Y(x,z)}{c_n(\lambda,\zeta)}\Bigr]e^{\zeta v\cdot t},\qquad \Lambda>C_0(\theta)R^2,\ \Lambda\ge2R(2n+p). \tag{3.1}
\]
*Case B.* Let \(D=n+\kappa\), \(K=2D+p+1\), \(\kappa=2j+\epsilon\), \(\epsilon\in\{0,1\}\), \(\mathsf S_\epsilon(\lambda,\tau)=\sum_i\frac{(-\lambda)^i\tau^{2i+\epsilon}}{(2i+\epsilon)!}\) and
\[ G(X,t)=(-1)^j\kappa!\;\mathsf L_j\bigl[U^\lambda_Y(X)\,\mathsf S_\epsilon(\lambda,v\cdot t)\bigr]. \tag{3.2} \]

**Lemma 5.** \(G\) is harmonic on \(\mathbb R^d\). On the wall \(G=Y(y)|y|^{2k}(v\cdot t)^\kappa\) in case A, \(G=Y(\omega)(v\cdot t)^\kappa\) in case B. \(G\) does not depend on the choice of \(\theta\in(0,\pi/(3s_m)]\), nor on \(\Lambda,R\) subject to the stated conditions.

*Proof.* The first two statements are proved as in [AR+, Prop. 9 and §7], with Lemma 4(b) in place of Lemma 7 there. For fixed \((x,z,t)\) the integrand is holomorphic in the open set given by the conditions, it grows at most like \(e^{C\sqrt{|\lambda|}}\) apart from \(\mathsf E\) (Propositions 3, 3′), and \(\mathsf E\) decays by Lemma 4(a) between two admissible rays. So \(\theta\), and \(\Lambda\) for fixed \(R\), can be changed. For fixed \(\Lambda\) the radius \(R\) can be decreased. These moves connect any two admissible pairs \((\Lambda,R)\). \(\square\)

So the contour may be chosen **depending on the point** at which \(G\) is estimated.

**Proposition 6.** Let \(A\ge1\), \(T\) as in Proposition 3 or 3′ (so \(T^2\le CA^{2\rho_c}\)), \(L=\log(2+T)\). Let \(1\le i\le m\) and \(0<\eta\le c\), \(c\) small depending on \(\theta\). With \(\Lambda=\eta K^2/T^2\) and \(P=\sum_{i'\le m}(\sigma_{i'}\Lambda)^{s_{i'}}\),
\[
 \sup_{|\cdot|\le A}|G|\le C^{D+1}(KT/\eta)^{C}\bigl(1+\tfrac1{\sigma_i}\bigr)\Bigl(\frac{T^2}\eta\Bigr)^{D/(2\rho_c)}\exp\Bigl(2P+CL\sqrt\eta K+C\Bigl(\frac{L^2T^2}{\sigma_i}\Bigr)^{\frac{s_i}{2s_i-1}}\Bigr).
\]
*\(C\) depends on \(\theta\) and \(s_i\) but not on the \(\sigma\)'s.*

*Proof.* *Case A.* Take \(R=\eta K/(4T^2)\). Since \(2n+p\le K\), \(2R(2n+p)\le\Lambda/2\), and \(C_0R^2<\Lambda\) for \(\eta\le1/C_0\). For \(\lambda\in\Gamma\), \(|\zeta|=R\) and \(k'<n\), each factor of \(c_{k'}/c_n\) is at most \(\frac{2K^2}{|\lambda|}\le\frac{2T^2}\eta\), so \(T^{k'}|c_{k'}/c_n|\le T^n(2/\eta)^{n/2}\). Since \(T^2R=\eta K/4\), Proposition 3 gives
\[ |H/c_n|\le C^{n+1}T^{2n}\eta^{-n/2}\exp\bigl(CL(1+T\sqrt{|\lambda|}+\eta K)\bigr). \]
Also \(|e^{\zeta v\cdot t}|\le e^{RA}\le e^K\le C^{D+1}\). On the arc \(T\sqrt{|\lambda|}=\sqrt\eta K\) and \(|\mathsf E|\le e^P\). On the rays \(|\mathsf E|\le e^{-\frac12(\sigma_i|\lambda|)^{s_i}}\) and, by Young's inequality,
\[ CLT\sqrt{|\lambda|}\le\tfrac14(\sigma_i|\lambda|)^{s_i}+C'\Bigl(\frac{LT}{\sqrt{\sigma_i}}\Bigr)^{\frac{2s_i}{2s_i-1}},\qquad \int_0^\infty e^{-\frac14(\sigma_i\mu)^{s_i}}d\mu\le\frac C{\sigma_i}. \]
With Lemma 4(c) the \(e\)-th term is at most the exponential factor in the claim times
\[ C^{D+1}(KT/\eta)^C(1+\sigma_i^{-1})\;K^{2k+2e+\kappa}\Bigl(\frac{4T^2}{\eta K}\Bigr)^{\kappa-2e}\Bigl(\frac{T^2}{\eta K^2}\Bigr)^{k+2e}T^{2n}\eta^{-n/2}. \]
The powers of \(K\) cancel: \(2k+2e+\kappa-(\kappa-2e)-2(k+2e)=0\). What remains is at most \(4^{\kappa}T^{2(k+\kappa+n)}\eta^{-(k+\kappa)-n/2}\le4^D(T^2/\eta)^D\), and \(\rho_c=\frac12\).

*Case B.* \(|\mathsf S_\epsilon|\le(1+T)e^{T\sqrt{|\lambda|}}\) and Proposition 3′ give the same exponential factors. The prefactor is \(\kappa!\Lambda^{-j}T^n\le K\,K^{2j}\bigl(\frac{T^2}{\eta K^2}\bigr)^jT^n\le K(T^2/\eta)^{D/2}\), and \(\rho_c=1\). \(\square\)

## 4. The data

**Lemma 7.** Let \(f\) be entire of order \(\rho\). On the wall
\[ f=\sum_\iota b_\iota\,\mathcal Y_\iota,\qquad \mathcal Y_\iota=Y_{n,\nu}(y)|y|^{2k}t^\alpha\ (\text{case A}),\quad \mathcal Y_\iota=Y_{n,\nu}(\omega)t^\alpha\ (\text{case B}), \]
\((Y_{n,\nu})_\nu\) an orthonormal basis of \(\mathcal H_n\). Let \(D(\iota)=n+k+|\alpha|\) (A), \(D(\iota)=n+|\alpha|\) (B). For every \(\rho'>\rho\) there is \(C\) with \(|b_\iota|\le C(D+1)^{-D/\rho'}\). The number of \(\iota\) with \(D(\iota)=D\) is at most \(C(1+D)^C\).

*Proof.* *Case A.* The wall is \(x=A(r_0)y\), \(z=(|y|^2-r_0^2)/2\). The function \(F(y,s,t)=f(A(r_0)y,(s-r_0^2)/2,t)\) is entire of order \(\le\rho\), so its Taylor coefficients satisfy \(|F_{\beta,i,\alpha}|\le C(m+1)^{-m/\rho''}\), \(m=|\beta|+i+|\alpha|\), \(\rho<\rho''<\rho'\). Put \(s=|y|^2\) and \(y^\beta=\sum_\mu|y|^{2\mu}h_{\beta,\mu}\), \(h_{\beta,\mu}\in\mathcal H_{|\beta|-2\mu}\), \(\|h_{\beta,\mu}\|_{L^2(S)}\le1\). The coefficient of \(Y_{n,\nu}|y|^{2k}t^\alpha\) collects \(|\beta|=n+2\mu\), \(i=k-\mu\), \(0\le\mu\le k\), for which \(m=D+\mu\ge D\). There are polynomially many \(\beta\) for each \(\mu\). *Case B.* The same with \(F(y,t)=f(A(r_0)y,t)\) restricted to \(|y|=1\): only \(|\beta|\ge n\) contributes to degree \(n\), so \(m\ge D\). \(\square\)

By polarisation \(t^\alpha\) is a combination of powers \((v\cdot t)^{|\alpha|}\), \(|v|=1\), with total coefficient \(\le e^{|\alpha|}\). Let \(G_\iota\) be the corresponding combination of functions (3.1) or (3.2). Its trace is \(\mathcal Y_\iota\), and Proposition 6 holds for \(G_\iota\) with another \(C\).

## 5. Choice of parameters and conclusion

Choose \(\rho_0>\rho_1>\rho_2>\cdots\to\rho\) (so all \(\rho_i>\rho\ge\rho_c\)), and
\[
 a_i\in\Bigl(2-\frac{2\rho_c}{\rho_{i+1}},\ 2-\frac{2\rho_c}{\rho_i}\Bigr),\qquad s_1<s_2<\cdots\text{ odd with}\quad \gamma_i:=\Bigl(\frac{2\rho_c}{\rho_i}+a_i\Bigr)\frac{s_i}{2s_i-1}<1. \tag{5.1}
\]
Then \(a_i>0\), \(a_i\) is strictly decreasing, and \(s_i\) exists because \(\frac{2\rho_c}{\rho_i}+a_i<2\). Let \(\varepsilon_i\in(0,1]\), to be chosen successively, and for an index with \(D(\iota)=D\), \(K=2D+p+1\), take
\[ \sigma_i=\varepsilon_iK^{-a_i}. \]
Let \(G^{(m)}_\iota\) be the function \(G_\iota\) built with the factors \(i=1,\dots,m\), and \(h^{(m)}=\sum_\iota b_\iota G^{(m)}_\iota\). For a function \(g\) on \(\mathbb R^d\) let
\[ \|g\|_{(m)}=\sup_{A\ge1}e^{-A^{\rho_{m-1}}}\sup_{|x|\le A}|g(x)| . \]

**Lemma 8.** Let \(m\ge1\) and fix \(\varepsilon_1,\dots,\varepsilon_m\).
(a) \(\sum_\iota|b_\iota|\,\|G^{(m)}_\iota\|_{(m)}<\infty\).
(b) \(\sum_\iota|b_\iota|\,\|G^{(m+1)}_\iota\|_{(m)}\) converges uniformly for \(\varepsilon_{m+1}\in(0,1]\).
(c) \(\|h^{(m+1)}-h^{(m)}\|_{(m)}\to0\) as \(\varepsilon_{m+1}\to0\).

*Proof.* Use \(\theta=\theta_{m+1}=\pi/(3s_{m+1})\) for both \(G^{(m)}\) and \(G^{(m+1)}\) (Lemma 5). In Proposition 6 use the decay of the factor \(i=m\) in both cases, and
\[ \eta=\min\bigl(c\,L^{-2},\ T^2K^{a_{m+1}-2}\bigr). \]
Then \(\sigma_{i'}\Lambda\le K^{-a_{i'}}K^{a_{m+1}}\le1\) for all \(i'\le m+1\), so \(P\le m+1\), and \(L\sqrt\eta K\le CK\). Constants below may depend on \(m,\varepsilon_1,\dots,\varepsilon_m\) and the exponents, but not on \(\varepsilon_{m+1}\), \(A\), \(\iota\). Note \(D+1\le K\le C(D+1)\). Proposition 6 gives
\[
 \sup_{|x|\le A}|G_\iota|\le C^{D+1}(KT/\eta)^C\Bigl(\frac{T^2}\eta\Bigr)^{D/(2\rho_c)}\exp\Bigl(C\bigl(L^2T^2K^{a_m}\bigr)^{\frac{s_m}{2s_m-1}}\Bigr). \tag{5.2}
\]
*Region \(D\ge A^{\rho_m}\).* Here \(T^2\le CA^{2\rho_c}\le CK^{2\rho_c/\rho_m}\). By (5.1) the last exponent is at most \(C(1+\log K)^{2}K^{\gamma_m}\le C+K\). Next
\[
 \Bigl(\frac{T^2}\eta\Bigr)^{D/(2\rho_c)}\le\max\Bigl(\bigl(CL^2K^{2\rho_c/\rho_m}\bigr)^{D/(2\rho_c)},\ K^{(2-a_{m+1})D/(2\rho_c)}\Bigr)\le C^{D+1}(1+\log K)^{CD}K^{D/\rho_{m+2}},
\]
since \(2-a_{m+1}<2\rho_c/\rho_{m+2}\) and \(\rho_{m+2}<\rho_m\). By Lemma 7 with \(\rho'=\rho_{m+3}<\rho_{m+2}\), \(|b_\iota|\sup_{|x|\le A}|G_\iota|\le C2^{-D}\).

*Region \(D\le A^{\rho_m}\).* Here \(K\le CA^{\rho_m}\) and \(\eta^{-1}\le C(L^2+K^2)\). By (5.1) the last exponent in (5.2) is at most \(C(\log(2+A))^2A^{\rho_m\gamma_m}\le CA^{\rho_m}\). So \(\sup_{|x|\le A}|G_\iota|\le\exp(CA^{\rho_m}\log(2+A))\), and after multiplication by \(e^{-A^{\rho_{m-1}}}\) it is at most \(C\exp(-\frac12A^{\rho_{m-1}})\le C\exp(-\frac12D^{\rho_{m-1}/\rho_m})\).

Both bounds are summable against the polynomial number of indices. This proves (a) and (b). For (c) it now suffices to show \(\|G^{(m+1)}_\iota-G^{(m)}_\iota\|_{(m)}\to0\) for each fixed \(\iota\). For fixed \(\iota\), by the second region the contribution of \(A\ge A_0\) (\(A_0^{\rho_m}\ge D\)) is \(O(e^{-\frac12A_0^{\rho_{m-1}}})\) uniformly in \(\varepsilon_{m+1}\). For \(|x|\le A_0\) use one fixed contour with angle \(\theta_{m+1}\). As \(\varepsilon_{m+1}\to0\), \(\exp((\sigma_{m+1}\lambda)^{s_{m+1}})\to1\) locally uniformly and is bounded by 1 on the rays, and the Taylor polynomials converge. By dominated convergence the integrals converge uniformly on \(|x|\le A_0\). \(\square\)

**End of the proof.** Take \(\varepsilon_1=1\) and choose \(\varepsilon_{m+1}\) successively with \(\|h^{(m+1)}-h^{(m)}\|_{(m)}\le2^{-m}\). By Lemma 8(a) each \(h^{(m)}\) is a locally uniformly convergent sum of harmonic functions, with trace \(f\) on the wall and \(\|h^{(m)}\|_{(m)}<\infty\). The sequence \(h^{(m)}\) converges locally uniformly to a harmonic function \(h\) on \(\mathbb R^d\) with \(h=f\) on the wall. For every \(M\ge1\) and \(A\ge1\)
\[ \sup_{|x|\le A}|h|\le\sup_{|x|\le A}|h^{(M)}|+\sum_{m\ge M}2^{-m}e^{A^{\rho_{m-1}}}\le C_Me^{A^{\rho_{M-1}}}. \]
So the order of \(h\) is at most \(\rho_{M-1}\) for every \(M\), hence at most \(\rho\). With §0 (extension to \(\mathbb C^d\), quotient \(g\)) the Theorem follows. \(\square\)

---

## Remarks

1. **Why several factors.** With one factor \(\exp((\sigma\lambda)^s)\) the bound for a single \(G_\iota\) has order \(\frac{2\rho_cs}{2s-1}>\rho_c\). For data of order exactly \(\rho_c\) no fixed \(s\) is enough for this method. The successive choice removes this.
2. **Why \(\rho<\rho_c\) is separate.** The bounds here never go below order \(\rho_c\). For \(\rho<\rho_c\) the polynomial solutions used in the source converge.
3. **Origin.** The existence part is that of [AR+]; the new points are Propositions 3, 3′, 6 and §5.

## What a referee should check first

1. **Lemma 2 and Proposition 3**: the power of \(T\) is \(T^{2n}\) up to factors \(T^{C(1+N_c)}\), with no \(T^{Cn}\). This uses the weight \((4T/r)^{2\max(k,N)}\), which cancels the growth rate \(2\max(k,N)/r\) exactly, and \(N\ge CN_c\).
2. **Lemma 5**: the solution does not depend on \(\Lambda,R\), although the estimates use values depending on \(A\).
3. **§5**: the two regions in Lemma 8, and that the constants do not depend on \(\varepsilon_{m+1}\).
4. The parts quoted from [AR+], especially its Lemmas 2 and 8.

## What was checked by computer

Floating point, illustration only, not part of the proof.

- `check_strip.py` (30 digits; strip \(|x|<1\) in \(\mathbb R^2\), one convergence factor, \(s=1\) and \(s=3\), \(\kappa=0,4,6\)). Trace errors at one wall point at most \(10^{-30}\); two values of \(\Lambda\) agree to \(2\cdot10^{-29}\); difference Laplacian at one point at most \(4\cdot10^{-7}\) (step \(10^{-4}\)). For \(\kappa=0\), \(\log|G(0,t)-1|\) at \(t=80,640,5120\) has local exponents 2.00, 2.00 for \(s=1\) (upper bound 2) and 1.27, 1.23 for \(s=3\) (upper bound 6/5 in the limit). So \(e^{\lambda/K}\) alone does not give order control. About one minute.
- `check_growth.py` (case A, \(p=2\), squared semiaxes 1 and 1.7, four parameter sets, \(n\le30\), \(A\le36\)): the logarithm of the majorant \(\sum_k|c_k/c_n||u_k(r)||y|^k\) at \(r^2=|y|^2=A\), minus \(n\log A\), lies between \(-0.8\) and \(-5.0\). No extra power \(A^{Cn}\) is visible. A few seconds.
- Not checked numerically: \(p\ge3\), the summation in §5, and data of order \(\rho_c\).

## Literature search (25 December 2026)

arXiv API (seven queries: entire data, entire harmonic and quadrics, Render, Fischer decompositions, Khavinson–Shapiro, paraboloid, cylindrical extension) and three general web searches, one of them restricted to hexagonmath.org, zenodo.org and preprints.org. Read in part: arXiv:2404.16735, 1602.02837, 2209.03134; 1602.01823 by keyword only, where no statement on the order of the solution was found. No result beyond \(\rho<1-\beta/2\) was found apart from ellipsoids. zbMATH, Crossref, OpenAlex and MathSciNet were not consulted for this question. An empty result is weak evidence.

## Remarks added after the review

An independent AI referee rederived every displayed estimate by hand and found **the theorem correct with a
one-line repair** ([report](../quadric-order-review/REPORT.md)). It stays conditional on the aldazrender text of
this branch and on Theorems 2 and 3 of arXiv:2404.16735. Not human peer review. The edits below have not been
carried out in the text above.

1. **The defect and its repair.** The initial-value step of Lemma 2 compares the weight (4T/r₀)^{2k} with
   (8T)^{2k}, which silently needs r₀ > 1/2; in general r₀² = min A_i can be any positive number. Repair: dilate
   first so that r₀ = 1 (dilation preserves harmonicity and order; nothing else changes). Add this to §0. The same
   repair applies to Proposition 3′.
2. **Verdicts.** Lemma 2 / Proposition 3: correct with the repair. Lemma 5: correct (when θ decreases, Λ must be
   raised first; the argument allows this but it deserves a sentence). Lemma 8 and the conclusion: correct (both
   regions check out, the constants do not depend on ε_{m+1}, the successive choice is not circular). Lemmas 1, 4,
   7 and Proposition 6: correct.
3. **Question and scope.** The claim covers every quadric in the source's Definition 1. One solution h satisfies
   the bound for every ρ′ > ρ, so its order is at most ρ; nothing stronger is asserted. T^{2n} is attained in the
   round case, so it is the right power.
4. **Dependence.** Only parts of aldazrender that both of its AI referees confirmed are used; its growth bounds are
   not used.
5. **Priority caveat.** For the planar strip, and so the planar parabola, order preservation appears to follow
   from a classical theorem on F(w+1) − F(w) = g attributed to Whittaker (seen only in a secondary abstract). Cite
   and check it, and do not advertise those two cases as new.
6. **Tests by the referee.** Exact checks of the intertwining (p = 2) and the moment lemma (p ≤ 3) pass. On the
   strip with data of order 3/2 the trace error is about 10⁻³⁴ or better and the solution grows about like the
   data up to t = 16 (t = 24 did not converge): illustration only.
7. **Literature.** Nothing later answering the question was found (arXiv, OpenAlex, Crossref, zbMATH, Zenodo, the
   web): weak evidence. Not read: Armitage 2004, Whittaker's original, the Gardiner–Render papers.
