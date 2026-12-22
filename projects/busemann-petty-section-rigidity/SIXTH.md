# The sharp minimax cone inequality in sufficiently large dimension

> **Verification campaign (2026-12):** VERIFIED (internal review) — [report](../../review/reports/r460.md). This is not peer review or formal verification.

Proposed proof, pending independent review.

## 1. Statement and plan

For an origin-symmetric convex body \(K\subset\mathbb R^n\), write \(h_K,\rho_K\) for its support and radial functions, \(A_K(u)=|K\cap u^\perp|_{n-1}\), and \(\kappa_n\) for the volume of the Euclidean unit ball.

**Theorem.** There exists an absolute \(n_0\) such that for every \(n\ge n_0\),
\[
                \max_{u\in S^{n-1}}\frac{h_K(u)A_K(u)}{|K|}
                            \ \ge\ \frac{\kappa_{n-1}}{\kappa_n},
 \tag{1}
\]
with equality precisely for ellipsoids. In fact, in isotropic position the same inequality holds with \(\rho_K\) in place of \(h_K\), with equality precisely for Euclidean balls. Isotropic means that a uniform point has covariance \(I_n\).

The first inequality is [Busemann–Petty (1956), Problem 6](https://doi.org/10.7146/math.scand.a-10457) in sufficiently large dimension. The product on the left divided by \(n\) gives the largest volume fraction of a cone in the body with the stated central section as base. Using the full projection length instead of \(h_K\) multiplies both sides by two. Compare [Martini–Mustafaev–Zarbaliev, introduction, (1)](https://doi.org/10.1007/s00010-024-01109-6), who distinguish this minimax from their **maximin** inequality. We make no assertion covering all small dimensions.

The support version follows from the radial one: apply an invertible linear map putting \(K\) in isotropic position and use \(h_K\ge\rho_K\). The maximum with support is invariant by the cone interpretation, and the ball attains the stated value. We use no invariance claim for the radial version.

The obstacle is that a pointwise upper restriction on the radial function allows the body to have holes relative to a ball in some directions. A bound merely for typical sections in spherical measure would miss the possible concentration of the body's volume on very atypical directions. We prove a finite harmonic approximation for the section density in the **body's own angular law**. The sign of the degree-four term then allows concentration on one level set to be upgraded to approximation of the whole sphere. A separate argument at very small distance gives exact rigidity.

Write \(\sigma\) for spherical probability. Estimates hold for all sufficiently large \(n\); \(C,c\) are absolute positive constants that can change from line to line. In estimates involving fixed auxiliary parameters they may depend on those parameters. We denote by \(L\) a factor \(C(\log(en))^C\) which can likewise change, including upon multiplication of a fixed number of such factors. We use only fixed powers of this kind.

## 2. Reduction and basic estimates

Suppose \(K=-K\) is isotropic and
\[
             \rho_K(u) p(u)\le \kappa_{n-1}/\kappa_n,\qquad
                       p=A_K/|K|.
 \tag{2}
\]
Let \(X\) be uniform on \(K\), \(U=X/|X|\), and put
\[
 \begin{gathered}
 r_0=(|K|/\kappa_n)^{1/n},\qquad f=(\rho_K/r_0)^n,\qquad
 \alpha=1-1/n,\quad m=\int f^\alpha\,d\sigma,\quad g=f^\alpha/m,\\
 T=f^{-1/n}/m=\frac{r_0}{m\rho_K},\qquad
 Z=R g=\frac p{\bar p},\qquad\bar p=\int p\,d\sigma ,
 \end{gathered}
\]
where \(R\) denotes equatorial probability averaging. We use \(E_f,E_g\) for expectation in \(f\,d\sigma,g\,d\sigma\) and subscripts on norms similarly. By polar integration \(U\) has law \(f\,d\sigma\), \(X=S\rho_K(U)U\) with \(S\) independent of \(U\) and of density \(ns^{n-1}\) on \([0,1]\), and \(p=(\kappa_{n-1}/(\kappa_n r_0))R(f^\alpha)\). Thus \(g=fT\), and (2) is exactly
\[
                  T\ge Z,\qquad E_f T=1,\qquad\int Z\,d\sigma=1 .
 \tag{3}
\]
Write
\[
 \delta=E_f|T-1|,\quad v=E_f(T-1)^2,\quad
 \Delta=E_f(T-Z),\qquad t=\tfrac12\int|f-1|\,d\sigma .
\]
In particular
\[
      \delta=2E_f(1-T)_+\le 2E_f(1-Z)_+,\qquad
      E_g Z\le 1+v,\qquad \Delta\ge0.
 \tag{4}
\]
The number \(t\) is also total variation between the uniform laws on \(K\) and \(r_0 B_2^n\), by polar integration.

We give the analytic inputs. By [Klartag–Lehec, Theorem 1.2 and (5)–(6)](https://arxiv.org/pdf/2412.15044#page=3), every even isotropic log-concave density in dimension \(n\) is bounded by \(C^n\). In particular \(r_0\asymp\sqrt n\), the upper bound also following from the second moment and ball volume. For \(s=|X|/\sqrt n\),
\(\mathbb P(s<z)\le(Cz)^n\). Densities of the projections \(\langle u,X\rangle\) are even log-concave of variance one; hence \(c\le p\le C\) and they have a common Lipschitz bound near zero. Indeed, if \(M\) is the maximum and \(b\) the half-width of the \(M/e\) superlevel interval, log-concavity gives exponential upper tails beyond \(b\), and integrating the density and second moment gives \(Mb\asymp Mb^3\asymp1\). Use concavity of the log on the middle half. Consequently, by (2) and unit variances,
\[
          B_2^n\subset K\subset C\sqrt n\,B_2^n.
\]
Since \(m\le1\) by Jensen and \(m=r_0 E_f(1/\rho_K)\ge c\), we have
\[
       c\le T\le C\sqrt n,\qquad {\rm Lip}(T)\le C\sqrt n .
 \tag{5}
\]
Indeed \(1/\rho_K\) is the support function of the polar, contained in the unit ball.

By [Klartag (2023), Theorem 1.2 and (1.4)](https://arxiv.org/pdf/2303.14938#page=3), for dyadic \(b\ge2\) we have
\[
 \|P(X)-\mathbb E P(X)\|_b\le C b\sqrt{\log(en)}\,\||\nabla P(X)|\|_b .
 \tag{6}
\]
The cited Poincaré bound is the case \(b=2\); apply it to the \(b/2\)-th absolute power of the centered function and use Hölder. If \(A,A_0\) are the centered norms for \(b,b/2\), then \(A^b-A_0^b\ge A^{b-2}(A^2-A_0^2)\). The bounds on the squared-norm increments sum over dyadic exponents. The functions we use are polynomials and the Euclidean length, for which the bound follows by standard smooth approximation if needed.

By (6), \(s\) lies within \(L/\sqrt n\) of 1 except with probability \(O(n^{-40})\): its second moment is 1, variance \(O(\log(en)/n)\), and one can use dyadic \(b\asymp\log n\) for the tail. The exponent 40 can be replaced by any fixed constant. The same holds for \(\rho_K(U)/\sqrt n\) since \(S\ge1-C\log(en)/n\) with the required probability. Thus \(T\) is within \(L/\sqrt n\) of \(r_0/(m\sqrt n)\) off this exceptional set; the latter constant differs from 1 by at most \(L/\sqrt n\) by (5) and \(E_f T=1\). In particular
\[
                  v\le L n^{-1/2}\delta+n^{-30}.
 \tag{7}
\]

## 3. Harmonic moment bounds

Use symmetric tensors with Hilbert–Schmidt norm, and let \({\cal H}_j\) be the trace-free tensors of order \(j\), corresponding to homogeneous harmonic polynomials. Put \(P_A(x)=\langle A,x^{\otimes j}\rangle\). Define
\[
   M_j=\sup_{\substack{A\in{\cal H}_j\\ \|A\|=1}}
                    |\mathbb E P_A(X)|,\qquad
   B_j=\sup_{\substack{A\in{\cal H}_j\\ \|A\|=1}}
                    \|P_A(X)\|_2.
\]
Here \(M_0=1\), \(M_2=0\) by isotropy, and all odd \(M_j\) vanish.

For \(1\le j\le C_0\log(en)\) with any fixed \(C_0\), we claim
\[
 \begin{split}
 B_j&\le (C j\log(en))^{C j} n^{\lfloor j/4\rfloor/2},\\
 \sup_{\substack{A\in{\cal H}_j\\ \|A\|=1}}
 \|P_A(\sqrt n\,U)\|_2&\le
                 (C j\log(en))^{C j} n^{\lfloor j/4\rfloor/2}.
 \end{split}
 \tag{8}
\]
Here and below norm bounds involving \(X,U\) without subscripts are taken under their stated laws.

Indeed, apply (6) to successive derivatives and take the square-sum over their components, using Minkowski for the gradient norm. For a unit \(A\in{\cal H}_j\),
\[
 \|P_A(X)-\mathbb E P_A(X)\|_b
       \le \sum_{i=1}^j (C j b\sqrt{\log(en)})^i M_{j-i}.
 \tag{9}
\]
For the term of order \(i\), each slice of \(A\) on fixing \(i\) ordered indices is trace-free in the remaining indices; its norm times \(j^i M_{j-i}\) bounds the corresponding derivative mean. The squared slice norms sum to one. More explicitly the square-sum norm of the \(L^b\) component norms at each order is bounded by the Hilbert–Schmidt norm of the mean plus \(C b\sqrt{\log(en)}\) times the next square-sum norm. This proves (9).

For even \(j\ge4\), write \(P_A(X)=\sum_i X_i P_{A_i}(X)\) with slices \(A_i\) of order \(j-1\). In taking the expectation, subtract \(\mathbb E\nabla P_{A_i}(X)\cdot X\) from each slice polynomial. The total change is zero by isotropy and the trace of \(A\), since the change is \(\sum_i\mathbb E\partial_i P_{A_i}(X)\). The residual is centered by symmetry and its mean gradient vanishes. The derivative iteration for (9) therefore starts at derivative order 2 for this residual. Cauchy–Schwarz with \(\mathbb E|X|^2=n\) gives
\[
        M_j\le\sqrt n\sum_{i=2}^{j-1}
                   (C j\sqrt{\log(en)})^i M_{j-1-i}.
 \tag{10}
\]
Only odd \(i\ge3\) contribute. Each recursion costs \(\sqrt n\) but drops the degree by at least four. Unrolling (10), total derivative order is at most \(j\) and there are at most \(2^j\) compositions. This proves the asserted bound on \(M_j\), then on \(B_j\) by (9). For the angular statement use \(P_A(\sqrt n U)=s^{-j}P_A(X)\) when \(s\ge c_*\), for fixed sufficiently small \(c_*>0\); on the complement the deterministic bound is \(n^{j/2}\), harmless with the exponentially small probability. This proves (8).

Let \(a_j\in{\cal H}_j\) denote the angular tensor defined by
\[
             \langle a_j,A\rangle=E_g P_A(\sqrt n\,u).
\]
We have \(\|a_j\|\le C\sup_A\|P_A(\sqrt n U)\|_2\) since \(E_f T^2=1+v\le C\) by the concentration above. We will also use
\[
 \|a_2\|\le L\sqrt v,\qquad
 \sup_{\substack{A\in{\cal H}_4\\ \|A\|=1}}
        \|P_A(\sqrt n U)-\langle a_4,A\rangle\|_2\le L .
 \tag{11}
\]
Indeed \(E_f T^{-2}P_A(\sqrt n\,u)=0\) for degree two by isotropy and polar integration. Subtract \(T^{-2}\) from \(T\), use \(T\ge c\) and (8). In degree four (9) gives centered norm at most \(L\), since \(M_2=0\). Passing to angles preserves this bound about the same constant: on \(s\ge c_*\) the change on the constant part is bounded in \(L^2\) by \(C M_4\|s-1\|_2\le L\); the small-radius event is again negligible. Finally replacing that constant by the \(g\)-mean costs at most \(L\) by Cauchy–Schwarz.

## 4. Spherical identities and logarithmic moments

Write \(\Pi_j\) for projection in \(L^2(\sigma)\) onto degree \(j\) harmonics and \(d_j\) for its dimension. We recall the normalizations. For \(A,B\in{\cal H}_j\),
\[
  \int P_A(\sqrt n u)P_B(\sqrt n u)\,d\sigma(u)
       =b_j\langle A,B\rangle,\qquad
 b_j=\frac{n^j j!}{n(n+2)\cdots(n+2j-2)} .
 \tag{12}
\]
The formula follows by taking Gaussian pairings and dividing by the \(2j\)-th radial moment: all pairings internal to either tensor vanish. Also \(d_j=\binom{n+j-1}j-\binom{n+j-3}{j-2}\) by harmonic decomposition, the second binomial taken as zero below degree two. For \(1\le j\le C_0\log(en)\), \(b_j\ge c\) and \(d_j\ge c n^j/j!\). On even harmonics \(R\) has multiplier
\[
   \eta_j=(-1)^{j/2}\prod_{i=0}^{j/2-1}
                        \frac{2i+1}{n-1+2i}.
 \tag{13}
\]
Indeed Gaussian pairings for the equator perpendicular to \(u\) use the projection \(I-uu^\mathsf T\) in place of the identity and radial moment in dimension \(n-1\). The identity part in any pairing against a trace-free tensor vanishes. Thus
\[
  Z_j:=\Pi_j Z=\frac{\eta_j}{b_j}P_{a_j}(\sqrt n\,u),\qquad
                 E_g Z_j=\frac{\eta_j}{b_j}\|a_j\|^2.
 \tag{14}
\]

We need a moment estimate for \(Y\) an independent copy of \(X\):
\[
        \|\langle U,Y\rangle\|_{2k}\le C\sqrt{k},
              \qquad 1\le k\le C_0\log(en).
 \tag{15}
\]
Here \(C\) can be chosen independently of fixed \(C_0\), once \(n\) is sufficiently large depending on \(C_0\). To see this, let \(K_j(u,w)\) be the reproducing kernel of \(\Pi_j\) in spherical probability. The polynomial \((\sqrt n\langle u,w\rangle)^{2k}\) decomposes into \(\sum_{j\le2k,\ j\ {\rm even}}\lambda_j K_j(u,w)\) with
\[
  \lambda_j=
  \frac{ n^k (2k)(2k-1)\cdots(2k-j+1)(2k-j-1)!!}
       {n(n+2)\cdots(n+2k+j-2)}
    \ \le\ (2k-1)!!(2k/n)^{j/2}.
\]
Empty products and \((-1)!!\) equal 1. Test against \(P_A(\sqrt n\, w)\) and pair as in (12), matching every tensor index to one of the \(2k\) copies of \(u\); this gives the display. In an orthonormal tensor basis the kernel \(K_j\) is the inner product of the two evaluation vectors divided by \(b_j\), by (12).

Set \(V=Y/|Y|\), \(s'=|Y|/\sqrt n\). We have \(\mathbb E(s')^{4k}\le2\) for large \(n\), by concentration in §2 with any fixed tail exponent and the bound \(s'\le C\); alternatively apply (6) at a dyadic exponent at least \(4k\) to see \(\|s'\|_{4k}\le 1+L/\sqrt n\). By independence and (8), for \(j\ge1\)
\[
 \left|\mathbb E[(s')^{2k} K_j(U,V)]\right|
       \le (C j\log(en))^{C j} n^{\lfloor j/4\rfloor}.
\]
Indeed each mean evaluation vector is bounded in norm by testing against a unit tensor, using Cauchy–Schwarz also for the weighted vector. Including \(\lambda_j\), the terms with \(j\ge2\) divided by \((2k-1)!!\) sum to \(o(1)\), by a geometric bound with ratio \(n^{-1/4}(\log(en))^C\). The constant term is at most \(2(2k-1)!!\). This proves (15). The same estimate holds with a Haar direction in place of \(U\) by the constant term alone.

## 5. A finite harmonic approximation under the body's angular law

We prove the key estimate
\[
              \left\|Z-\sum_{j=0}^{46} Z_j\right\|_{2,f}\le n^{-9}.
 \tag{16}
\]
Odd terms vanish. A spherical \(L^2\) estimate with no change of law would not suffice, as the density \(f\) can at this point be exponentially large.

**Fourier cutoff.** Let \(\varphi(\zeta)=\mathbb E \exp(i\langle\zeta,Y\rangle)\), real by symmetry. For \(W\) either \(X\) or an independent uniform point on the isotropic ball, for \(t>0\) and every positive integer \(k\), Plancherel gives
\[
   \mathbb E|\varphi(tW/\sqrt n)|^{2k}
                  \le \left(\frac{C\sqrt n}{t\sqrt k}\right)^n .
 \tag{17}
\]
Indeed the density of \(W\) is at most \(C^n\) and \((2\pi)^{-n}\int|\varphi|^{2k}\) equals the squared \(L^2\) norm of the density of a sum of \(k\) independent copies of \(Y\). This is bounded by the maximum density, at most \((C/\sqrt k)^n\), since the sum divided by \(\sqrt k\) is even isotropic log-concave. This is where the dimension-independent slicing bound in §2 is useful.

For \(t\le C_1\sqrt n\), take \(k=\lceil C_2 n/t^2\rceil\) with \(C_2\) sufficiently large. Thus the \(L^2\) norm on the left (of \(\varphi\) itself) is at most \(\exp(-c t^2)\) by \(L^{2k}\) comparison. For \(t>C_1\sqrt n\) use \(k=1\) to get \((C\sqrt n/t)^{n/2}\), with \(C_1>2C\). As \(|W|\le C\sqrt n\), by changing the integration variable along each ray,
\[
 \int_\tau^\infty |\varphi(tW/|W|)|\,dt
     \le C\int_{\tau/C}^\infty |\varphi(zW/\sqrt n)|\,dz .
\]
Take the cutoff \(\tau=B\sqrt{\log(en)}\), with sufficiently large absolute \(B\). Minkowski and (17) bound the \(L^2\) norm of the tail by \(n^{-100}\) under either angular law \(f\,d\sigma\) or \(\sigma\). The characteristic function is thus integrable on almost every such ray. The one-dimensional inversion formula at the continuity point zero gives \(p(u)=\pi^{-1}\int_0^\infty\varphi(tu)\,dt\) there.

**Polynomial approximation.** Let \(P\) be the Taylor polynomial of \(\cos\) through order \(k_0-1\), \(k_0=2\lceil D\log(en)\rceil\), \(D\) a sufficiently large fixed constant depending on \(B\). Set
\[
           Q(u)=\frac1{\pi\bar p}\int_0^\tau
                      \mathbb E_Y P(t\langle u,Y\rangle)\,dt .
\]
By (15) the \(L^2\) error of the integrand before taking \(\mathbb E_Y\), jointly under \(Y\) and either angular law, is at most
\[
        \frac{(C\tau\sqrt{k_0})^{k_0}}{k_0!}
             \le (C e\tau/\sqrt{k_0})^{k_0}\le n^{-100}.
\]
Consequently
\[
                   \|Q-Z\|_{2,f}+\|Q-Z\|_{2,\sigma}\le n^{-90}.
 \tag{18}
\]
For \(j\le46\), (12) and (8) show that the two norms on degree \(j\) satisfy \(\|\cdot\|_{2,f}\le n^7\|\cdot\|_{2,\sigma}\) for large \(n\). Thus the low-degree projections of \(Q\) can be replaced by those of \(Z\) in \(L^2(f\,d\sigma)\) with error \(O(n^{-83})\).

**Remaining degrees of the polynomial.** For fixed \(Y\ne0\), the projection of \(P(t\langle u,Y\rangle)\) in \(u\) to degree \(j\) is of the form
\[
         c_j(t,|Y|)\, K_j(u,V)/\sqrt{d_j},\qquad V=Y/|Y|.
\]
This follows from the decomposition of powers in §4; the kernel divided by \(\sqrt{d_j}\) has spherical \(L^2\) norm one by rotation invariance and the projection identity. By the joint Taylor-error bound for \(\sigma\) and \(Y\), \(\mathbb E_Y |c_j(t,|Y|)|^2\le4\) uniformly for \(t\le\tau\). Therefore (12) and (8) imply
\[
 \left\|\mathbb E_Y[c_j(t,|Y|) K_j(\cdot,V)/\sqrt{d_j}]\right\|_{2,f}
       \le \frac{(C j\log(en))^{C j} n^{\lfloor j/4\rfloor}}{\sqrt{d_j}}
       \le \big((\log(en))^C n^{-1/4}\big)^j
\]
for \(48\le j\le k_0\). For the first inequality, the coefficient vector is bounded by testing the weighted \(Y\)-evaluation vector against a unit tensor and applying Cauchy–Schwarz, and evaluating the resulting polynomial under \(f\) costs the second factor from (8). Sum from \(48\) and integrate over \(t\) to obtain \(n^{-12+o(1)}\). Together with (18) this proves (16).

## 6. Concentration on one level

Let \(B=\|a_4\|\). Equations (8), (11), (14) and (16) give
\[
 \begin{split}
       E_g Z &\ge 1+c B^2/n^2-L(v/n+1/n^2),\\
       \|Z-1-(\eta_4/b_4) B^2\|_{2,f}
               &\le L\big(\sqrt v/n+(B+1)/n^2\big).
 \end{split}
 \tag{19}
\]
Indeed the degree-two terms use \(\|a_2\|\le L\sqrt v\). The degree-four mean is positive, with centered norm bounded using (11). Each even degree \(6\le j\le46\) costs at most \(L n^{-j/2+\lfloor j/4\rfloor}\le L/n^2\) in either estimate. The omitted tail in the \(g\)-mean costs at most \(C n^{-9}\) by (16) and \(\|T\|_{2,f}\le C\).

By (4), the first inequality in (19) implies \(B\le L(1+n\sqrt v)\). Since the constant subtracted in the second inequality is nonnegative in addition to 1, we conclude
\[
               \delta\le L(\sqrt v/n+1/n^2).
\]
Using (7), the term containing \(\sqrt\delta\) is at most \(L\sqrt\delta/n^{5/4}\), which is bounded by \(\delta/2+L/n^{5/2}\). Thus
\[
          \delta\le L/n^2,\qquad v\le L/n^{5/2}.
 \tag{20}
\]

We recall two consequences of spherical isoperimetry. For a fixed small \(a>0\) set \(\lambda=a n^{-3/2}\) and let \(E_\lambda\) denote the open geodesic \(\lambda\)-neighborhood of a measurable subset \(E\). For a constant depending on \(a\),
\[
       \sigma(E_\lambda\setminus E)
            \ge \frac{c}{n}\min\{\sigma(E),1-\sigma(E)\}.
 \tag{21}
\]
Moreover, if \(\sigma(E)>0\) and
\[
             \sigma(E_\lambda\setminus E)\le (L/n)\sigma(E),
             \qquad\text{then}\qquad
             \log(1/\sigma(E))\le L .
 \tag{22}
\]
Here is the verification. By the spherical isoperimetric inequality it suffices to bound enlargement for a cap of the same mass, of colatitude \(\theta\) and mass \(F(\theta)\), where \(F'\) is proportional to \(\sin^{n-2}\theta\). On \(0<\theta\le\pi/2\),
\[
      F'/F\ge c\sqrt n,\qquad F'/F\ge(n-2)\cot\theta.
\]
The second follows by integrating \((F')'\ge(n-2)\cot(\theta)F'\) up to \(\theta\), the first by monotonicity of \(F'/F\) (log-concavity of \(F'\)) and evaluation at the midpoint. By symmetry \(F'\ge c\sqrt n\min(F,1-F)\). Integrate over length \(\lambda\): either the desired increase has already occurred or the smaller of the two masses stays at least half its initial value, giving (21). For (22) we need only consider \(\theta\le\pi/2\). If \(\theta+\lambda\le\pi/2\), then \(\lambda F'(\theta)\le (L/n)F(\theta)\), so \(\cot\theta\le L/\sqrt n\). This last bound also holds if the interval crosses \(\pi/2\). Since \(F(\theta)\ge c n^{-1/2}\sin^{n-1}\theta\) by direct integration and \(-\log\sin\theta=\tfrac12\log(1+\cot^2\theta)\), (22) follows.

Take \(a\) small enough that \(T\) varies by at most \(1/(20n)\) within distance \(\lambda\), by (5), and put
\[
                       E=\{|T-1|\le1/(10n)\}.
\]
By (20), \(\mathbb P_f(E^c)\le L/n\). On \(E_\lambda\) the density \(f=(mT)^{-n}\) is between absolute multiples of \(m^{-n}\). Consequently \(\sigma(E)\ge c m^n\), and \(\sigma(E_\lambda\setminus E)\le (L/n)m^n\). By (22),
\[
          \log(1/\sigma(E))\le L,\qquad
          \log(m^{-n})\le L .
 \tag{23}
\]
For the second bound use \(\sigma(E)\le C m^n\), which follows by integrating the lower bound on \(f\) on \(E\).

## 7. Sharpening all fixed-degree moments

We now show that for each \(1\le j\le46\), uniformly over unit \(A\in{\cal H}_j\),
\[
          M_j\le L,\qquad
          \|P_A(\sqrt n U)\|_b+\|P_A(\sqrt n\,\cdot)\|_{b,\sigma}
                     \le L,\quad 2\le b\le 100\log(en).
 \tag{24}
\]
The spherical term in fact satisfies a bound \((C_j b)^j\) for every \(b\ge2\). Apply the derivative iteration (9) to a standard Gaussian with its dimension-free Poincaré inequality: all positive-order trace-free polynomial means vanish by Gaussian pairings, giving the bound at dyadic \(b\), then by rounding. Independence of the radius and \(\mathbb E|G|^{jb}\ge n^{jb/2}\) pass this to spherical probability.

On \(E\) the density \(f\) is at most \(\exp(L)\) by (23), and \(\mathbb P_f(E)\to1\). The spherical moment bound and Markov with an exponent at least the logarithm of this density bound plus a fixed sufficiently large constant show that \(|P_A(\sqrt n U)|\le L\) with probability at least \(3/4\). The same conclusion with a changed \(L\) holds for \(P_A(X)\) since \(s\le C\). Induct now on \(j\). Given the bounds on the lower means, (9) gives centered \(L^2\) norm at most \(L\); the probability just obtained forces the mean to be bounded by \(L\). This proves the first assertion. A second use of (9) up to dyadic exponents of order \(\log(en)\) and the same small-radius transfer as in (8) prove the remaining bound. The transfer is valid at these exponents since \(n^{j/2}\exp(-cn/b)\) is negligible.

Set \(w=t+n^{-5}\). We claim
\[
      \|a_j\|\le Lw\quad(2\le j\le46),\qquad
      \|a_2\|\le L(\delta+n^{-12}).
 \tag{25}
\]
For the first, \(1-t\le m\le1\) since \(x^\alpha\ge\min(x,1)\). Also \(|x^\alpha-1|\le |x-1|\) for \(x\ge0\); thus \(\int|g-1|\le C t\), using \(m\ge c\). Test against \(P_A(\sqrt n\,\cdot)\) and subtract its zero Haar mean. Under \(g\) the moments of order \(b\asymp\log(en)\) are bounded by \(L\) by Cauchy–Schwarz, (24) and \(\|T\|_{2,f}\le C\). Hölder gives a bound \(L t^{1-1/b}\le Lw\). For the second claim use \(E_f T^{-2}P_A=0\) as in (11), with the polynomial evaluated at \(\sqrt n u\). Since \(|T-T^{-2}|\le C|T-1|\) and \(|T-1|\le C\sqrt n\), the same argument under \(f\) gives \(L\delta^{1-1/b}\le L(\delta+n^{-12})\).

From (14), (16), (24) and (25),
\[
 \|Z-1\|_{2,f}\le L(\delta/n+w/n^2),\qquad
 E_g Z\ge 1-L(\delta^2/n+w^2/n^3+n^{-9}).
 \tag{26}
\]
For the second estimate the degree-four term is discarded with its favorable sign, so that the remaining terms from degree six on cost at most \(L w^2/n^3\). The tail costs \(C n^{-9}\) as before. Since \(\delta\le 2\|Z-1\|_{2,f}\), we can absorb the term with \(\delta/n\). Combining (7) and (26) gives
\[
 \begin{split}
 \delta+\|Z-1\|_{2,f}&\le L w/n^2,\qquad
 v\le Lw/n^{5/2},\\
 0\le\Delta=1-E_f Z
      &\le 1-E_g Z+\sqrt v\,\|Z-1\|_{2,f}\le Lw/n^3 .
 \end{split}
 \tag{27}
\]
In the last step we used \(n^{-9}\le w/n^3\), \(w\le2\), and \(g=fT\) with \(E_f(T-1)=0\).

## 8. From one level to the entire sphere

We record the bound on the low-density directions which will also be used in the last step. Put
\[
       B_*=\{T\ge1+1/(5n)\},\qquad
       e=\mathbb P_f\{T\ge1+1/(10n)\}.
\]
By (3) and the definitions,
\[
         e\le C\big(n\Delta+n^2\|Z-1\|_{2,f}^2\big).
 \tag{28}
\]
Indeed either \(T-Z\ge1/(20n)\) or \(Z-1\ge1/(20n)\) on the event, so use Markov on the nonnegative gap and the squared deviation, respectively.

The outer strip \((B_*^c)_\lambda\setminus B_*^c\) lies in \(B_*\) with \(T\le1+1/(4n)\), by (5) with the choice in §6. Hence \(f\ge c m^{-n}\) on it. By (21) we have
\[
    \min\{\sigma(B_*),\sigma(B_*^c)\}\le C n m^n e .
\]
By (27)–(28), \(e\le Lw/n^2=o(1/n)\), whereas \(\sigma(B_*^c)\ge\sigma(E)\ge c m^n\) by §6. Thus
\[
                  \sigma(B_*)\le C n m^n e\le Lw/n.
 \tag{29}
\]
This argument also allows one to substitute any stronger estimate on \(e\) into the first inequality.

On \(B_*^c\), \(f\ge c\) and \((1-f)_+\le n(T-1)_+\), since \(m\le1\) and \(1-z^{-n}\le n(z-1)\) for \(z\ge1\). Consequently
\[
       t=\int(1-f)_+\,d\sigma\le \sigma(B_*)+C n\delta
                     \le \frac Ln(t+n^{-5}).
\]
Absorbing \(Lt/n\) proves \(t\le L n^{-6}\), in particular \(t\le n^{-4}\).

## 9. Exact rigidity

We close the very small regime without an unspecified fixed-dimensional threshold. If \(t=0\) the bodies coincide. Otherwise the one-dimensional marginal densities of \(\mu={\cal L}(X)\) and the equal-volume ball are uniformly Lipschitz near zero by §2 and \(r_0\asymp\sqrt n\). Comparing probabilities on \([-\sqrt t,\sqrt t]\) in each projection and dividing by interval length shows that \(p(u)\) differs uniformly from the central marginal density of that ball by at most \(C\sqrt t\). Therefore
\[
     |Z-1|\le C\sqrt t,\qquad T\ge 1-C\sqrt t,\qquad
     0\le f\le [(1-t)(1-C\sqrt t)]^{-n}\le 2
 \tag{30}
\]
for large \(n\), using \(t\le n^{-4}\). No uniform lower bound on \(f\) is needed.

Write \(d^2=\int(f-1)^2\,d\sigma\). Isotropy gives \(\Pi_2 f^\beta=0\), \(\beta=1+2/n\), by polar integration of second moments. For \(x\in[0,2]\) and \(a=1,\alpha\),
\[
 |x^a-x^\beta|\le (C/n)|x-1|,
                   \qquad |x^\alpha-x|\le(C/n)|x-1|.
\]
Indeed \(|x^b\log x|\le C|x-1|\) for \(1/2\le b\le2\) on this interval, extending at zero. Thus \(\|\Pi_2 f\|_2+\|\Pi_2 f^\alpha\|_2\le C d/n\). By (13), \(|\eta_2|\le C/n\), \(0<\eta_4\le C/n^2\), and \(|\eta_j|\le C/n^3\) for even \(j\ge6\). It follows that
\[
             \|Z-1\|_{2,\sigma}\le C d/n^2,\qquad
             0\le\Delta\le C d^2/n^3 .
 \tag{31}
\]
For the second estimate expand
\[
 \Delta=-\int(f-1)(Z-1)\,d\sigma
         =-m^{-1}\sum_{j\ge2,\ j\ {\rm even}}
                         \eta_j\langle\Pi_j f,\Pi_j f^\alpha\rangle .
\]
The degree-two term uses both projection bounds. In degree four replacing \(f^\alpha\) by \(f\) costs at most \(C d^2/n^3\) and leaves a nonpositive term. Use Cauchy–Schwarz for the higher degrees, recalling \(\|f^\alpha-1\|_2\le d\) and \(m\ge c\).

By (30), \(\|Z-1\|_{2,f}\le C d/n^2\). From (28) and the first inequality in (29) we obtain
\[
                    e\le C d^2/n^2,\qquad
                    \sigma(B_*)\le C d^2/n .
 \tag{32}
\]
Moreover \(0\le T-Z\le C\sqrt n\) by (3) and (5), so
\[
          v\le 2E_f(T-Z)^2+2E_f(Z-1)^2
                  \le C\sqrt n\,\Delta+C d^2/n^4
                  \le C d^2/n^{5/2}.
\]
On \(B_*^c\), (30) and \(T<1+1/(5n)\) imply \(|f-m^{-n}|\le C n|T-1|\) by the mean value theorem, with \(m^{-n}\le(1-t)^{-n}\le2\) and \(f\ge c\). On \(B_*\) both terms are bounded by 2. Thus
\[
       d^2={\rm Var}_\sigma(f)\le \int (f-m^{-n})^2\,d\sigma
          \le C n^2 v+C\sigma(B_*)\le C n^{-1/2}d^2.
\]
For all sufficiently large \(n\) we have \(d=0\), hence \(f\equiv1\) by continuity of the radial function. The isotropic body is a Euclidean ball. This proves the radial theorem and therefore (1) with the stated equality characterization.

## Reviewed companion from the December campaign

PASS R460/P31b upgrade not phantom P31f. Sharp local stability for central-section maximal cone: origin-centered ellipsoid distance, every d≥3, no central symmetry, not global minimax. Checked affine normalization by second moment and volume with radial closeness, degree-two projection P2 condition; Funk multipliers degree2 kernel only, squared operator integrable kernel (1−dot²)^−1/2 compact L1, Fredholm-style inverse modulo P2. Taylor errors O(delta||f||1), support≥radial ensures one-sided cone deficit, mean controlled, hence ||f||1 lower bound. Near ball tangential polar support gradient O(sqrt(delta)), cap argument ||f||1≥c delta^{(d+1)/2}; double slab truncation gives matching deficit bound and ellipsoid-distance lower by opposite diagonal directions. Scope local fixed dimension, not global new BP6. See [busemann-petty-inscribed-cone-local-stability](supporting/busemann-petty-inscribed-cone-local-stability.md).
