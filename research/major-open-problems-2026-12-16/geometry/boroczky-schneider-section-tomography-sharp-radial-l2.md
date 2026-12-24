# The exact radial \(L^2\) inverse exponent for central sections

On every class \(rB^d\subset K,L\subset RB^d\), \(0<r<R\), of convex bodies in \(d\ge3\), and for every \(2\le k<d\), let
\[
  \delta_2=\big\|\,|K\cap E|_k-|L\cap E|_k\,\big\|_{L^2(\mathrm{Gr}(d,k))}
        +\big\|c(K\cap E)-c(L\cap E)\big\|_{L^2(\mathrm{Gr}(d,k))}.
\]
The exponents in the following estimate are sharp:
\[
  \|\rho_K-\rho_L\|_{L^2(S^{d-1})}
          \ \le C_{d,k,r,R}\,\delta_2^{\,3/(k+2)} .
  \tag{1}
\]
For origin-symmetric bodies the centroid term drops out, and sharpness holds on that subclass. This is the radial-metric companion to the [sharp Hausdorff theorem](boroczky-schneider-section-tomography-sharp-hausdorff.md), not an additional uniqueness problem. [Böröczky–Schneider 2009, Theorem p. 370](https://home.mathematik.uni-freiburg.de/rschnei/stabledeter.pdf#page=4) proved radial \(L^2\) exponent \(2/d\) from volume and first moment (called centroid there) for \(k=d-1\); [Kiderlen 2008, Eq. (16)](https://pure.au.dk/ws/files/34828043/imf_thiele_2007_04.pdf#page=14), crediting Campi for the section-volume comparison, obtained \(3/(d+1)-\gamma\) for any \(\gamma>0\) on the origin-symmetric class. The new claims are the exact endpoint for volume plus centroid, its optimality already using symmetric bodies, and all \(k\).

## 1. Singular values without a Sobolev loss

Use probability area and the probability spherical section transform \(\mathcal R_k\) of the companion manuscript. The normal operator \(\mathcal R_k^*\mathcal R_k\) commutes with rotations, with zero odd multipliers. On degree \(2j\) its multiplier is exactly
\[
 \nu_{2j}=\frac{(1/2)_j\,((d-k)/2)_j}{((d-1)/2)_j\,(k/2)_j}
          \ \asymp (1+j)^{1-k}.
 \tag{2}
\]
Indeed evaluate at a pole \(e\) on the normalized degree-\(2j\) zonal polynomial \(P_{2j}^d(v\cdot e)\). The adjoint averages over \(k\)-planes through \(e\); in each plane a uniform spherical point \(v\) has \((v\cdot e)^2\sim{\rm Beta}(1/2,(k-1)/2)\). With \(\lambda=(d-2)/2\),
\[
 P_{2j}^d(t)=
  \frac{(-1)^j(\lambda)_j(2j)!}{j!(2\lambda)_{2j}}\,
  {}_2F_1(-j,j+\lambda;1/2;t^2).
\]
Using the beta moments cancels the denominator \(1/2\) and introduces \(k/2\). Chu–Vandermonde gives \((-1)^j((d-k)/2)_j/(k/2)_j\) for the resulting hypergeometric value. Gamma duplication gives (2). The positive square-root singular value of \(\mathcal R_k\) is therefore of order \((1+j)^{-(k-1)/2}\) in every even degree.

The radial powers \(\rho_K^a\) for fixed \(a>0\) and the vector components \(v_i\rho_K^a\) satisfy the uniform \(L^2\) spherical harmonic tail bound \(C_a N^{-3/2}\) from degree \(N\) onwards, with constants depending on \(r,R,d\). To see this, write \(\rho_K=1/h_{K^\circ}\). Along the orbit of any coordinate-plane rotation \(U_s\), the support \(g(s)=h_{K^\circ}(U_s v)\) is Lipschitz with a common constant, lies in \([1/R,1/r]\), and satisfies \(g''\ge-1/r\) in distributions, by taking a supremum of linear functions restricted to the orbit. Periodicity bounds the total variation of \(g'\) by \(4\pi/r\). The derivative of \(g^{-a}\), and then the derivative after multiplication by the smooth uniformly bounded orbit coordinate \((U_s v)_i\), have uniformly bounded total variation by the product rule for bounded BV functions and uniformly Lipschitz coefficients. The functions' first derivatives are uniformly bounded as well.

For completeness let \(D\) denote the given rotation generator and \(h\) any of these inputs. On averaging the periodwise BV translation inequality over spherical orbits one obtains \(\|(U_s-I)Dh\|_1\le C|s|\), and the \(L^\infty\) derivative bound yields \(\|(U_s-I)Dh\|_2^2\le C|s|\). On harmonic degrees \([N,2N]\), the rotation frequencies are integers of size at most \(2N\). At \(s=1/(4N)\), \(|e^{ims}-1|\ge c|m|/N\) for each, so \(\|D^2 h^{[N,2N]}\|_2^2\le C N\). Summing the finitely many generators via the spherical Laplacian \(\Delta=\sum D^2\) and using its eigenvalues \(n(n+d-2)\) gives \(\|h^{[N,2N]}\|_2^2\le C N^{-3}\). Dyadic summation proves the tail. Even parts preserve the estimate.

Apply the tail to the two even inputs from the companion: the sum of the opposite radial \(k\)-th powers, and the vector \(v\) times the difference of the opposite \((k+1)\)-st powers. For each of their differences \(f\), split in degree at \(N\); (2) bounds the low-frequency norm by \(C N^{(k-1)/2}\|\mathcal R_kf\|_2\), and the high tail by \(CN^{-3/2}\). Balancing gives exponent \(3/(k+2)\). Actual centroid distances are equivalent to first-moment distances when used jointly with volumes since the section volumes have a common positive lower bound. The pointwise divided-difference matrix of the two opposite radial values has uniformly bounded inverse (see the companion, §2), so the estimated input distances bound \(\|\rho_K-\rho_L\|_2\). This proves (1).

## 2. A convex sharpness family with exact linear radial powers

Use \(h(u)=|u\cdot e|\), the even support function of \([-e,e]\). Its even degree-\(n\) component has norm \(\asymp n^{-2}\) for all even \(n\ge2\). Here is a direct normalization check. The degree-\(n\) zonal integration coefficient of \(h\) is twice that of \((t)_+\), since \(2(t)_+=|t|+t\) and the linear term does not contribute. Put \(\alpha=(d-3)/2\); normalized Jacobi Rodrigues and two integrations by parts give this latter coefficient as
\[
  \frac{\Gamma(\alpha+1)\Gamma(n-1)}{4\Gamma(n+\alpha+1)}
                   P_{n-2}^{(\alpha+2,\alpha+2)}(0).
\]
The boundary contributions at \(1\) vanish; the remaining differentiated \((1-t^2)^{n+\alpha}\) is evaluated at zero. With \(a=\alpha+2\), the unnormalized Jacobi factor for \(n-2=2q\) equals
\((a+1)_{2q}(-1)^q(a+1/2)_q/[(2a+1)_{2q}q!]\), of magnitude \(\asymp n^{-1/2}\) for large \(n\). Multiplying the coefficient by the addition-theorem factor \(\sqrt{\dim\mathcal H_n}\asymp n^{(d-2)/2}\) gives the claimed \(n^{-2}\). In particular the norm of the band \([N,2N]\) is \(\asymp N^{-3/2}\).

Let \(A_N=e^{\Delta/N^2}\), and choose a fixed integer \(M\) with \(4M>k+2\). Write \(f_N=(I-A_N)^M h=g_N^+-g_N^-\), grouping the positive and negative binomial terms. Both \(g_N^\pm\) are even support functions of bodies in \(2^M B^d\). Indeed the heat operator is a positive average/limit of rotations: use the product formula for the coordinate heat operators \(e^{tD^2}\), which are Gaussian averages along rotation orbits, first on finite harmonic bands and then by uniform contraction and polynomial density on continuous functions. Each average, and its uniform limit, preserves support functions and the size bound. The \(f_N\) degree multiplier is bounded below on \([N,2N]\) and bounded by \(C\min(1,(n/N)^{2M})\) everywhere. Thus
\[
 \|f_N\|_2\ge c N^{-3/2},\qquad
 \|\mathcal R_k f_N\|_2^2
  \le C\sum_{n\ge1}(1+n)^{-k-3}\min(1,(n/N)^{4M})
  \le C'N^{-(k+2)}.
 \tag{3}
\]

Fix a radius \(r<r_0<R\), set \(S=r_0^k\), and choose one \(N\)-independent \(\varepsilon>0\) small. Define two origin-symmetric inputs by the radial \(k\)-th powers
\(\rho_{K_N}^k=S-\varepsilon g_N^+\) and \(\rho_{L_N}^k=S-\varepsilon g_N^-\). They lie uniformly within the strict radius bounds by the bound \(0\le g_N^\pm\le 2^M\). To verify convexity without replacing these exact linear powers, consider \(\Gamma(t)=(S-\varepsilon t)^{-1/k}\) on \(0\le t\le 2^M\). For sufficiently small fixed \(\varepsilon\) this function is positive, increasing and convex, and \(\Gamma(t)-t\Gamma'(t)>0\) throughout the interval. For any smooth support function \(g\) with this range,
\[
  \nabla^2(\Gamma(g))+\Gamma(g)I
   = \Gamma'(g)(\nabla^2g+gI)+\Gamma''(g)\nabla g\otimes\nabla g
              +(\Gamma(g)-g\Gamma'(g))I\ \ge0 .
\]
Hence \(\Gamma(g)\) is a support function. Rotational smoothing and uniform passage to the limit extend this to continuous support functions, preserving the range bounds. The stated inputs are the polars of the bodies with supports \(\Gamma(g_N^\pm)\), and their polar inradii and circumradii stay in a compact subinterval of \((1/R,1/r)\) for every \(N\).

Their centroid discrepancies vanish. Their volume-data differences are a fixed constant times \(\varepsilon\mathcal R_k f_N\), exactly, and their radial \(L^2\) distance is at least \(c\varepsilon\|f_N\|_2\) by the mean value theorem on the fixed positive ranges. Formula (3) rules out every exponent strictly larger than \(3/(k+2)\), establishing the endpoint as the sharp uniform one.
