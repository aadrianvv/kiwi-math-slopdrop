# The fifth Busemann–Petty problem in sufficiently large dimension

> **Verification campaign (2026-12):** VERIFIED (internal review) — [report](../../review/reports/r459.md). This is not peer review or formal verification.

Proposed proof, pending independent review.

## 1. Statement and strategy

**Theorem.** There is an absolute integer \(n_0\) with the following property. For any \(n\ge n_0\), if an origin-symmetric convex body \(K\subset\mathbb R^n\) satisfies
\[
 h_K(u)\,|K\cap u^\perp|_{n-1}=\text{constant}
                          \qquad(u\in S^{n-1}),
 \tag{1}
\]
then \(K\) is an ellipsoid.

There is no proximity, smoothness or other symmetry requirement. The converse holds in all dimensions by linear equivariance: the product is \(n\) times the volume of a maximal cone with the given central section as base. This answers [Busemann–Petty (1956), Problem 5](https://doi.org/10.7146/math.scand.a-10457) in all sufficiently large dimensions, not in every \(n\ge3\). In particular no usable small value of \(n_0\) is claimed. [Alfonseca–Nazarov–Ryabogin–Yaskin](https://arxiv.org/pdf/2101.08384) proved rigidity near ellipsoids in each fixed dimension. We will need our own dimension estimates even for the last local step.

Here is the argument. In isotropic position let \(p(u)\) be the density at zero of the one-dimensional projection in direction \(u\). Our first goal is
\(\|\Delta p\|_{L^2(S^{n-1})}=o(1)\), in probability-normalized surface measure. The square of the equatorial transform reduces this to a fourth-moment estimate for the angle of two independent samples. A Gaussian perturbation of three input vectors and a norm comparison prove the requisite estimate. Under (1) an integrated determinant bound then forces the uniform law on the body to approach that on an equal-volume ball in total variation. In the next pass we gain a factor of that total variation in the angular estimates. This gain forces either exact agreement or a superpolynomially small error, which permits an elementary harmonic contraction.

Throughout, \(d\sigma\) is uniform probability on \(S^{n-1}\); \(\Delta,\nabla,\nabla^2\) on the sphere are spherical, with \(\Delta\) nonpositive. Constants denoted by \(c,C\) are positive, absolute and may change from line to line. Estimates are uniform as \(n\to\infty\); one may argue throughout on an arbitrary sequence of solutions.

## 2. Normalizations and analytic inputs

Put \(K\) in isotropic position, meaning that \(X\) uniform on \(K\) has covariance \(I_n\). Let \(\mu\) be its law and put
\[
 p(u)=|K\cap u^\perp|_{n-1}/|K|,\qquad
 a=\int h_K\,d\sigma,\quad h=h_K/a,\quad r=\rho_K/a ,
\]
where \(\rho_K\) is radial. The one-dimensional marginals of \(X\) are even log-concave of variance one. In particular \(c\le p(u)\le C\) and their densities have a common Lipschitz bound about zero. To see this, for such a density with maximum \(M\) at zero take the half-width \(b\) of its \(M/e\) superlevel interval. Integration on the interval and the log-concave exponential upper tail outside give \(Mb\asymp Mb^3\asymp1\); apply concavity of the log on the middle half. These laws have uniformly bounded exponential moments of the absolute value at some fixed positive parameter.

By (1), \(h\) is a constant multiple of \(1/p\), hence \(c\le h,r\le C\). The maximum radius of \(K\) is at least \(\sqrt n\) and the inradius is at most \(\sqrt{n+2}\) by \(\mathbb E|X|^2=n\) and polar integration. Consequently
\[
       a\asymp\sqrt n,\qquad c\sqrt n\,B_2^n\subset K\subset C\sqrt n\,B_2^n .
 \tag{2}
\]
Both \(h\) and \(p\) have absolute Lipschitz bounds on the sphere, since the first is a normalized support function and the second is proportional to its reciprocal.

For any isotropic log-concave random vector \(Y\) we use
\[
 {\rm Var}(g(Y))\le C\log(en)\,\mathbb E|\nabla g(Y)|^2
 \tag{3}
\]
from [Klartag (2023), Theorem 1.2 and (1.4)](https://arxiv.org/pdf/2303.14938#page=3), with Euclidean derivatives here. We will also use
\[
             \mathbb E N(Y)\le C\log(en)\,\mathbb E N(G)
 \tag{4}
\]
for any seminorm \(N\), \(G\) standard Gaussian. Indeed [Eldan–Lehec, Theorem 1 and (2)](https://arxiv.org/pdf/1306.3696#page=2) give the factor \(C\sqrt{\log n}\tau_n\), where \(\tau_n\) is the supremum, over isotropic log-concave \(Y\) and unit \(v\), of the Hilbert–Schmidt norm of \(\mathbb E[YY^t\langle v,Y\rangle]\). Testing against a matrix of Hilbert–Schmidt norm one and applying (3) to the quadratic form bounds this by \(C\sqrt{\log(en)}\), by Cauchy–Schwarz and centering. Norm comparison extends to seminorms by adding a small multiple of the Euclidean norm.

Write \(\gamma\) for uniform probability on the centered Euclidean ball of the same volume as \(K\) and
\[
                    t=\|\mu-\gamma\|_{\rm TV}=\tfrac12\int |d\mu-d\gamma| .
\]
For either law the normalized radius \(s=|x|/\sqrt n\) has exponentially negligible lower tail below a fixed small \(c_*\): by (2), for \(0<z\le c_*\),
\(\mathbb P(s\le z)\le (z/(2c_*))^n\).
Integrals there even with any fixed negative power of \(s\) are exponentially small. Under \(\mu\), \(s\to1\) in \(L^2\) by (3) applied to \(|X|^2\).

## 3. A paired fourth moment

For independent copies \(X,X'\) we claim
\[
              \mathbb E\left\langle X/|X|,X'\right\rangle^4=3+o(1).
 \tag{5}
\]
We supply the proof; in particular the direction in (5) need not be Haar.

For \(|u|,|v|,|w|\le1\) form the trilinear map
\[
 T(u,v,w)=\mathbb E[X\langle u,X\rangle\langle v,X\rangle\langle w,X\rangle]
     -u\langle v,w\rangle-v\langle u,w\rangle-w\langle u,v\rangle.
\]
Its image \({\cal T}\) is bounded in norm by an absolute constant, by one-dimensional moments and Hölder. With one argument free, the squared Hilbert–Schmidt norm is \(O(\log(en))\) uniformly in the fixed arguments. Indeed the matrix in the first slot is
\[
 \mathbb E[(XX^t-I)\langle v,X\rangle\langle w,X\rangle]-vw^t-wv^t ;
\]
test against any matrix of Hilbert–Schmidt norm one, then use (3) on the centered quadratic and Cauchy–Schwarz. With \(j=2,3\) arguments free, the squared tensor norm (including output) is \(O(n^{(j+1)/2})\). For the moment term the square equals an expectation of \(\langle X,X'\rangle^{j+1}\) times the fixed linear factors from both samples. Cauchy–Schwarz gives the bound by
\(\mathbb E|\langle X,X'\rangle|^{2(j+1)}\le C\mathbb E|X|^{2(j+1)}\le C n^{j+1}\), by conditioning. The correction terms have the same or smaller order by direct contraction of identity tensors.

Perturb all three arguments by independent Gaussian vectors of covariance \(s_0^2 I\), \(s_0^2=n^{-7/8}\). The expected squared Euclidean displacement of the output is at most
\[
         C\big(s_0^2\log(en)+s_0^4 n^{3/2}+s_0^6 n^2\big)
                   =O(n^{-1/4}).
\]
Indeed terms corresponding to distinct nonempty subsets of perturbed slots are orthogonal in \(L^2\), and each subset contributes its squared tensor norm times the corresponding power of \(s_0\). The map is multilinear on the entire space. Hence for any output in \({\cal T}\) the preimage of the \(n^{-1/16}\)-ball about it has shifted Gaussian probability at least \(1/2\) for large \(n\). Under the centered law of the three perturbations the same set has probability at least \(\frac14\exp(-3/s_0^2)\) by Cauchy–Schwarz, since the likelihood ratio has second moment at most \(\exp(3/s_0^2)\). Disjointness for separated outputs gives a \(4n^{-1/16}\)-net in \({\cal T}\) of size at most \(4\exp(3n^{7/8})\).

For the seminorm \(N(x)=\sup_{y\in{\cal T}}|\langle x,y\rangle|\), the Gaussian maximum estimate on this net plus \(4n^{-1/16}\mathbb E|G|\) gives \(\mathbb E N(G)\le Cn^{7/16}\). By (4), \(\mathbb E N(X)=o(\sqrt n)\). On \(|X|\ge\sqrt n/2\) divide by the length; on the complement use boundedness of \({\cal T}\) and \(s\to1\). Thus \(\mathbb E N(X/|X|)=o(1)\). Testing \(T\) on three copies of \(X/|X|\) and pairing with the same direction proves (5).

## 4. A two-point kernel bound

Define the probability \(\nu\) on the sphere by
\[
 \int b\,d\nu=\frac{\mathbb E_\mu[s^{-1} b(X/|X|)]}{\mathbb E_\mu s^{-1}},
 \qquad d\nu=\frac{r^{n-1}}{\int r^{n-1}\,d\sigma}\,d\sigma
\]
(the second formula is polar integration). With \(\gamma\) in place of \(\mu\) this gives \(\sigma\). Write \(\xi=\nu-\sigma\), \(M_j=\int u^{\otimes j}\,d\xi(u)\), with tensor norms always Hilbert–Schmidt. Let \(R\) be equatorial probability averaging. Polar integration in hyperplanes gives
\[
              p/\bar p-1=R(d\xi/d\sigma),\qquad \bar p=\int p\,d\sigma .
\]
We claim
\[
 \|\Delta p\|_2^2\le C n^2\left(
       \|M_2\|^2+\|M_4\|^2+
       \iint |\langle u,v\rangle|^6\,d|\xi|(u)d|\xi|(v)
                         + e^{-c n}\right).
 \tag{6}
\]

The operator \(R\) is self-adjoint, commutes with rotations and with \(\Delta\), and \(R^2\) has kernel \(b_n(1-z^2)^{-1/2}\), where \(z=\langle u,v\rangle\) and \(0<b_n\le1\) is the normalizing constant. In fact, after two equatorial steps from \(u\), the inner product with \(u\) has the first-coordinate law of a uniform point on \(S^{n-2}\) rather than \(S^{n-1}\); the kernel follows by the ratio of densities. Thus the quadratic form for \(\|\Delta R f\|_2^2\) uses the kernel
\[
          b_n\left((1-z^2)\partial_z^2-(n-1)z\partial_z\right)^2
                             (1-z^2)^{-1/2}.
\]
For large \(n\) the identity holds by integration by parts, first on smooth functions: deleting angular balls of radius \(\eta\) about the two poles gives boundary terms tending to zero since derivatives of order \(i\le3\) grow at most as \(O_n(\eta^{-1-i})\) and the boundary areas are \(O_n(\eta^{n-2})\). The differentiated kernel is absolutely integrable in each variable with a uniform-in-position bound for each such \(n\). By \(L^2\) approximation the identity extends to bounded densities and \(\Delta R f\) exists in \(L^2\) in the weak sense.

The constant, quadratic and quartic Taylor coefficients are \(O(n^2)\); the remainder is bounded by \(C n^2 |z|^6(1-z^2)^{-9/2}\), by Taylor on \([-1/2,1/2]\) and direct differentiation outside. The constant cancels and integrating \(z^j\) against \(\xi\otimes\xi\) gives \(\|M_j\|^2\). To handle the remainder, \(\nu\) has density at most \(C_1^n\) by (2). For \(1-z^2<\eta_0\) the integral of \((1-z^2)^{-9/2}\) against \(|\xi|\otimes|\xi|\) is exponentially small by taking a sufficiently small fixed \(\eta_0>0\): the coordinate density for Haar is at most \(C\sqrt n(1-z^2)^{(n-3)/2}\). Elsewhere the singular factor is bounded. Since \(\bar p\asymp1\), this proves (6).

## 5. First use of the kernel

First \(\|M_2\|=o(n^{-1})\). To test it one need only take a trace-free symmetric matrix \(A\) of Hilbert–Schmidt norm 1, since \(M_2\) has trace zero. Then
\[
 \langle A,M_2\rangle=\frac{\mathbb E_\mu[(s^{-3}-1)X^t A X]}{n\,\mathbb E_\mu s^{-1}},
\]
using isotropy. Here \(\|s^{-3}-1\|_{L^2(\mu)}\le C\sqrt{\log(en)/n}\) by (3) and the small-radius estimate; the quadratic has mean zero and \(L^2\) norm at most \(C\sqrt{\log(en)}\) by (3).

Next \(\|M_4\|^2=o(n^{-2})\). Indeed
\[
     \|M_4\|^2=\iint\langle u,v\rangle^4\,d\nu(u)d\nu(v)
                       -\frac{3}{n(n+2)} .
\]
The double integral times \(n^2\) equals
\[
 \frac{\mathbb E[s^{-1}(s')^{-5}\langle X/|X|,X'\rangle^4]}
                  {(\mathbb E_\mu s^{-1})^2}.
\]
The weights in the numerator tend to 1 in \(L^2\) by §2, while the unweighted fourth power is bounded in \(L^2\) by conditioning. Apply (5). Finally, uniformly in unit \(v\),
\(\int|\langle u,v\rangle|^6 d|\xi|(u)\le C n^{-3}\), by the same negative-moment bounds and one-dimensional moments. We conclude from (6) that
\[
                            \|\Delta p\|_2=o(1).
 \tag{7}
\]

## 6. Integrated support-to-volume estimates

We prove two deterministic estimates for the normalized body \(K/a\). Put \(d=\|\Delta h\|_2\). Then
\[
 \begin{array}{ll}
       t\le C d & \text{if }d\text{ is sufficiently small},\\[2mm]
       \|r-1\|_2\le C\left(\|h-1\|_2+
                    (\sqrt{\delta/n}+\delta)d\right)
                  & \text{if }\delta=\|h-1\|_\infty\le 1/(2n).
 \end{array}
 \tag{8}
\]
The first estimate assumes \(c\le h\le C\) as above. The total variation \(t\) is unchanged by scaling the body and its equal-volume ball together. Also, for the present solutions,
\[
                        d\le C\|\Delta p\|_2.
 \tag{9}
\]
Indeed \(h\) is a constant multiple of \(1/p\) with \(p\) bounded above, below and in Lipschitz norm by §2. The chain rule gives (9), since
\(\||\nabla p|^2\|_2\le C\|\nabla p\|_2\le C\|\Delta p\|_2/\sqrt{n-1}\).
One can first smooth \(p\) by rotations and pass to the weak limit.

To prove (8), first suppose \(h\) smooth of positive curvature. Set
\[
 x=h u+\nabla h,\quad B=\nabla^2 h+(h-1)I,\quad
 W=h\det(I+B),\quad U=h-1+{\rm tr}\,B .
\]
Here \(x\) is the boundary point at normal \(u\), and \(W\) is the cone density relative to the unit ball: for any bounded measurable \(b\),
\[
       \int b(|x|)W\,d\sigma=\int b(r)r^n\,d\sigma .
 \tag{10}
\]
This follows by the surface area formula and the factor \(h/n\) for cone volume. By Urysohn's inequality \(\int W\,d\sigma\le1\), since \(\int h\,d\sigma=1\). Moreover \(\int U\,d\sigma=0\). Spectral expansion and the integrated Bochner formula give
\[
 \|h-1\|_2\le d/(n-1),\quad
 \|\nabla h\|_2\le d/\sqrt{n-1},\quad
 \|\nabla^2 h\|_{L^2({\rm HS})}\le d.
\]
Thus \(\|U\|_2+\|B\|_{L^2({\rm HS})}\le C d\).

We need only a one-sided determinant estimate. For any finite list of \(a_i\ge-1\) with \(S=\sum_i a_i\),
\[
           \prod_i(1+a_i)\ge1+S-C\left(S^2+\sum_i a_i^2\right).
\]
If \(|a_i|\le1/2\) for all \(i\), use \(\log(1+a_i)\ge a_i-C a_i^2\) and \(e^z\ge1+z\). Otherwise the right side is nonpositive for a large absolute \(C\). Apply this to \(h-1\) together with the eigenvalues of \(B\). Since the integral of \(W-1-U\) is nonpositive, its positive part has integral no larger than its negative part, and
\[
                 \|W-1-U\|_1\le C d^2.
 \tag{11}
\]
In particular \(\int W\ge1-Cd^2\), \(\|W-1\|_1\le C(d+d^2)\).

The exterior volume of \(K/a\) outside the unit ball, divided by unit-ball volume, equals
\(\int W(1-|x|^{-n})_+\,d\sigma\) by (10). This is at most
\[
  \|W-1\|_1+n\int (|x|-1)_+\,d\sigma
 \le C(d+d^2)
\]
since \(0\le |x|-h\le C|\nabla h|^2\). Replacing the unit ball by the equal-volume ball costs at most \(Cd^2\) in these volume units, and the normalized body's volume fraction is at least \(1-Cd^2\). This proves the first estimate in (8).

For the second estimate put \(J=|x|-1\). The two radius bounds \(1-\delta\) and \(1+\delta\) imply \(|J|\le\delta\) and \(|\nabla h|^2\le4\delta\). So
\[
   \|J\|_2\le\|h-1\|_2+C\sqrt{\delta/n}\,d.
\]
Now \(r^n\ge c\), and (10)–(11) give
\[
 c\|r-1\|_2^2\le\int J^2 W\,d\sigma
     \le \|J\|_2^2+C\delta\,d\|J\|_2+C\delta^2 d^2.
\]
This proves (8) in the smooth case. For general support functions with \(\Delta h\in L^2\), approximate by averaging over rotations with smooth approximate identities, then taking convex combinations with the constant support 1 of vanishing positive weight. The averages remain support functions of mean 1, have the same bounds, converge uniformly, and their Laplacians converge in \(L^2\). The resulting bodies have positive curvature, the radial functions converge uniformly by the common inradius, and the volumes and symmetric differences converge. Thus both conclusions pass to the limit; no absolute continuity of the original surface area measure has been assumed.

Combining (7)–(9) proves \(t=o(1)\).

## 7. A second pass with the signed discrepancy

We now rule out a sequence with
\[
                   e^{-n^{1/100}}\le t=o(1).
 \tag{12}
\]
Let \(q\) be the least power of 2 at least \(\log(en/t)\), and \(D=q\sqrt{\log(en)}\). Along (12), \(D=O(n^{1/50})\). For a measurable scalar \(F\), write \(\|F\|_{p,*}\) for its \(L^p\) norm under the probability \(|\mu-\gamma|/(2t)\). Hölder gives for fixed \(p\ge1\)
\[
             \|F\|_{p,*}\le C_p\max_{\tau=\mu,\gamma}\|F\|_{pq,\tau},
 \tag{13}
\]
using \(t^{-1/q}\le e\). In fact any fixed multiple of \(q\) needed below may be rounded up to a power of 2.

The radius \(R_0\) of the equal-volume ball satisfies
\[
           |R_0/\sqrt n-1|\le C\sqrt{\log(en)/n}.
 \tag{14}
\]
Indeed (3) for \(|X|^2\) puts at least \(3/4\) of \(\mu\) within this relative distance of \(\sqrt n\); the same interval has \(\gamma\)-probability at least \(1/2\). Under \(\gamma\) the radius lies in \([(1-C/n)R_0,R_0]\) with probability at least \(3/4\), proving (14).

We record the moment bounds used below. For \(\tau=\mu,\gamma\), and powers of two \(b\ge2\),
\[
             \|g-\mathbb E_\tau g\|_{b,\tau}
               \le C b\sqrt{\log(en)}\ \||\nabla g|\|_{b,\tau}.
 \tag{15}
\]
For \(\gamma\), (3) at the base step holds up to an absolute factor by scaling. Apply it to the \(b/2\)-th absolute power of the centered function and use Hölder. If \(A,A_0\) denote the centered \(L^b,L^{b/2}\) norms, then
\(A^b-A_0^b\ge A^{b-2}(A^2-A_0^2)\); the resulting bounds on squared-norm increments sum over dyadic exponents, proving (15).

In detail, for a symmetric tensor \(A\) of norm one let \(P_A(x)=\langle A,x^{\otimes j}\rangle\). With \({\rm tr}(A)=0\) when \(j=2\), we obtain for \(b\le 16q\) dyadic
\[
 \begin{array}{ll}
 j=2:& \mathbb E_\tau P_A=0,\qquad
                     \|P_A\|_{b,\tau}\le C D^2,\\
 j=4:& |\mathbb E_\tau P_A|\le C n,\qquad
                     \|P_A-\mathbb E_\tau P_A\|_{b,\tau}\le C\sqrt n\,D^4 .
 \end{array}
 \tag{16}
\]
Indeed, define \(A_i=(\sum_\alpha \|\partial_\alpha P_A\|_{b,\tau}^2)^{1/2}\), summing over ordered \(i\)-fold derivatives. Then
\[
   A_i\le\|\mathbb E_\tau\nabla^i P_A\|_{\rm HS}+C D A_{i+1},
 \quad
   \|P_A-\mathbb E_\tau P_A\|_{b,\tau}\le C D A_1.
\]
Odd derivatives have zero mean, \(A_j=j!\), and for \(j=4\) the mean Hessian has norm at most \(C\sqrt n\), by contracting two indices against a bounded multiple of the identity. The fourth-order mean is bounded by \(\|\mathbb E_\tau x^{\otimes4}\|_{\rm HS}\le Cn\) by the independent-copy estimate in §3. This proves (16) without any dimension factor for the component count. Also (14)–(15) imply
\(\|s-1\|_{b,\tau}\le C D/\sqrt n\), since \(s\) is \(1/\sqrt n\)-Lipschitz and its expectation has the required bound by §2 and (14).

We show
\[
 \|M_2\|+\|M_4\|\le C t n^{-3/2}D^5,\qquad
 \iint|\langle u,v\rangle|^6\,d|\xi|(u)d|\xi|(v)
                              \le C t^2 q^6 n^{-3}.
 \tag{17}
\]
On \(s\ge c_*\), fixed negative powers of \(s\) are bounded and differ from 1 by at most \(C|s-1|\). The part \(s<c_*\) can be omitted in all the following fixed-moment integrals at exponentially small cost, by §2 and (12); this applies also under the starred law by dividing by \(2t\), and for \(|P_A|\le |x|^j\). In particular with \(a_\tau=\mathbb E_\tau s^{-1}\asymp1\),
\[
                     |a_\mu-a_\gamma|\le C t D/\sqrt n
\]
by subtracting 1 and using (13). For the tensor bounds, test against symmetric tensors of norm one, trace-free for \(j=2\). The required pairing is \(n^{-j/2}\) times the difference under \(\mu,\gamma\) of
\[
                    a_\tau^{-1}\mathbb E_\tau[s^{-j-1}P_A(x)] .
\]
For \(j=2\) both unweighted expectations vanish, as does the weighted expectation under \(\gamma\). Subtracting 1 from \(s^{-3}\) thus bounds the numerator difference by \(C t D^3/\sqrt n\), by (13), (16) and Cauchy–Schwarz. For \(j=4\) the **unweighted** mean difference \(d_A\) in absolute value satisfies
\[
             d_A\le 2t\big(C\sqrt n\,D^4+d_A\big)
\]
by subtracting the mean for \(\gamma\), using (13) and centering under each law in (16). Since \(t=o(1)\), absorb the last term. Subtracting 1 from \(s^{-5}\) in the remaining signed integral costs at most \(C t(D/\sqrt n)(n+\sqrt n\,D^4)\); the normalization difference costs \(O(t\sqrt n\,D)\) by (16) and the denominator estimate. This proves both tensor bounds in (17).

Finally, the total variation measure of the difference of the weighted angular laws is bounded by the angular pushforward of
\[
         C s^{-1}|d\mu-d\gamma|+ C |a_\mu-a_\gamma|s^{-1}\,d\gamma .
\]
It has mass \(O(t)\). Against \(|\langle u,v\rangle|^6\) for fixed unit \(v\), the first term gives \(O(t q^6 n^{-3})\) by (13) and the one-dimensional exponential tails, and the second gives at most this by radial symmetry. This proves (17). Inserting these bounds in (6) gives
\[
           \|\Delta p\|_2\le C t n^{-1/2}D^5+O(e^{-c n})=o(t).
\]
Equations (8)–(9) now contradict (12).

## 8. Closing the very small regime

It remains to rule out nonballs with \(0<t<e^{-n^{1/100}}\). Projection does not increase total variation. The one-dimensional densities in §2 and those for \(\gamma\) are uniformly Lipschitz near zero by (2) and the ball formula. Comparing interval probabilities on \([-\sqrt t,\sqrt t]\) and dividing by the length therefore gives
\[
          \sup_u |p(u)-p_{\rm ball}(0)|\le C\sqrt t .
\]
Since \(h\) is proportional to \(1/p\) and has mean 1, we get \(\delta=\|h-1\|_\infty\le C\sqrt t\), and \(\|r-1\|_\infty\le\delta\). In particular \(n\delta\to0\).

Let \(b=\|r-1\|_2\), \(f=r^{n-1}\), \(m=n-1\), and \(P_\ell\) denote spherical harmonic projection to degree \(\ell\). Then
\[
      \|f-1\|_2\le Cnb,\qquad
      \|P_2 f\|_2\le C n\delta b .
 \tag{18}
\]
Indeed scalar covariance gives \(P_2(r^{n+2})=0\) by polar integration. Subtract \(\frac{n-1}{n+2}r^{n+2}\) from \(f\); the derivative in the scalar radius \(z\) of the resulting expression is \((n-1)z^{n-2}(1-z^3)\), bounded by \(Cn\delta\) in this interval. Constants vanish under \(P_2\).

For clarity, on even degree \(\ell\) the eigenvalue of \(R\) is
\[
 \eta_\ell=(-1)^{\ell/2}
       \prod_{i=0}^{\ell/2-1}\frac{2i+1}{n-1+2i},
 \qquad -\Delta\ \text{has eigenvalue }\lambda_\ell=\ell(\ell+n-2).
\]
This follows by averaging a harmonic about the pole and evaluating the normalized zonal Gegenbauer polynomial at 0 (or expanding \((1-2zt+t^2)^{-(n-2)/2}\) at \(z=0,1\)). For \(\ell\ge4\) even and large \(n\), \(|\eta_\ell|\le C/n^2\) and \(\lambda_\ell|\eta_\ell|\le C/n\). The latter sequence decreases from \(\ell=4\): the successive ratio is
\[
      \frac{(\ell+2)(\ell+n)(\ell+1)}
               {\ell(\ell+n-2)(\ell+n-1)}\le1
\]
for \(n\) large and \(\ell\ge4\), by expansion. At degree 2 the respective bounds are \(C/n,C\). Since \(p/\bar p=Rf/\int f\), \(\int f\to1\), (18) yields
\[
     \|p-\bar p\|_2\le C(n^{-1}+\delta)b,\qquad
     \|\Delta p\|_2\le C(1+n\delta)b.
\]
Taking the reciprocal and normalizing to mean 1 gives the same first bound for \(\|h-1\|_2\); use (9) for \(d\). Thus the second inequality in (8) gives
\[
       b\le C\left(n^{-1}+\delta+
                 (\sqrt{\delta/n}+\delta)(1+n\delta)\right)b .
\]
For large \(n\) the coefficient is less than one, forcing \(b=0\) and a ball. As \(t=0\) also means exact agreement of the convex bodies, this excludes every sequence of nonellipsoidal solutions with dimensions tending to infinity, proving the theorem.
