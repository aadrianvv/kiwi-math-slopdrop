# The resonant parameter window for Zudilin's B-polynomial zeros

Research companion, December 18, 2026. [Long–Dai–Li–Wang (2020), §1, equations (2)–(3)](https://userweb.ucs.louisiana.edu/~xxw6637/papers/SAPM2020.pdf#page=2) already give the two-branch Darboux asymptotic **away from resonance**, by their second continuous dual Hahn identification. In their equation (3) set \(ix=-\alpha/2\) and \((a,b,c)=(t,\omega t,\omega^2t)+(\alpha/2,\alpha/2,\alpha/2)\), and divide by \((n!)^2\). This gives exactly the two leading terms in (1) below. Equations (2)–(3) exclude \(2ix\in\mathbb Z\); the discussion just after (3) already notes that coincident powers can generate a logarithmic term. Their later Riemann–Hilbert asymptotics assume positive-real-part continuous dual Hahn parameters in the orthogonality weight; our configuration at \(\alpha=0\) has sum of real parts zero. The new scope here is the logarithmic parameter window at this resonance, its finite part, and the root displacements. The ordinary fixed-parameter laws are included as context, not as separate novelty claims.

Write \(x=t^3,\ \omega=e^{2\pi i/3}\), and \(G_\alpha(x)=\prod_{\ell=0}^{2}\Gamma(\alpha+\omega^\ell t)^{-1}\), an entire function of \(x\) by invariance under \(t\mapsto\omega t\). Let \(H(x)=\partial_\alpha G_\alpha(x)|_{\alpha=0}\) and
\[
 C(\delta)=\frac{e^{2\delta}-e^\delta}{\delta},\qquad C(0)=1 .
\]
In the formulas below use \(B_n^\alpha\) also as a polynomial in \(x\) via this same convention.

**Theorem.** Locally uniformly in \(x\), for every fixed \(0<\epsilon<1/4\),
\[
 n^2 B_n^0=G_0\log n+H-2\gamma G_0+O(n^{-1+2\epsilon}).
\]
For every real sequence \(\delta_n=\alpha_n\log n\to\delta\in\mathbb R\), \(n^2B_n^{\alpha_n}/\log n\to C(\delta)G_0\). List the roots in decreasing order \(x_{n,0}>x_{n,1}>\cdots\) for all large \(n\). For fixed \(j\ge1\), and for the first root as long as \(\alpha_n\ne0\),
\[
 \begin{split}
 x_{n,j}&=-j^3-\frac{3j^2 e^{2\delta}}{C(\delta)\log n}
                    +o((\log n)^{-1}),\\
 x_{n,0}&=-\frac{e^{2\delta}\alpha_n^2}{C(\delta)\log n}(1+o(1)).
 \end{split}
\]
When \(\alpha_n=0\) the first root is exactly zero. There is no lower bound on the rate at which a nonzero \(\alpha_n\) can approach zero.

## 1. Uniform transfer and coalescence

The Pochhammer sum defining \(B_n^\alpha\), with \((\alpha-t+k)_{n-k}=\Gamma(n+\alpha-t)/\Gamma(\alpha-t+k)\), gives for \(n\) large on compact sets
\[
 B_n^\alpha(t)=\frac{\Gamma(n+\alpha-t)}{\Gamma(n+1)}
 [z^n] (1-z)^{-\alpha-t}
       \frac{{}_2F_1(\omega t,\omega^2t;\alpha-t;z)}{\Gamma(\alpha-t)} .
\]
The ratio in the coefficient is the regularized hypergeometric function; the identity initially holds away from gamma singularities and continues analytically. Gauss's connection at \(z=1\) writes the function inside the coefficient as a sum of two terms, with respective exponents \(-\alpha-t\) and \(-t\) in \(1-z\). Their leading amplitudes are
\[
 \frac{\Gamma(\alpha)}{\Gamma(\alpha+\omega t)\Gamma(\alpha+\omega^2t)}
 \quad\text{and}\quad
 \frac{\Gamma(-\alpha)}{\Gamma(\omega t)\Gamma(\omega^2t)} .
\]
For \(\alpha\) on a compact set avoiding the integers and \(t\) on a compact set, the analytic tails at \(z=1\) are uniformly \(O(1-z)\) relative to the corresponding powers, with no need to divide by either amplitude. This follows from the two connection series, whose lower parameters are \(1-\alpha\) and \(1+\alpha\), respectively. The expansions hold in a fixed slit neighborhood, with the principal powers fixed by the analytic branch at \(z=0\).

For explicit uniformity of the [Flajolet–Odlyzko transfer](https://algo.inria.fr/flajolet/Publications/FlOd90b.pdf), a remainder bounded by \(C|1-z|^{1-\Re\beta}\) contributes \(O(n^{\Re\beta-2})\) to its coefficient. Use a small arc about \(1\) of radius \(n^{-1}\), two rays \(z=1+r e^{\pm i\phi}\) with \(0<\phi<\pi/2\), and a fixed outer portion of modulus \(>1\). Along the rays, \(|z|^{-n-1}\le C e^{-cnr}\); integrating after \(r\mapsto r/n\) gives the asserted bound, uniformly for bounded \(\beta\). The outer contribution is exponentially small and the small arc gives the same power. For the leading powers use the exact coefficients \((\beta)_n/n!\) and the uniform gamma ratio, also at zeros of \(1/\Gamma(\beta)\) by continuation. Multiplying by the prefactor above gives the compact-uniform version of the known off-resonance asymptotic:
\[
 B_n^\alpha=n^{2\alpha-2}\Gamma(\alpha)G_\alpha
             +n^{\alpha-2}\Gamma(-\alpha)G_0
             +O(n^{2\Re\alpha-3}+n^{\Re\alpha-3}). \tag{1}
\]
Uniformity on \(t\)-disks gives the stated corresponding uniformity on \(x\)-disks.

On \(|\alpha|=\epsilon\) the error for \(n^2 B_n^\alpha\) is \(O(n^{-1+2\epsilon})\). The sum of the two leading terms after multiplication by \(n^2\) is analytic throughout the disk: the residues at \(\alpha=0\) cancel. Since \(B_n^\alpha\) is polynomial in \(\alpha\), the maximum-modulus principle extends the same bound to the whole disk. Expanding the removable singularity gives the asserted logarithmic term and finite part. More precisely, for bounded \(\delta_n=\alpha_n\log n\) the expansion is
\[
 n^2 B_n^{\alpha_n}
 = C(\delta_n)G_0\log n+e^{2\delta_n}H
       -\gamma(e^{2\delta_n}+e^{\delta_n})G_0+o(1) . \tag{2}
\]
Indeed \((n^{2\alpha}-n^\alpha)/\alpha = C(\alpha\log n)\log n\) exactly, with a removable value at zero, and Taylor remainders of the gamma factors and \(G_\alpha\) after the canceled poles are \(O(|\alpha|)\) on this window.

## 2. Root interpretation

The gamma product gives \(G_0(x)=x\prod_{k\ge1}(1+x/k^3)\). Thus its zeros are simple and exactly \(0,-1,-8,-27,\ldots\). Uniform convergence in (2), Rouché on small disjoint circles, and the [prior nonpositive root location recalled in the bulk companion](zudilin-B-varying-parameter-cubic-zero-law.md) show that for every fixed \(j\) the corresponding ordered root tends to \(-j^3\). To rule out extra roots between these circles one may use a larger circle centered at zero with radius strictly between \({j^3}\) and \((j+1)^3\); uniform convergence and Rouché fix its total count. This argument uses only the previously known real root location; the exceptional simplicity result in the bulk companion further ensures all roots are simple. For \(j\ge1\), the zero of \(G_\alpha\) through \(-j^3\) moves exactly along \(-(j+\alpha)^3\), so \(H(-j^3)=3j^2 G'_0(-j^3)\). Evaluating (2) at \(x_{n,j}\), dividing by \(G'_0(-j^3)\), and using the convergence of this root first gives \(x_{n,j}+j^3=O((\log n)^{-1})\), then gives the stated coefficient.

At \(x=0\), use the exact Pochhammer value \(B_n^\alpha(0)=((\alpha)_n/n!)^2\), not the absolute error in (2). Uniformly for nonzero \(\alpha_n\to0\) with bounded \(\delta_n\), the gamma ratio gives \(n^2 B_n^{\alpha_n}(0)\sim e^{2\delta_n}\alpha_n^2\). By analytic differentiation of the normalized limit, the derivative of \(n^2 B_n^{\alpha_n}\) at intermediate real points between \(0\) and the converging first root is asymptotic to \(C(\delta)\log n\), since \(G'_0(0)=1\). The mean-value theorem proves the asserted first-root asymptotic at arbitrarily small nonzero \(\alpha_n\).

For context, the already known off-resonance law (1) gives the leading entire limit for fixed \(\alpha>0\) after normalizing by \(B_n^\alpha(0)\):
\[
 \Gamma(\alpha)^3G_\alpha(x)=\prod_{j\ge0}(1+x/(\alpha+j)^3).
\]
The case \(\alpha=1\) is Zudilin's original product. For fixed \(\alpha<0\), \(n^{2-\alpha}B_n^\alpha\to\Gamma(-\alpha)G_0\). These leading limits extend across nonzero integer \(\alpha\) by applying the same maximum-modulus principle to \(n^{2-2\alpha}B_n^\alpha-\Gamma(\alpha)G_\alpha\) on a small disk in \(\Re\alpha>0\), or to \(n^{2-\alpha}B_n^\alpha-\Gamma(-\alpha)G_0\) in \(\Re\alpha<0\). On the corresponding boundary the other term in (1) tends to zero uniformly. As an immediate zero interpretation of the fixed negative noninteger regime, the first root is asymptotic to \(-n^\alpha/(\Gamma(\alpha)^2\Gamma(-\alpha))\), from the exact value at zero and the limiting derivative. This is not the coalescing-parameter assertion above.
