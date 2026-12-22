# The first Slepian-zero bridge-like path is not Markov

Research draft, 17 December 2026. Targeted internal proof and literature audit completed 22 December 2026; see S0912 in the review ledger. No external refereeing. Companion to [the first-window singularity theorem](PROOF.md).

For a standard Brownian motion \(B\), set \(F=\inf\{t\ge0:B_{t+1}=B_t\}\) and \(X(u)=B_{F+u}-B_F\), \(0\le u\le1\). Then \(X\) is **not Markov**, even allowing time-inhomogeneous transition laws. This is separate from whether it is a semimartingale. In fact, on \(C([0,1])\), the laws of
\[
 Y_\epsilon(u)=\epsilon^{-1/2}X(1-\epsilon u),\qquad 0\le u\le1,
\]
converge in **total variation** as \(\epsilon\downarrow0\) to that of
\[
 Y(u)=\frac{W(u)+\xi R(u)}{\sqrt2},
 \tag{1}
\]
where \(W\) is standard Brownian motion, \(R\) is an independent \(\mathrm{BES}(3)\) process started at zero, and \(\xi\) is a fair sign independent of \(W,R\).

## 1. A total variation terminal tangent

On a deterministic block \((a,b)\) of length \(h<1\), use the notation \(D,A,C,\tau\) and reference probability from the singularity proof. In particular \(D=S_a\), the original block-variable law and reference are equivalent, and on the event \(a<F<b\) we have \(F=a+\tau\). Under the reference, on \(0<\tau<h\) and conditional on \(D=d,\tau=t\), the reversed portion
\[
 Z(u)=(t/2)^{-1/2}\big(C_{t-u t/2}-C_t\big),\quad 0\le u\le1,
\]
has a law absolutely continuous relative to \(\mu_{\operatorname{sgn}(d)}\), where \(\mu_\sigma\) is the law of \((W+\sigma R)/\sqrt2\) on the unit interval. This is exactly the short-interval Bessel-bridge absolute continuity from the singularity proof, with an independent reversed Brownian motion, followed by Brownian/Bessel scaling.

The law of \((D,\tau,Z)\) under the original probability conditioned on \(a<F<b\) is absolutely continuous relative to its reference law conditioned on \(0<\tau<h\). Indeed the original conditioning only restricts a pushforward of the original block law; equivalence with the reference block law holds before that restriction. Thus on disintegrating in \((D,\tau)\), the conditional law of \(Z\) under that original selection is itself absolutely continuous relative to the corresponding \(\mu_{\operatorname{sgn}(d)}\), for almost every selected pair \((d,t)\). This follows from the conditional Radon–Nikodym formula for two laws dominated one by the other on a standard Borel product.

Here is why any such change of law disappears in total variation for the rescaled germ. For each \(\sigma=\pm1\), \(\mu_\sigma\) has trivial initial germ: its path is a function at each time of four independent Brownian coordinates up to that time, so the germ is contained in their Blumenthal-trivial germ. For any density \(L\) relative to \(\mu_\sigma\), the restriction of the new law to the path up to time \(\lambda\) differs from the reference restriction by
\[
 \frac12\,\mathbb E_{\mu_\sigma}
 \big|\mathbb E_{\mu_\sigma}(L\mid{\cal F}^Z_\lambda)-1\big|
 \ \longrightarrow\ 0
 \qquad (\lambda\downarrow0)
\]
in total variation, by reverse martingale convergence. Scaling this shortened path back to unit window cannot increase total variation, and the scaled reference law is exactly \(\mu_\sigma\) by self-similarity. For each selected \((d,t)\), once \(2\epsilon/t\le1\), our path \(Y_\epsilon\) is the rescaling of \(Z\) at \(\lambda=2\epsilon/t\). It therefore has limit \(\mu_{\operatorname{sgn}(d)}\) in conditional total variation at almost every such fixed pair. The total variation differences are bounded by 1, so integrating in the selected parameters proves convergence to the corresponding sign mixture on this block. (One may take the supremum defining total variation over a countable generating algebra of path space to ensure measurability.)

Use a countable disjoint deterministic block cover as in the semimartingale proof; \(F\) being almost surely finite and not at deterministic endpoints suffices. Another bounded-convergence step gives the same convergence for the full law. On every selected block \(\operatorname{sgn}(D)=\operatorname{sgn}(S_0)\); this sign is fair by symmetry of \(S_0\). Hence the limit is (1).

## 2. The terminal tangent is not Markov, and total variation is strong enough

Fix any \(0<t<t+s\le1\). The sign \(\xi\) is measurable from the past path of \(Y\) up to \(t\), since the logarithmic occupation statistic near zero from the singularity proof gives \(3/4+1/(2\pi)\) or its complement, according to the sign. Nevertheless the conditional laws of \(Y_t\) given \(\xi=+1\) and \(\xi=-1\) have everywhere positive densities on \(\mathbb R\): each is the convolution of a nondegenerate Gaussian and the corresponding signed radial variable, with the same positive rescaling.

Realize \(R\) as the norm of an independent 3-dimensional Brownian motion. Given the full Brownian-coordinate past at time \(t\) and the sign, the conditional mean increment is
\[
 \mathbb E[Y_{t+s}-Y_t\mid\text{coordinate past},\xi]
    = \frac{\xi}{\sqrt2}
       \big(\mathbb E\|R_t e_1+\sqrt s\,N\|-R_t\big),
\]
where \(N\) is a standard three-dimensional Gaussian. For \(s>0\) the expression in parentheses is strictly positive at every \(R_t\): \(\|x\|\ge x\cdot e_1\) pointwise, strictly with positive probability (indeed almost surely outside the axis) for \(x=R_t e_1+\sqrt s\,N\). Taking the conditional expectation in \((Y_t,\xi)\), the mean increment has strictly positive sign for \(\xi=+1\) and strictly negative sign for \(\xi=-1\). Since the two laws of \(Y_t\) are equivalent and \(\xi\) is past measurable, this contradicts independence of the past path and \(Y_{t+s}\) given \(Y_t\). Thus the tangent law is not Markov.

For standard Borel variables \(A,C,B\), conditional independence of \(A,B\) given \(C\) is closed under total variation convergence of their joint laws. To see this, for a law \(\nu\) write \(\Pi(\nu)=\nu_C(d c)\nu_{A\mid c}(d a)\nu_{B\mid c}(d b)\). If \(\nu_n\to\nu\) in total variation, first replace the marginal \((\nu_n)_C\) in \(\Pi(\nu_n)\) by \(\nu_C\) at a cost at most \(\|(\nu_n)_C-\nu_C\|_{\rm TV}\), using arbitrary conditional kernels on null fibers. Replacing each remaining kernel costs its total variation difference integrated against \(\nu_C\). For example the \(A\)-cost is \(\|\nu_C(\nu_n)_{A\mid C}-\nu_{C,A}\|_{\rm TV}\), bounded by the marginal-\(C\) error plus \(\|(\nu_n)_{C,A}-\nu_{C,A}\|_{\rm TV}\). The analogous bound holds for \(B\). Thus \(\Pi(\nu_n)\to\Pi(\nu)\), and if \(\nu_n=\Pi(\nu_n)\) then \(\nu=\Pi(\nu)\).

If \(X\) were Markov, its past and future paths would be conditionally independent given its value at every deterministic intermediate time (extend the finite-dimensional Markov identity to path sigma fields by cylinders). Reversal on a bounded deterministic interval, scaling, and a deterministic clock change therefore make the past path of each \(Y_\epsilon\) and \(Y_\epsilon(t+s)\) conditionally independent given \(Y_\epsilon(t)\). Total variation convergence on continuous path space gives total variation convergence for this standard Borel triple, whose limiting independence contradicts (1). Hence \(X\) is not Markov.

The status of the Markov property was explicitly left uncertain on p. 2 of [Pitman–Tang (2015)](https://projecteuclid.org/journals/electronic-journal-of-probability/volume-20/issue-none/The-Slepian-zero-set-and-Brownian-bridge-embedded-in-Brownian/10.1214/EJP.v20-3911.pdf#page=2). Earlier first-passage/Bessel decompositions of the scalar Slepian process do not decide this property of the moving-window path.