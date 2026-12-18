# A Schlicht exit tail can oscillate between different Hardy powers

There are fixed Schlicht domains \(U,W\) with \(H(W)=1/2< H(U)=1\), but
\[
 \liminf_{t\to\infty}\frac{\mathbb P(T_W>t)}{\mathbb P(T_U>t)}=0,
 \qquad
 \limsup_{t\to\infty}\frac{\mathbb P(T_W>t)}{\mathbb P(T_U>t)}=\infty .
\tag{1}
\]
Indeed the logarithmic survival exponent of \(W\) has liminf \(1/2\) and limsup \(2\). This disproves the **unrestricted** replacement of limsup by a limit suggested after [Betsakos–Boudabra–Markowsky 2020 v1, Proposition 1, p.3](https://arxiv.org/pdf/2001.08331#page=3) and restated after [BBM, *On the Duration of Stays*, Theorem B](https://arxiv.org/pdf/2105.08216#page=3). The formal 2020 Conjectures 1–2 have a spiral-like hypothesis on \(W\): this counterexample does **not** apply to them. The separate spiral-like endpoint proof is affirmative. [Markowsky–McDonald (2026), §5](https://link.springer.com/article/10.1007/s40315-026-00615-9) use successively widening wedge layers to construct domains with finite critical moment; they do not alternate distant narrowing blocks, provide the logarithmic limsup claimed here, or address (1). Searches around those exact conjecture phrases and recent follow-ups found no overlap with the oscillatory example.

Take Brownian motion with variance \(t\) in each coordinate. Work initially before normalizing conformal radii. Use \(U=\{(x,y):x>-1,\ y>-1\}\) with start zero. Independence and one-dimensional reflection give \(\mathbb P(T_U>t)\asymp t^{-1}\), hence \(H(U)=1\). Let \(a_1\ge16\) and \(a_{j+1}=\exp(a_j^3)\). Write \(r_j=2a_j,\ R_j=a_{j+1}/2\). Choose a continuous (or smooth) aperture function \(\theta:[0,\infty)\to[\pi/4,\pi]\) that equals \(\pi\) on \([r_j,R_j]\) for odd \(j\), and \(\pi/4\) on those intervals for even \(j\); interpolate in the gaps. Put
\[
 W=B(0,2)\cup\{r e^{i\varphi}:r>0,\ |\varphi|<\theta(r)/2\}.
\]
It is open and connected, because one can rotate within a radial slice to the positive axis and then enter the inner disk. The complement is connected in the sphere: outside the domain one can rotate at fixed radius within the complementary arc to the negative axis and follow it to infinity. Hence \(W\) is simply connected. It contains the centered infinite sector of total angle \(\pi/4\) on the positive axis, and it lies in the half-plane \(\{\operatorname{Re}z>-2\}\). The half-plane reflection upper gives \(P(T_W>t)\le C t^{-1/2}\). The fixed narrow sector lower gives \(P(T_W>t)\ge c t^{-2}\) for all large \(t\), by positive transfer from zero to an interior ball and the sector arc argument from the spiral-like note (or classical wedge survival).

For a **wide block** set \(r=r_j,\ R=R_j\), and take \(t=R\). There is a fixed \(\eta>0\) such that the tube of radius \(\eta\) around the segment from zero to \(2r\) lies inside \(W\). Near zero use the disk; beyond a fixed distance on the positive axis use the contained narrow sector. Brownian motion has probability at least \(c\exp(-Cr^2)\) to follow this straight line over one time unit within the tube and finish within \(\eta\) of \(2r\). This follows directly by Cameron–Martin translation of the positive probability event of staying within \(\eta\) of zero throughout that unit interval (the exponential density there costs at most \(\exp(-2r^2-2r\eta)\)). Now \(W\supset\{\operatorname{Re}z>r\}\cap B(0,R)\) on this wide block. Uniformly from the indicated endpoint ball, reflection gives probability at least \(c r/\sqrt R\) to stay in the indicated half-plane for time \(R\), as \(r/\sqrt R\to0\). From the same starts the probability to exit \(B(0,R)\) in time \(R\) is \(O(e^{-cR})\) by one-coordinate reflection and the Gaussian tail bound. Subtracting this gives at least \(c' r/\sqrt R\) for staying in their intersection. The Markov property yields
\[
                  P(T_W>R)\ge c e^{-Cr^2}\,rR^{-1/2}=R^{-1/2-o(1)}
\]
along wide blocks, since \(r_j^2=o(\log R_j)\). Together with the uniform half-plane upper, this proves \(H(W)=1/2\): smaller powers are integrable, and for any \(p>1/2\) the quantity \(R_j^p P(T_W>R_j)\) is unbounded along odd indices.

For a **narrow block** use the same notation and \(t=R\). Within \(B(0,R)\), \(W\) is contained in the union of \(B(0,r)\) and the positive-axis sector of opening \(\pi/4\). This union lies in the same narrow sector translated left by \(c_0r\), where \(c_0>1+1/\tan(\pi/8)\): this translated sector contains the disk and the original sector. Thus survival beyond \(R\) implies either survival of that translated sector beyond \(R\), or exit from \(B(0,R)\) in time \(R\), the latter with probability \(O(e^{-cR})\).

For the sector estimate, take a circle of radius \(\rho=\sqrt R/\log R\) about the translated vertex, so \(c_0r<\rho/2\) for large \(j\). If Brownian motion survives in the sector to time \(R\), either it hits this circle before the sides, or it stays inside the circle through time \(R\). The first probability is at most \(C(c_0r/\rho)^4\): the fourth power maps the truncated translated wedge to a right half-disk, and the harmonic measure of the semicircle from the positive axis at small relative radius \(s\) is \(O(s)\) (odd Poisson reflection across the diameter). Staying in the radius-\(\rho\) disk for time \(R\) has probability at most \(C e^{-cR/\rho^2}\), by splitting into intervals of length \(\rho^2\) and using a uniform positive probability of displacement \(>2\rho\) in each. Consequently, for even indices,
\[
             P(T_W>R_j)\le C r_j^4(\log R_j)^4 R_j^{-2}
                              + C e^{-c\log^2 R_j}+ C e^{-c R_j}
                         =R_j^{-2+o(1)}.
\]
This gives the asserted limsup logarithmic survival exponent by the uniform narrow-sector lower. Comparing with \(U\)'s \(t^{-1}\) tail proves (1), with opposite subsequences. Normalizing each domain by its own positive conformal radius at zero gives Schlicht domains. These scalings only multiply exit times by fixed factors. The \(W\) subsequences are rescaled accordingly, and the comparison estimate for \(U\) remains valid at those rescaled times, so (1) and the index conclusions are unchanged.
