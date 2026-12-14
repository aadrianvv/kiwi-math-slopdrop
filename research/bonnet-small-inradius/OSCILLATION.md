# Small-cell conditioning need not converge, even allowing degenerate shapes

Research draft, 14 December 2026. Proposed proof, not peer reviewed.

For [Bonnet's Q1 and Q2](https://arxiv.org/pdf/1702.01964#page=2),
a negative answer to minimality is different from nonexistence
of a count limit. Escape from the space of full-dimensional shapes
is likewise different from nonconvergence in its compactification.
Here both kinds of nonconvergence occur together, in dimension
three, for a single continuous, increasing, motion-invariant
homogeneous size $S$.

**Example.** For the stationary Poisson hyperplane mosaic and
size below, the typical cell $Z$ has minimum facet count five and
$$
  \limsup_{a\downarrow0}\Pr(F=5\mid S(Z)<a)=1,\qquad
  \liminf_{a\downarrow0}\Pr(F=5\mid S(Z)<a)<1 .
$$
The centered shape divided by its $\Phi$-content has **no**
conditional weak limit, even in Hausdorff distance admitting
lower-dimensional limits. One can use the Steiner point as center.
This answers the existence issue negatively in general, not for
the particular intrinsic-volume sizes treated separately.

## 1. A product model

Take the product of a stationary isotropic planar Poisson line
mosaic of intensity one (in Bonnet's convention) and independent
intervals of the stationary rate-one Poisson point process on the
vertical axis. Equivalently the plane process in dimension three
has intensity three and directional law
$$
        \tfrac13\sigma_{\rm eq}+\tfrac13\delta_{e_3}
                         +\tfrac13\delta_{-e_3},
$$
where $\sigma_{\rm eq}$ is uniform probability on the equator.
Up to translation the **typical** cell is
$Z=P\times[0,L]$ with $P$ the typical planar cell and $L$ an
independent rate-one exponential. Indeed count products by their
component centers in a product window, using the left endpoint
for each interval. Independence factors the intensity formula
into the two typical laws, the interval law being the next gap at
a Poisson point by the Poisson Palm formula.

Write $\rho,D_P,N$ for inradius, diameter and edge count of $P$.
Then the inradius, diameter and facet count of $Z$ are
$$
 r=\min(\rho,L/2),\qquad D=(D_P^2+L^2)^{1/2},\qquad F=N+2.
$$
Both $N=3$ and $N>3$ have positive probability: e.g. prescribe
three or four lines in small neighborhoods of the sides of an
enclosing regular triangle or square and no others hitting a
slightly larger ball. The zero-cell event has positive probability,
hence so does the corresponding count event for the typical cell
by volume bias.

We use the classical exponential law $\rho\sim\operatorname{Exp}(1)$
(see [Bonnet, p. 20](https://arxiv.org/pdf/1702.01964#page=20)
or [the inball representation](PROOF.md)), and two facts:
$$
        \mathbb E[1/D_P]=\infty,\qquad
        \mathbb E[\mathbf1_{\{N>3\}}/\rho]<\infty .                 \tag{1}
$$
For the first, planar $\Phi_2(P)$ is comparable to diameter by
testing on diameter segments, and conditionally on $N=3$ it is
rate-one exponential by
[Bonnet's complementary theorem](https://arxiv.org/pdf/1702.01964#page=7).
For the second, [Bonnet's Theorem 4.3](https://arxiv.org/pdf/1702.01964#page=18)
applied to the isotropic planar law gives
$\Pr(N>3,\rho<x)=O(x^2\log(1/x))$ after multiplying the conditional
bound by the inradius probability. This implies the claimed
integrability.

We will also use $\mathbb E[D^7]<\infty$. Indeed $N$ has a finite
exponential moment by sending the threshold to infinity in
[the finite-plane bound (1)](FINITE.md). Conditionally on $N$,
$\Phi_2(P)$ has Gamma law with shape $N-2$ and rate one, so its
seventh moment is a polynomial in $N$.

## 2. The size

Let $f(0)=0$. Take $f$ continuous piecewise linear of slope one
on $[0,1]$ and of slopes alternating between $1$ and $1/2$ on
$[2^k,2^{k+1}]$ for $k=0,1,\ldots$, starting with slope one.
Define on all full-dimensional convex bodies
$$
 S(K)=D(K)\exp\{-f(\log(D(K)/r(K)))\}.
$$
This is continuous, motion invariant and homogeneous of degree one.
It is nondecreasing separately in diameter and inradius since
the slopes are between zero and one. It is positive on full-dimensional bodies and satisfies
$r\le S\le\sqrt{Dr}$, so it extends continuously by zero to lower-dimensional bodies.

Let $s=3\cdot2^{k-1}$ be the midpoint of the $k$-th interval,
$b=s/3$ its half-length, and set
$$
          \epsilon=e^{-s},\qquad a=e^{-f(s)},\qquad E=\{S(Z)<a\}.
$$
For $z=r/\epsilon$ the argument of $f$ is $s+\log(D/z)$.
When $D\ge z$, the upper slope bound gives $S/a\ge z$;
when $D<z$, the lower slope bound gives $S/a\ge\sqrt{Dz}$.
Consequently
$$
                 E\subset\{r<\epsilon\}
                           \cup\{rD<\epsilon\}.
$$
Always $rD\ge\rho L$ because $D\ge L$ and $D\ge2\rho$.
The independence of $L$ and (1) therefore give
$$
 \Pr(E,N>3)
 \le \Pr(r<\epsilon)+
           \epsilon\,\mathbb E[\mathbf1_{\{N>3\}}/\rho]
 =O(\epsilon).                                                       \tag{2}
$$

## 3. Two sequences of thresholds

On the slope-$1/2$ sequence integrate in $L=2\epsilon u$ for
$u>0$. For each fixed planar cell and $u$, eventually $r=\epsilon u$
and $D\to D_P$. Since $b\to\infty$, the argument of $f$ eventually
lies on the same linear piece as $s$. Thus
$S/a=\sqrt{Du}\to\sqrt{D_P u}$. Fatou's lemma gives
$$
  \liminf\frac{\Pr(E)}{\epsilon}
      \ge 2\,\mathbb E\int_0^\infty
               \mathbf1_{\{u<1/D_P\}}\,du=\infty .
$$
By (2), $\Pr(N=3\mid E)\to1$ on this sequence.

On the slope-one sequence the event differs negligibly from
$\{r<\epsilon\}$. Indeed if $\log(D/z)\ge-b$, then
$S/a\ge z$ by the slope bound to the right and exact linearity on
$[s-b,s]$. If $\log(D/z)<-b$, the last $b$ units of the increment
up to $s$ have slope one and the rest slope at least $1/2$, so
$S/a\ge e^{b/2}\sqrt{Dz}$. Hence
$$
       E\setminus\{r<\epsilon\}\subset\{\rho L<\epsilon e^{-b}\}.
$$
For independent rate-one exponentials the probability of product
below $x$ is $O(x(1+\log(1/x)))$ for $0<x<1$, by integrating
$\min(1,x/t)e^{-t}$ over $t>0$. At $x=\epsilon e^{-b}$ this is
$o(\epsilon)$. In the other direction, $r<\epsilon$ implies
$S/a\le z<1$ if $\log(D/z)\le b$, by the slope bound to the left
and exact linearity on $[s,s+b]$. The exception requires
$r<\epsilon e^{-b}D$ and has probability at most
$$
             \Pr(D>e^{b/2})+\Pr(r<\epsilon e^{-b/2})
                      =o(\epsilon)
$$
by the seventh moment and $r\sim\operatorname{Exp}(3)$.
Consequently $\Pr(E)\sim3\epsilon$ on this sequence. Also
$\Pr(N>3,\rho<\epsilon)=o(\epsilon)$ by (1), whereas
$\Pr(N>3,L<2\epsilon)\sim 2\epsilon\Pr(N>3)$ by independence.
Thus
$$
          \Pr(F>5\mid E)\longrightarrow \tfrac23\Pr(N>3)>0
$$
on the slope-one sequence, proving the count assertion.

## 4. Shape nonconvergence beyond the boundary

Let $\pi$ project to the horizontal plane and $\mathcal T$ be
the closed family of convex hulls of at most three points there.
It is closed in Hausdorff distance since a convergent sequence
has bounded vertices, allowing simultaneous subsequential limits
of the three points with repetitions. The bounded continuous
observable
$$
           g(K)=\min(1,\operatorname{dist}_H(\pi K,\mathcal T))
$$
is translation invariant. It vanishes on the normalized shape
whenever $N=3$. Thus its conditional mean tends to zero on the
slope-$1/2$ sequence.

On the slope-one sequence restrict to $L<2\epsilon$. The
symmetric-difference estimate of §3 loses only $o(\epsilon)$
in the unnormalized expectation. On writing $L=2\epsilon u$,
$0<u<1$, the normalized horizontal projection up to translation
converges for each planar cell to
$P/\Phi(P\times\{0\})$, with positive denominator by spanning.
The limiting value of $g$ is positive whenever $N>3$.
By bounded convergence and $\Pr(E)\sim3\epsilon$ the lower
limit of the conditional mean is therefore at least
$$
    \tfrac23\,\mathbb E\!\left[
              g\!\left((P\times\{0\})/\Phi(P\times\{0\})\right)
                          \right]>0 .
$$
This separates the two sequences in the enlarged shape space as
well. In particular the failure is not merely that the limiting
objects would have empty interior.
