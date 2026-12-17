# An explicit exponential Riesz basis on the boundary of the square

This gives an affirmative answer to [(Qu), Lai–Sheynis, *Riesz bases of exponentials for multi-tiling measures*, p. 3](https://arxiv.org/pdf/2309.14625#page=3). Their Theorem 1.2 excludes finite unions of translates of a specific one-direction lattice, and their Example 5.1 is a modified, separated boundary. The frequencies here use more than one direction. The result extends to every nondegenerate parallelogram, not to arbitrary polygons as asked in [Kolountzakis–Lai, §6.3, Question 3](https://arxiv.org/pdf/2507.00581#page=25).

On $Q=\partial[0,1]^2$ with arclength, write $e_a(t)=\exp(2\pi iat)$ and $E_{a,b}(x,y)=e_a(x)e_b(y)$.

**Theorem.** An exponential Riesz basis of $L^2(Q)$ is given by the disjoint union of the three blocks
\[
 \begin{array}{ll}
 (n/2,n/2), & n\in\mathbb Z,\\
 (n/2,-n/2), & n=1,2,\ldots,\\
 (k,\ \pm(k-1/2)), & k=1,2,\ldots .
 \end{array}
\]

**Proof.** The commuting arclength-preserving reflections
\[
 A(x,y)=(y,x),\qquad B(x,y)=(1-y,1-x)
\]
act on functions by pullback. Denote their eigenspaces by signs, and use the orthogonal decomposition
\[
 H=L^2(Q)=H_{A+}\oplus H_{A-,B+}\oplus H_{A-,B-}.
\]
Each of the last two spaces identifies with $L^2(0,1)$ by restriction to the bottom edge $p(t)=(t,0)$, with the full norm twice the restricted norm. Indeed $p(t),Ap(t),Bp(t),ABp(t)$ parametrize the four edges once up to the null endpoints, so arbitrary bottom data extend uniquely by the two signs.

1. The first block is an orthogonal basis of $H_{A+}$ with constant nonzero norm. In fact $A$ exchanges the two points on each generic level set of $x+y=s$ in $Q$. The measure of the level parameter is $2\,ds$ on $(0,2)$, and the functions are the ordinary Fourier basis $e_{n/2}(s)$.

2. The second block is $B$-invariant, so has no component in $H_{A-,B-}$. Projecting onto $H_{A-,B+}$ simply applies $(I-A)/2$. At $p(t)$ the values are $i\sin(\pi nt)$ for $n\ge1$, the standard sine basis up to a fixed factor. Thus this projected block is an orthogonal basis with constant nonzero norm.

3. Projecting $E_{a,b}$ onto $H_{A-,B-}$ applies $(I-A)(I-B)/4$. Its bottom restriction is
\[
 \frac14\big(e_a(t)-e_b(t)-e_{a+b}(1)e_{-b}(t)+e_{a+b}(1)e_{-a}(t)\big).
\]
For the third block $e_{a+b}(1)=-1$, yielding the two values
\[
 \frac i2\big(\sin(2\pi kt)\mp\sin((2k-1)\pi t)\big).
\]
For each $k$ these are a two-by-two orthogonal change of basis up to a common nonzero factor on a successive pair of sine modes. The projected block is therefore an orthogonal basis of $H_{A-,B-}$ with constant nonzero norm.

Every original block is Bessel on all of $Q$. On each edge one coordinate is fixed, giving only unimodular factors; the other frequencies lie in $\frac12\mathbb Z$ with multiplicity at most two per block. The half-integer exponential system on $(0,1)$ is Bessel by restriction of the orthogonal system on $(0,2)$, and the bounded multiplicity costs at most a fixed factor by Cauchy–Schwarz. Thus synthesis is a bounded block upper triangular operator with three boundedly invertible diagonal blocks. Back substitution gives a bounded inverse on $H$. This proves the theorem.

**Affine corollary.** For a parallelogram obtained by $x\mapsto Mx+v$ with $M$ invertible, use $M^{-T}$ on every frequency. Pullback gives the displayed exponentials up to unimodular constants. Pulled-back arclength has a positive constant weight on each edge, bounded above and below. Equivalent norms preserve the synthesis isomorphism, proving the corollary.

The proof was independently read. See also the separate [triangle-boundary theorem](riesz-triangle-boundary.md). Exact priority remains provisional.
