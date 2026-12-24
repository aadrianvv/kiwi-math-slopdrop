# Conditional shaking for rectangular fibres of a three-dimensional body

A sharp comparison for the ordinary mean random tetrahedron. This gives a reduction for all homothetic planar sections along an affine centre line, with the remaining one-profile extremal inequality proved in the [profile comparison companion](sylvester-profile-comparator.md). No claim for unrestricted Sylvester–Blaschke.

## 1. Statement

Take a full convex body K in coordinates $(q,z,t)$ of the form
\[
 q\in I,\qquad z\in[c(q)-g(q),c(q)+g(q)],\qquad a(q)\le t\le b(q)
\]
where I is a compact interval, c is affine, $g\ge0$ concave, a convex and b concave. Form $K^\sharp$ by replacing the t interval by $[0,b(q)-a(q)]$. Then for four uniform iid points the normalized expected tetrahedron volume obeys
\[
                   m(K)\le m(K^\sharp).
\]
In fact the conditional ordinary expectation given four distinct interior heights has this ordering. The proof also gives the conditional ordering for powers from 1 through 2 of the absolute determinant. Affine centres in the z coordinate and conditional rectangular fibres are used essentially.

## 2. Two adjacent differences

Shear away c. The K and $K^\sharp$ height laws are identical, with densities proportional to $2g(q)(b(q)-a(q))$. Order the four sampled heights as $q_1<\cdots<q_4$ and write $d_i=q_{i+1}-q_i>0$. For a vector w of sampled values define
\[
 D_1 w=(w_3-w_2)/d_2-(w_2-w_1)/d_1,\qquad
 D_2 w=(w_4-w_3)/d_3-(w_3-w_2)/d_2 .
\]
The two independent linear functionals annihilate exactly the span of the constant and height vectors in common. Hence the determinant in the coordinates $(1,q,z,t)$ is a nonzero factor depending only on heights times
\[
                  D_1 z\,D_2 t - D_2 z\,D_1 t.
\]
Let $Z=Dz$ and $T=D\zeta$ for independent centred uniform noises at each height, z of half-width $g(q_i)$, $\zeta_i$ of half-width $L(q_i)/2$, where $L=b-a$. For K one has $Dt=T+(u,v)$ with $(u,v)=D((a+b)/2)$. For the shaken body the shift is $DL/2$. Convexity of a and concavity of b give
\[
                   |u|\le -D_1 L/2,\qquad |v|\le -D_2 L/2.            \tag{1}
\]
The right sides are nonnegative and the shaken shift is the pair of their negatives.

## 3. Signs of Z

Conditional on $|Z_1|=r,|Z_2|=s$, the probability p that the signs are opposite is at least $1/2$ for a.e. $(r,s)$. Indeed reflect the second coordinate. The middle two generator columns of $(D_1,-D_2)$ can be individually sign-changed since z is centred. They become
\[
 (1/d_1+1/d_2,1/d_2),\qquad (1/d_2,1/d_2+1/d_3),
\]
both strictly positive with positive determinant. Their contribution is uniform on the centred parallelogram spanned by the scaled columns, hence has a centrally symmetric density f satisfying $f(r,s)\ge f(r,-s)$ for $r,s\ge0$: the inverse matrix has opposite signs within each row, so membership for $(r,-s)$ implies membership for $(r,s)$.

The remaining independent generators act by convolution with axis-parallel centred uniform intervals. This preserves the comparison: convolution in the first variable with an even nonincreasing-on-the-positive-axis density k changes the difference to
\[
 \int_0^\infty [k(r-x)-k(r+x)] [f(x,s)-f(x,-s)]\,dx\ge0,
\]
by central symmetry, and the second variable works identically. Undo the reflection. The widths are positive at interior heights by full dimensionality.

## 4. Conditional determinant

Put
\[
 F_\pm(x)=E\,|x+sT_1\pm rT_2|.
\]
These even convex functions satisfy
\[
               F_+'(x)\ge F_-'(x)\ge0\qquad(x\ge0)                 \tag{2}
\]
at differentiability points. In fact each middle column of D has opposite signs in the two coordinates, and the end columns are on the axes. Thus the independent uniform summands in $sT_1+rT_2$ have half-widths individually no larger than their counterparts in $sT_1-rT_2$. The sum with smaller widths is more concentrated in every centred interval. To verify this, convolve all the other uniform summands: the resulting symmetric density is nonincreasing for positive arguments, by convolution of centred intervals and layer cake. Adding one centred uniform averages its centred-interval probabilities over translations in another centred interval; this average can only decrease as that last width increases. A point mass in a zero-width case follows directly or by a limit. The derivative of $E|x+W|$ for symmetric continuous W at $x\ge0$ is $\Pr(|W|\le x)$, proving (2).

Conditional on the absolute coordinate values of Z, the mean determinant in §2 in absolute value is
\[
 H(u,v)=p F_+(su+rv)+(1-p)F_-(su-rv).
\]
For $u,v\ge0$, (2) and $p\ge1/2$ show $H(u,v)\ge H(u,-v)$ by integrating on $[|su-rv|,su+rv]$. They also show that H is nondecreasing in both coordinates on that quadrant, because the first term's nonnegative derivative dominates the magnitude of the second term's derivative, using convexity of $F_+$. Simultaneous sign reversal does not change H. Now (1) gives the result for each height tuple.

More generally if the cost of the absolute determinant is convex and nondecreasing, the same argument applies provided (2) holds for the new cost. This is automatic for powers $p_0\in[1,2]$: for $1<p_0<2$ the second derivative of $|x|^{p_0}$ is an even nonincreasing locally integrable function, and
\[
 \frac{d}{dx}E|x+W|^{p_0}
 =\frac12 E\int_{W-x}^{W+x}p_0(p_0-1)|z|^{p_0-2}\,dz
\]
is larger for the more concentrated W. For $p_0=2$ the derivatives agree. No conclusion for arbitrary convex costs without this derivative comparison is claimed.

## 5. Homothetic planar sections reduce to a one-profile family

Consider a convex body
\[
 K=\{(\tau,w):\tau\in I,\quad w\in f(\tau) B\}
\]
where B is a planar convex body containing 0 and $f\ge0$ is concave. An affine translation depending on $\tau$ is harmless. It suffices to bound the mean for B a triangle. Indeed approximate by polygons containing 0 and use the standard planar ear motion of Campi–Colesanti–Gronchi: move a vertex parallel to the chord of its two neighbours within the closed interval allowed by convexity until at least one vertex can be deleted. In coordinates $(x,y)$ with x parallel to this chord, each affected x-interval is translated by $s\gamma(y)$ affine in the motion parameter s: outside the ear it is unchanged, and inside it has endpoints on the two ear sides moving by the same amount at a given y. Translate the whole moving polygon by $-s\gamma(0)$ in x to keep 0 inside. Lifting the translation of intervals to K gives displacement $s f(\tau)(\gamma(y/f(\tau))-\gamma(0))$ in x at fixed $(\tau,y)$ for $f(\tau)>0$; zero sections are null. It preserves volume, gives convex bodies since the planar bodies contain 0, and makes the sample determinant affine in s at fixed original samples. Convexity of absolute value bounds by one endpoint. Repeat and use continuity. [Campi–Colesanti–Gronchi, “A note on Sylvester's problem for random polytopes in a convex body”](https://rendiconti.dmi.units.it/volumi/31/06.pdf) is the planar shadow-system source.

For the triangular family one may take the centre 0 to be a vertex. Indeed changing the homothety centre within the triangle translates the sections by $f(\tau)$ times a fixed vector. Between any two centres the determinant for fixed samples varies affinely, and volumes stay fixed. By convexity one vertex maximizes it. Affine normalization now gives
\[
                  x,y\ge0,\quad x+y\le f(\tau).
\]
Use $q=x+y,\ z=(x-y)/2,\ t=\tau$. Then the t fibres are the superlevel intervals of f and the z intervals have centre 0 and half-width $q/2$. Apply §1. The resulting bodies are exactly
\[
          x,y\ge0,\quad 0\le x+y\le Q,\quad 0\le t\le L(x+y),         \tag{3}
\]
where L is concave nonincreasing and nonnegative. Indeed the lengths of superlevel intervals have these properties, and conversely their inverse profiles $\sup\{q:L(q)\ge t\}$ give the required nonnegative concave f with those lengths (use closed bodies). Thus in order to prove the three-dimensional Sylvester inequality for all the homothetic families above, it would suffice to handle (3), including all nonsmooth profiles. The affine case $L(q)=a(1-q/Q)$ gives a tetrahedron. The [profile comparison companion](sylvester-profile-comparator.md) handles the general profile.
