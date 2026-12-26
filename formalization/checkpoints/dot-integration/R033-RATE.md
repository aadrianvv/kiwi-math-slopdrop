# A finite-grid route to the sech exponent

This note describes both checked steps and the remaining work for the exact exponent. Write $p(T)$ for stationary zero-wall survival on $[0,T]$, with
covariance $r(t)=\operatorname{sech}(t/2)$. Let $p_N(h)$ be the orthant
probability on $0,h,\ldots,(N-1)h$. All matrix indices start at zero.

## The finite identity

For even $N$ put $S_{ij}=\operatorname{sgn}(j-i)$,
$\alpha_j=(2/\pi)\arcsin r(jh)$, and
$A_{ij}=S_{ij}\alpha_{|i-j|}$. The [checked finite identity](../../KiwiLean/R033/SechGridDet.lean) is

$$
4^N p_N(h)^2=\det(I-SA).
$$

For strictly ordered observation times, the even sign-product moments
are the principal Pfaffians of $A$ (using the corresponding time
differences). To prove this one can interpolate the first time toward
the second. Conditioning out the scalar at $s$ gives the representation

$$
X_t=r(t-s)W+\tanh((t-s)/2) Y_t
$$

in law for independent standard normal $W$ and a fresh stationary copy
$Y$. The identity follows by matching covariances. Differentiating a
sign-product moment in the earliest time produces
$\varphi(0) E[Y_s\prod_{j>0}\operatorname{sgn}Y_{t_j}]$, where
$\varphi$ is the standard normal density. Differentiating a scalar
Gaussian translation along the covariance column at $s$ gives the
mixed moment as
$2\varphi(0)\sum_{j>0}(-1)^{j-1}r(t_j-s)
E[\prod_{i\ne 0,j}\operatorname{sgn}X_{t_i}]$.
The sign comes from the factors $\tanh((t_i-t_j)/2)$.
These are exactly the derivatives in the first-row Pfaffian expansion.
At coincidence the equal pair cancels. For both differentiations the
scalar crossing interval has length proportional to the perturbation.
The remaining signs converge almost surely, and Gaussian first moments
dominate the rescaled integrals.

Set $B_{ij}=(-1)^{i+j+1}S_{ij}$. Expanding the negative orthant indicator
and using symmetry gives $2^Np_N=\operatorname{Pf}(B+A)$ by the
principal-minor expansion. The alternating signs in $B$ compensate the
shuffle signs. Since $B^{-1}=-S$ and $\det B=1$, squaring gives the identity.
The [sign recursion](../../KiwiLean/R033/SpinRecursion.lean) and [Pfaffian square](../../KiwiLean/R033/PfaffianSquare.lean) are checked.

## Reducing to a killed symmetric random walk

Put $M=I-SA$. For each interior row $1\le i\le N-2$ take
$(2M_i-M_{i-1}-M_{i+1})/4$ simultaneously, retaining the two end rows.
This multiplies the determinant by $(N-1)/4^{N-2}$.
The resulting interior rows equal $I-K$, with $K_{ij}=\kappa_{|i-j|}$ and

$$
\kappa_0=(1-\alpha_1)/2,\qquad
\kappa_j=(\alpha_{j-1}-\alpha_{j+1})/4\quad(j\ge1).
$$

These weights are nonnegative, decreasing, and sum to one on the full
integer lattice. Restrict $K$ to the interior to obtain $K_I$.
It has norm less than one for each finite interval, by a strict row-sum bound.
The boundary Schur complement has equal diagonal entries and equal
off-diagonal entries by reflection. Its first column is the two original
boundary rows applied to the vector $v$ with $v_0=1$, $v_{N-1}=0$, and
$v_i=\sum_j K_{ij}v_j$ in the interior. By iteration $0\le v_i\le1$ and
$v_i\ge v_{N-1-i}$ on the left half, using the monotonicity of the weights.

The sum of the two boundary rows at column $j$ is
$\alpha_j+\alpha_{N-1-j}$. Their difference on $j<(N-1)/2$ is
$\alpha_j+\alpha_{N-1-j}+2\sum_{j<r<N-1-j}\alpha_r$ and the difference
is antisymmetric. It follows that both Schur eigenvalues are at least
one and bounded above polynomially in $N$. Thus

$$
\frac{1}{N}\log p_N(h)=
\frac{1}{2N}\log\det(I-K_I)+O(\log N/N).
$$

The [interior rows](../../KiwiLean/R033/SignGridRows.lean) and [strict row-sum bound](../../KiwiLean/R033/JumpMatrix.lean) are checked. The determinant comparison still needs its boundary argument. They avoid a general Toeplitz determinant theorem.

## Traces and the shrinking mesh

For fixed mesh, the [checked expansion](../../KiwiLean/R033/JumpLogTrace.lean) of $\log(1-x)$ gives

$$
-\log\det(I-K_I)=\sum_{m\ge1}\operatorname{tr}(K_I^m)/m.
$$

Each trace is at most $N\kappa^{*m}(0)$ by deleting the intermediate
killing constraints. For fixed $h,m$ the trace divided by $N$ tends to
$\kappa^{*m}(0)$ by first retaining only walks of bounded range. For
the lower bound on $\beta$, use $p((N-1)h)\le p_N(h)$, take $N\to\infty$
at fixed $h$ with only finitely many trace terms, then let $h\downarrow0$
and increase the truncation.

For the upper bound on $\beta$, one can avoid interchanging limits.
The trace upper bound is uniform in $N$. Choose $T=(N-1)h$ with
$N$ even and $h$ of order $T^{-2}$ so the determinant error is $o(T)$.
Grid success implies survival at wall $O(hT)$ on the full interval
except when the derivative supremum exceeds $T$. A Gaussian unit derivative
tail and union bound should make this exceptional probability
$O((T+1)e^{-cT^2})$. Alternatively, a dyadic mesh refinement with
increment thresholds geometrically decreasing from $hT$ uses only
$\operatorname{Var}(X_t-X_s)\le C(t-s)^2$. Price the resulting uniform
positive displacement by the countable Gaussian block comparison on
$O(T+1)$ unit intervals, at cost $\exp(O((T+1)hT))=\exp(o(T))$.
The concentration and relative-price details remain open.

## Evaluating the trace constant

The target identity is

$$
\lim_{h\downarrow0}\frac1h\sum_{m\ge1}\frac{\kappa^{*m}(0)}m
=-\frac1{2\pi}\int_{\mathbb R}\log(1-\operatorname{sech}(\pi x))\,dx
=\frac38 .
$$

Indeed $\kappa_j=\frac12\int_{(j-1)h}^{(j+1)h} f(u)\,du$ for all signed
integers $j$, with $f(u)=\operatorname{sech}(u/2)/(2\pi)$. Thus the symbol
$\phi_h(x)=\sum_j\kappa_{|j|}\cos(jhx)$ tends to the Fourier transform
$\operatorname{sech}(\pi x)$ on fixed compact frequency intervals.
Fourier inversion on the lattice integrates over $[-\pi/h,\pi/h]$.
For domination, summing second differences twice gives
$|\phi_h(x)|\le C/x^2$ there because
$\sum|\Delta^2\kappa_j|\le C h^2$ by integrability of $f''$.
Near zero, use a fixed physical interval of jumps with positive mass
to bound $1-\phi_h(x)\ge c x^2$. Away from zero on compact frequencies
use uniform convergence. These estimates also bound the absolute
power-series tail after integration, or one may sum the series before
taking the mesh limit. The [checked proof](../../KiwiLean/R033/JumpLogRate.lean) instead subtracts the linear term before dominated convergence. Its [integral](../../KiwiLean/R033/JumpLinearLimit.lean) tends to $1/2$. One [summation by parts](../../KiwiLean/R033/JumpSymbolDecay.lean) controls the nonlinear remainder by an integrable multiple of $x^{-2}$ at infinity. For $0<x\le1$, lifting to frequency $\lceil1/x\rceil x$ yields the [uniform bound](../../KiwiLean/R033/JumpSymbolGap.lean) $1-\phi_h(x)\ge x^2/8$ for $0<h\le1$.

On the positive half-line
$\log(1-\operatorname{sech}(\pi x))=
2\log(1-e^{-\pi x})-\log(1+e^{-2\pi x})$.
Integrating the two power series gives $-\pi/3-\pi/24=-3\pi/8$.
The extra factor $1/2$ from the squared orthant probability yields
$\beta=3/16$.
