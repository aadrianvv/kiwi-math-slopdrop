# One-cell transfer from the integer cut grid to the continuum reference

For the unnormalized positive-size reference kernel put
\(g_u(y)=\min(1,u/y)\), \(y>0\). Let \(k\ge1\) be an integer,
\(k\le u\le k+1\), \(\beta=u-k\), and define
\[
D_{k,u}(y)=g_u(y)-(1-\beta)g_k(y)-\beta g_{k+1}(y).
\]
Then \(D_{k,u}=0\) outside the single cell \((k,k+1)\). On that cell
\[
yD_{k,u}(y)=\beta(k+1-y)-(u-y)_+
=\begin{cases}(k+1-u)(y-k)& y\le u,\\ (u-k)(k+1-y)&y\ge u.\end{cases}
\]
This identity follows by inserting the three kernels on each interval.
It is a nonnegative tent; in particular \(0\le D_{k,u}(y)\le1/k\).
Integer observations and the continuum are **not** conditionally independent:
the identity compares them on the same white sheet.

**Uniform stochastic interpolation bound.** For a standard white sheet \(W\),
let \(B_k(z)=\int_k^z y^{-1}\,dW(y)\) for \(z\in[k,k+1]\), with its
continuous version. As a stochastic integral of deterministic square-integrable
kernels, stochastic Fubini gives a version on this cell with
\[
\int D_{k,u}(y)\,dW(y)
=\beta\int_k^{k+1} B_k(z)\,dz-\int_k^u B_k(z)\,dz.
\]
Indeed the loading of the right-hand side at \(y\) is exactly the tent
above divided by \(y\); bounded kernels on this compact rectangle meet
the Fubini integrability condition. Equality first holds at each rational
\(u\) and the displayed continuous right-hand side supplies the simultaneous
version. Its absolute supremum is bounded by
\(2\int_k^{k+1}|B_k(z)|\,dz\). For every \(1\le p<\infty\), the latter has
\(L^p\)-norm at most \(2\|N(0,1)\|_p/k\), by Minkowski and
\(\operatorname{Var}B_k(z)=\int_k^z y^{-2}dy\le k^{-2}\).

On a full or truncated dyadic packet of \(n\le L\) consecutive cells define
\(G_L=2\sum_{k=L}^{L+n-1}\int_k^{k+1}|B_k(z)|\,dz\).
This **one random variable** dominates the unnormalized interpolation error for
every \(k,u\) on that packet, with \(\|G_L\|_p\le2\|N(0,1)\|_p\).
Under the physical-to-log white isometry the complete observation is local
to \([\log L,\log(L+n)]\), of length at most \(\log 2\). Hence the local
relative moment bound (5) applies to it, independently of total duration or
the nonnegative survival wall. Dividing by \(\sqrt u\) gives an additional
conditional error \(O_p(L^{-1/2})\), well smaller than the strong-coupling
cost \(O_p(L^{-1/192})\). This uses no union bound over a continuum, no
supremum estimate on the entire stationary derivative, and no global
post-conditioning independence.

For the original integer-weighted path,
\(u\mapsto\sum_i\min(1,u/i)V_i\) is affine on every \([k,k+1]\);
there are no noninteger knots. The rescaled interpolation coefficients are
\((1-\beta)\sqrt{k/u}\) and \(\beta\sqrt{(k+1)/u}\). Both are positive
apart from endpoints and their sum is at most one by concavity of the square
root. Thus adjacent integer errors plus this one-cell remainder control the
entire interpolated interval. On the final low cell the extra endpoint
\(m+1\) has the same unnormalized low-array total as \(m\); the difference
of the two corresponding Gaussian endpoint kernels is itself supported on
\((m,m+1]\), bounded by \(1/m\). Non-low terminal arrays or a size pin are
separate and must be charged using their actual reserve estimates.

**Scope.** This is a grid-transfer component of (7), not the positive
leading constant of a uniform-partition probability. The stochastic-Fubini
argument here is an analytic proof, not a claim that the entire argument
has already been replayed in Lean.
