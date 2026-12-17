# Outward Galton–Watson speed preserves probability-generating-function order

**Theorem.** For two distinct finite-mean laws \(P_-,P_+\) on the positive integers, assume their probability generating functions satisfy
\[
 G_+(r)\le G_-(r)\quad(0<r<1).
 \tag{1}
\]
Then the \(\lambda\)-biased walks on the respective leafless Galton–Watson trees have
\(v(\lambda,P_+)>v(\lambda,P_-)\) throughout \(0<\lambda\le1\), where the parent edge has weight \(\lambda\) and each child edge weight 1. In particular speed increases under increasing concave order of progeny, and among equal-mean progeny laws it decreases strictly under a nontrivial mean-preserving spread. Hypothesis (1) is weaker than both stochastic domination and increasing concave order: \(n\mapsto-r^n\) is increasing and concave for \(0<r<1\). There is no claim here about (1) at inward bias \(\lambda>1\).

## Escape comparison, including strictness

Say a bounded nonnegative law \(X_+\) is above \(X_-\) in Laplace-transform order if \(\mathbb E e^{-u X_+}\le\mathbb E e^{-u X_-}\) for all \(u>0\). For independent child escapes of the respective laws, write \(S_\pm=\sum_{i=1}^{Z_\pm} X_{\pm,i}\). Then
\[
 \mathbb E e^{-u S_+}=G_+(\mathbb E e^{-u X_+})
 \le G_+(\mathbb E e^{-u X_-})
 \le G_-(\mathbb E e^{-u X_-})=\mathbb E e^{-u S_-}.
\]
The root transform \(f(s)=s/(\lambda+s)\) preserves this order: for \(h>0\),
\[
 e^{-h f(s)}=e^{-h}\sum_{k\ge0}\frac{(h\lambda)^k}{k!}(\lambda+s)^{-k},
 \qquad
 (\lambda+s)^{-k}=\frac1{(k-1)!}\int_0^\infty e^{-u(\lambda+s)}u^{k-1}\,du
 \quad(k\ge1).
\]
Thus induction from terminal escape values 1 orders finite-generation escapes, and bounded convergence orders the actual escape laws. For \(0<\lambda<1\), these laws are supported on \([a,1)\), \(a=1-\lambda>0\), by the leafless finite-depth recursion and positive chance of stepping straight to the parent. Now check strictness at the true laws themselves. Since \(P_+,P_-\) are distinct, the two generating functions differ strictly on an open subinterval of \((0,1)\). The map \(u\mapsto\mathbb E e^{-u X_-}\) is continuous and decreases from 1 to 0; therefore the two displayed child-sum Laplace transforms are strictly ordered on an interval of \(u\)'s. Applying the \(k=1\) term of the nonnegative series to the true fixed-point recursion yields
\[
 \mathbb E e^{-h X_+}<\mathbb E e^{-h X_-}\qquad(h>0).
 \tag{2}
\]
There is no assertion of strictness passed blindly from finite truncations.

## Speed comparison

For common i.i.d. escape law \(\mu\), put \(L_x(y)=\lambda-(1-x)(1-y)\), \(A(x,y)=xy/L_x(y)\), \(B(x,y)=(x+y)/(2L_x(y))\), \(q_\mu=\mathbb E A/\mathbb E B\). The speed is \(v=q_\mu/(2-q_\mu)\) by the symmetric form of [Aïdékon's formula](https://arxiv.org/pdf/1111.4313), as recorded in [Ma–Astra (2026), equation (1.2)](https://hexagonmath.org/pdf/2611.00735v1). This includes the deterministic one-child law by direct computation. In the outward range \(L\ge\lambda-\lambda^2>0\). With \(H_\mu(y)=2y(y-a)-q_\mu(y^2-a)>0\) on \([a,1]\), the derivative of \(F_\mu(x)=\mathbb E_Y[(A-q_\mu B)(x,Y)]\) is
\[
 F_\mu'(a+z)=\frac12\mathbb E_Y\,
   \frac{H_\mu(Y)}{(L_a(Y)+(1-Y)z)^2},\qquad 0\le z\le1-a .
\]
Positivity of \(H_\mu\) is immediate if \(y^2\le a\) (both terms nonnegative and not both zero); otherwise use \(q_\mu\le1\) to get the lower bound \((y-a)^2+a(1-a)>0\). This is an equivalent form of the coordinate derivative in Ma–Astra §4.2. The added observation is that each derivative term is a positive Laplace transform in \(z\), with strictly positive parameter density for \(Y<1\): explicitly, writing \(d=L_a(Y)>0\), \(e=1-Y>0\),
\[
 \int_0^z (d+e w)^{-2}\,dw
 =\int_0^\infty e^{-d u}\frac{1-e^{-euz}}{e}\,du .
\]
Applying (2) to \(z=X_\pm-a\) makes the expectation of \(F_\mu\) strictly greater under \(X_+\) than under \(X_-\) for every escape-law interpolant \(\mu=(1-t)\mu_-+t\mu_+\). All integrals are legitimate by nonnegativity in the representation or the uniform denominator lower bound. Differentiating the quotient along this linear interpolation gives
\[
 \frac{d}{dt}\,q_\mu
 =\frac{2\{\mathbb E F_\mu(X_+)-\mathbb E F_\mu(X_-)\}}
        {\mathbb E_{\mu\otimes\mu} B}>0 .
\]
This proves the claim at \(0<\lambda<1\). At \(\lambda=1\) the known [Lyons–Pemantle–Peres formula quoted by Aïdékon](https://arxiv.org/pdf/1111.4313#page=2) gives \(v(1,P)=1-2\mathbb E[(Z+1)^{-1}]=1-2\int_0^1 G_P(r)\,dr\), so the conclusion at this endpoint follows directly from (1).

## A pair not ordered by stochastic or convex comparisons

Let \(P_-\) assign weights \(1/6,4/6,1/6\) to offspring \(1,3,5\), and \(P_+\) assign weights \(1/2,1/2\) to \(2,4\). Both means are 3 and
\[
 G_-(r)-G_+(r)=\frac{r(1-r)^2(1-r+r^2)}6>0\qquad(0<r<1).
\]
The expectation of \((2-Z)_+\) is larger under \(P_-\), whereas that of \((3-Z)_+\) is larger under \(P_+\). Thus they are incomparable in convex order, and in increasing concave order as well (these equal-mean stop-loss comparisons reverse). They are not stochastically ordered since they have equal means and are distinct.

## Prior and scope

[Mehrdad–Sen–Zhu (2015)](https://www.numdam.org/articles/10.1214/13-AIHP573/) considers ordinary stochastic offspring ordering at high outward bias. [Ma–Astra (2026), §4.2](https://hexagonmath.org/pdf/2611.00735v1#page=15) proves that the outgoing speed quotient preserves ordinary stochastic order of escape laws while studying a change of bias for a fixed leafless tree. Their derivative factorization is credited; the Laplace-transform transport and the broader progeny-order formulation are the new conclusions. The speed slowdown relative to deterministic offspring at a common integer mean is known (see [Aïdékon's discussion after Theorem 1.1](https://arxiv.org/pdf/1111.4313#page=2)); that is only a comparison to a point mass. General [convex ordering of compound distributions](https://irma.math.unistra.fr/~juillet/papers/BerJui2.pdf) is not a speed comparison. Targeted searches for speed combined with convex offspring order, Laplace-transform order, and generating-function order did not locate the stated comparison across arbitrary pairs.