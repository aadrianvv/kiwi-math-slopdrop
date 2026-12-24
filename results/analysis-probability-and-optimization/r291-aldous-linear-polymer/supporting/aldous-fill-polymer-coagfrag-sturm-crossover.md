# Exact Sturm--Liouville crossover for the Aldous--Fill polymer gap

This sharpens the [exact count-gap companion](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/3354ebe13de0c252aa5e91e571d1fe92b492ba41/research/major-open-problems-2026-12-16/probability/aldous-fill-polymer-coagfrag-exact-count-gap.md) for [Aldous--Fill's polymer chain](https://www.stat.berkeley.edu/~aldous/Research/OP/coag_frag_mix.pdf#page=1), without a separate ranking. Let \(\lambda(n,\beta)\) denote the common polymer and count gap, \(n\ge2,\ \beta>0\). Write \(b=n^2\beta\). Then the **finite-\(n\) exact** variational formula is
\[
 n\lambda(n,\beta)=
 \inf_{0\ne U\in H_0^1(0,1)}
 \frac{\displaystyle\int_0^1\left(
            |U'|^2+\frac b z|U|^2+\frac{b^2}{4n^2}|U|^2\right)dz}
      {\displaystyle\int_0^1\frac{|U|^2}{z(1-z)}\,dz}.                 \tag{1}
\]
Define \(\Lambda(b)\) by dropping the constant term \(b^2/(4n^2)\) in this quotient. Then
\[
 0\le n\lambda(n,\beta)-\Lambda(n^2\beta)
       \le \frac{(n^2\beta)^2}{16n^2}.                              \tag{2}
\]
In particular, for any \(n^2\beta_n\to b\in[0,\infty)\) the scaled gap tends to \(\Lambda(b)\), with \(\Lambda(0)=2\). For \(b\to\infty\), \(\Lambda(b)=2\sqrt b+O(1)\). This gives the low-fragmentation crossover in addition to the exact unscaled count-gap theorem.

### 1. From the count gap to a positive Dirichlet eigenfunction

For the count chain on \(1\le s\le n\), let \(\pi_s\) be its positive reversible probability. The forward-difference similarity in the companion proof shows that a gap eigenfunction \(f(s)\) of the backward generator can be taken strictly increasing: its forward difference is the strictly positive ground vector of the killed birth-and-death generator in §3 there. The mean of \(f\) under \(\pi\) is zero since its eigenvalue is nonzero. Put
\[
 G(z)=\sum_{s=1}^n\pi_s f(s)z^s .
\]
Then \(G(0)=G(1)=0\), and \(G(z)<0\) for \(0<z<1\). Indeed it is the covariance of the strictly increasing \(f(s)\) and the strictly decreasing \(z^s\) under a measure giving positive probability to every state, so the independent-two-copy formula for covariance makes it strictly negative.

The signed mass vector \((\pi_s f(s))_s\) is a forward eigenvector at \(-\lambda\) by reversibility. Multiply its forward equation by \(z^s\) and sum. The birth term is \(\beta(z-1)(nG-zG')\) and the death term from \(s(s-1)/n\) is \((1-z)zG''/n\). Thus
\[
 -\lambda G=\beta(z-1)(nG-zG')+\frac{(1-z)z}{n}G'' .
\]
With \(U(z)=-e^{n\beta z/2}G(z)>0\), this is exactly
\[
 -U''+\left(\frac{b}{z}+\frac{b^2}{4n^2}\right)U
      =\frac{n\lambda}{z(1-z)}U,\qquad U(0)=U(1)=0.                  \tag{3}
\]
The strictly positive \(U\) is the bottom state for this weighted Dirichlet equation. Directly, with \(V=b/z+b^2/(4n^2)\), integration by parts in (3) gives for every smooth compactly supported real \(\phi\) on \((0,1)\)
\[
 \int (|\phi'|^2+V|\phi|^2)
     -n\lambda\int\frac{|\phi|^2}{z(1-z)}
   =\int U^2\left|(\phi/U)'\right|^2\ge0.
\]
For complex tests apply this to the two real parts. The weighted forms are continuous on \(H_0^1\), since \(|\phi(z)|^2\le z\int_0^z|\phi'|^2\) and likewise from the other endpoint, and \(1/[z(1-z)]=1/z+1/(1-z)\). Density gives the inequality on \(H_0^1\). The explicit exponential times polynomial \(U\) itself lies in that space and attains equality by integrating (3), with zero boundary terms. This proves (1).

### 2. Crossover and endpoints

The added constant term in (1) contributes between zero and \(b^2/(16n^2)\) to each Rayleigh quotient, because \(z(1-z)\le1/4\). This is (2), in particular uniform \(O_B(n^{-2})\) for bounded \(b\). The infimum \(\Lambda(b)\) is nondecreasing and 1-Lipschitz in \(b\) (each quotient has slope between zero and one), so varying \(b_n\to b\) is allowed. It is concave as an infimum of affine quotients. At \(b=0\) the positive function \(z(1-z)\) solves (3) with eigenvalue 2 and \(V=0\), and the same ground-state identity proves \(\Lambda(0)=2\). The test \(z(1-z)\) also gives \(\Lambda(b)\le 2+b/2\). For large fixed \(b\), first take \(n\to\infty\) with \(\beta=b/n^2\) in the uniform Barta estimate of the companion theorem: \(n(\beta+\mu)\to\sqrt b\), so its requirement holds for \(b>4\), and \(n\sqrt{\beta^2+4\beta}\to2\sqrt b\). The absolute \(O(1/n)\) error in that theorem gives \(\Lambda(b)=2\sqrt b+O(1)\).

The original [§1, page 4 remark](https://www.stat.berkeley.edu/~aldous/Research/OP/coag_frag_mix.pdf#page=4) considers dilute \(\beta\sim b/n\) heuristically; the exact finite gap and stronger \(\beta\asymp n^{-2}\) crossover here concern its same linear-polymer rates. The differential representation is derived from the finite count eigenfunction and does not assume an interchange of infinite spectra, nor make a total-variation mixing assertion.
