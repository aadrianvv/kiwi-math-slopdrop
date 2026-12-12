# The circular cone with exactly matched solid angle

For the [reversal problem](../../p10h-reversal.md), distinguish the displayed estimate in [Ben-Naim (2010), Eq. (30)](https://arxiv.org/pdf/1010.2563#page=7) from the circular cone defined by (21)–(23) with the volume matched exactly. Put $p_N=V_N(m)/N!$ for $0\le m=o(N)$, so $p_N=1/N!$ for full reversal. In dimension $d=N-1$ as in (21), or equally in dimension $d=N$, the Brownian survival exponent of the circular cone of solid angle fraction $1-p_N$ satisfies
$$
                 b_{\rm circ}\sim\frac{N^3}{2e^2}\,p_N.
$$
Thus the ratio of the actual exponent to this circular-cone exponent is asymptotic to $e^2 K(1)N/2$. For full reversal, (30) exceeds the literal circular-cone exponent by a factor asymptotic to $N/e$. Replacing the small complementary angle by its leading equivalent inside a power growing with $N$ can affect even the power of $N$ in the prefactor.

Measure polar angle $x$ from the center of the forbidden cap, whose angular radius is $a$. Write $w(x)=\sin^{d-2}(x)$ and $A=\int_0^\pi w(x)dx\sim\sqrt{2\pi/d}$ by the beta integral and Stirling's formula. Then
$$
            p_N=A^{-1}\int_0^a w(x)dx
              \sim \frac{a^{d-1}}{(d-1)A},\qquad a\sim e/N.         \tag{1}
$$
Indeed $1\le V_N(m)\le\binom{N+m}m=\exp(o(N))$ by inversion vectors. At each trial radius $c/N$ with fixed $c>0$, $w(x)=(1+O_c(1/N))x^{d-2}$ uniformly up to that radius. The logarithm of the resulting cap fraction minus $\log p_N$ is $N\log(c/e)+o(N)$ by Stirling's formula. Bracketing $e$ gives both claims in (1).

Let $\lambda$ be the first spherical Dirichlet eigenvalue on $a<x\le\pi$. For fixed $h\in(0,\pi/2]$ we have
$$
            R_h=\int_a^h\frac{dx}{w(x)}
                   \sim \frac{a^{3-d}}{d-3}.
$$
Integrate the uniform small-angle equivalent up to $2a$. The remainder is bounded by $h/w(2a)$, negligible in comparison. A radial trial function increasing from zero to one on $[a,\pi/4]$ with derivative $1/(R_{\pi/4}w)$ and constant thereafter has energy $1/R_{\pi/4}$ and squared norm asymptotic to $A$, dropping the common surface area factor. This gives $\lambda\le(1+o(1))/(A R_{\pi/4})$.

For the converse the positive ground state $u$ is radial by simplicity and symmetry, and smooth at the opposite pole. The eigenfunction equation integrated from that pole gives
$$
               w(x)u'(x)=\lambda\int_x^\pi w(y)u(y)dy .
$$
Thus $u$ increases, and we normalize $u(\pi)=1$. Integrating once more and bounding $u\le1$ gives
$$
 1\le\lambda\int_a^\pi\frac{\int_x^\pi w(y)dy}{w(x)}dx
       \le\lambda(A R_{\pi/2}+\pi^2/8),
$$
since $w$ decreases on the second half. Consequently $\lambda\sim(d-3)a^{d-3}/A\sim(d-3)(d-1)p_N/a^2$. The standard cone relation $\lambda=2b_{\rm circ}(2b_{\rm circ}+d-2)$ now proves the equivalent.
