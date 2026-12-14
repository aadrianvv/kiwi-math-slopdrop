# A non-coordinate projection beats the proposed coordinate bound

This example supplements the [collinear simplex result](PROOF.md).
It concerns [Codenotti–Santos–Schymura (CSS), Conjecture 5.3](https://arxiv.org/pdf/1903.02866#page=27),
also stated in [Krivokuća, §5](https://arxiv.org/pdf/2601.15173#page=9).
For
$$
 S(\omega)=\operatorname{conv}(-\omega_0\mathbf1,\omega_1e_1,\ldots,\omega_de_d),
 \qquad 0<\omega_0\le\omega_1\le\cdots\le\omega_d ,
$$
the conjecture says that $\mu_j(S(\omega))$ is attained by projection to
the first $j$ coordinates. Here $\mu_j$ is the maximum covering radius
over projections to dimension $j$ with discrete projected lattice; use
that lattice to measure each covering radius.

Take $d=3$, $j=2$ and $\omega=(1/2,1/2,1,1)$. The projection to the
first two coordinates gives $S(1/2,1/2,1)$ and hence radius
$(4+2+2)/(2+2+1)=8/5$ by
[CSS Theorem 1.4](https://arxiv.org/pdf/1903.02866#page=3). Instead use
$$
 q(x_1,x_2,x_3)=(x_2+x_3,x_1).
$$
This surjection maps $\mathbb Z^3$ onto $\mathbb Z^2$ and sends
$S(\omega)$ onto
$$
 T=\operatorname{conv}\{e_1,e_2/2,(-2e_1-e_2)/2\}.
$$
It is an admissible projection: orthogonal projection along the kernel
followed by an invertible linear identification gives the same radius
when the lattice is transformed too.

**Prior method.** We use the primitive-direction lift and jump test of
[Fang, §§2–3 and the first triangle on p. 5](https://zenodo.org/records/24520635).
That example already uses exactly the primitive directions below,
with unit costs. Here the costs are $(1,2,2)$, and the point is to
realize the triangle as a competing projection for the *weighted*
conjecture. See also [Dong, Paper 26](https://github.com/Horace-Maxwell/ai4math-results/blob/28c2d85b6dab86446caba8d0403535946d9ce129/papers/css-covering-minima/note.tex)
for the weighted rounding bound.

Let $B$ have columns $e_1,e_2,-2e_1-e_2$. Then $B\mathbb Z^3=\mathbb Z^2$
and $\ker B=\mathbb R(2,1,1)$. A point of $cT$ is exactly $By$ with
$y_i\ge0$ and $y_0+2y_1+2y_2\le c$, since $0\in T$. To represent
$B\xi$ modulo the lattice, one must and may take $y=\xi+t(2,1,1)+z$
for real $t$ and integer $z$. With $\xi=(0,-1/3,-5/6)$ the minimum
cost is therefore the minimum over $t$ of
$$
 f(t)=\{2t\}+2\{t-1/3\}+2\{t-5/6\}.
$$
The braces denote fractional parts in $[0,1)$. In one period the four
jumps have times $0,1/3,1/2,5/6$ and sizes $1,2,1,2$. The function
increases at slope six between jumps; the preceding gaps are the
respective sizes divided by six, including the wraparound gap. Its
value after each jump is $f(0)=5/3$. Hence
$$
 \mu_2(S(\omega))\ \ge\ \mu(T)\ \ge\ 5/3>8/5 .
$$
This strict comparison needs no upper bound for the competing projection
and does not compute the exact second covering minimum. It does not
concern the equal-weight case, which is known.
