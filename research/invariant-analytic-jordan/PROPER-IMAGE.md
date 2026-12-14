# A proper forward image: a nonalgebraic example

Research draft. This qualification to [the onto result](PROOF.md) concerns only $f(C)\subsetneq C$. The whole curve in this example belongs to a basin of attraction; it is not an example with a repelling point on $C$.

There exists a rational map $f$ of degree four, not Lattès, and a nonsingular analytic Jordan curve $C$ not contained in any real algebraic curve, such that $f(C)$ is a proper subarc of $C$.

## Construction

Take $\delta=1/100$ and
$$
 r(z)=z\left(\frac{A}{z^2+1+\delta}
           +\frac{B}{(z^2+1+\delta)^2}\right),\qquad
 A=2\delta+\delta^2/4,\quad B=-\delta^2-\delta^3/4.
$$
There is no cancellation at the poles. On the real line $|r(x)|\le(A+|B|)|x|$, where $A+|B|<1$, and $r(\infty)=0$. Thus the whole generalized circle $\widehat{\mathbb R}$ lies in the open basin of $0$, and its image is a compact nondegenerate real interval. On the other hand, both $i$ and $-i$ are fixed with multiplier $1/2$: the expression in parentheses as a function of $z^2+1$ takes value one and has derivative $1/4$ at zero.

We use the standard quasiconformal deformation of one attracting multiplier. Choose $0<|\lambda|<1$ with $\arg(\lambda)/\pi$ irrational, and such that
$$
 |\lambda|^a\ne |\mu|^b
$$
for all positive integers $a,b$ and all nonzero multipliers $\mu$ of all periodic cycles of $r$. There are only countably many exclusions on the modulus. In a holomorphic linearizing coordinate $w$ at $i$, change the complex structure by the quasiconformal map
$$
 Q(w)=w|w|^{s-1+it}\quad (Q(0)=0),
 \qquad s>0,\ t\in\mathbb R,\quad 2^{-s-it}=\lambda .
$$
It is quasiconformal by its real-linear formula in logarithmic coordinates, and satisfies $Q(w/2)=\lambda Q(w)$. Use the pulled-back structure on a forward-invariant linearization disk. It is invariant there; extend it by iterated pullback to the full basin of $i$ and use the ordinary structure elsewhere. This is well-defined almost everywhere because of the disk invariance, ignoring the countable precritical set. The dilatation bound stays uniform under holomorphic pullback and the structure is invariant, since the full basin is completely invariant.

By the measurable Riemann mapping theorem straighten the structure by a quasiconformal homeomorphism $\psi$ of the sphere. Then $f=\psi\circ r\circ\psi^{-1}$ is rational of degree four. In the new chart $Q\circ w\circ\psi^{-1}$ at $\psi(i)$ the multiplier is $\lambda$. Any other attracting cycle has the old multiplier because its basin is disjoint from the modified basin and $\psi$ is conformal there. In particular $\psi$ is conformal on an open neighborhood of the entire compact circle $\widehat{\mathbb R}$. Hence $C=\psi(\widehat{\mathbb R})$ is a nonsingular analytic Jordan curve, with the required proper image, and $f$ cannot be Lattès since it has attracting fixed points.

## Nonalgebraicity

Suppose otherwise. The complex Zariski closure of
$$
 \{(z,\bar z):z\in C\}\subset\mathbb P^1\times\mathbb P^1
$$
is an irreducible curve: real algebraic containment makes the closure proper, and irreducibility follows by analytic continuation along $C$. It is mapped into itself and hence onto itself by $(f,f^*)$, where $f^*(z)=\overline{f(\bar z)}$. Pass to the compact normalization, with coordinate projections $h_1,h_2$ and induced endomorphism $g$. Thus $h_1g=f h_1$ and $h_2g=f^*h_2$ in composition notation.

The finite nonempty fiber of $h_1$ over $\psi(i)$ is mapped into itself. Pick a periodic point there of period $n$ and denote its multiplier by $\eta$. If the local degrees of $h_1,h_2$ at this point are $e_1,e_2$, comparison of leading terms gives
$$
 \eta^{e_1}=\lambda^n,\qquad
 \eta^{e_2}=\overline{(f^n)'(q)}
$$
where $q$ is the conjugate of its second coordinate. Thus $q$ is periodic of period dividing $n$ and is non-superattracting but attracting. Unless $q=\psi(i)$, its cycle is an unchanged attracting cycle: the property of being attracting is topological here, since convergence of a neighborhood to the cycle is preserved by the conjugacy. The equations would then give a forbidden equality of powers of moduli. If $q=\psi(i)$, taking absolute values first gives $e_1=e_2$, then $\lambda^n=\bar\lambda^n$, also impossible. This proves the claim.
