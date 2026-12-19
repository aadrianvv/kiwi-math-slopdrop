# Radical regularity has sharp exponential order for complete-intersection curves

Companion to [the unrestricted regularity-three counterexample](peeva-stillman-radical-regularity-unbounded-at-three.md) to Peeva–Stillman Problem 3.9. The question restricted to complete-intersection curves instead admits an exponential bound of sharp order.

**Theorem.** Let \(K\) be a perfect field and let \(I\) be a nonzero homogeneous complete-intersection ideal with \(\dim S/I=2\). Put \(R=\operatorname{reg}I\), using ideal regularity. Then \(\operatorname{reg}\sqrt I\le 2^{R-1}\). For every integer \(R\ge4\), over **every** field there is such an \(I\), generated entirely by quadrics, with
\[
  \operatorname{reg}I=R,\qquad \operatorname{reg}\sqrt I\ge 2^{R-4}+1.
\]
Thus over each perfect field the maximum for complete-intersection projective curves has order \(\Theta(2^R)\), with absolute comparison constants. The upper argument also applies if the reduction is geometrically reduced over an imperfect field. It does not determine the exact extremizer.

## 1. Classical curve upper bound

Write \(d_1,\dots,d_c\) for the degrees of the regular sequence. For \(K\) perfect, base change to \(\overline K\) preserves the radical, in the sense that \(S/\sqrt I\) is geometrically reduced and its base change is the geometric reduction of \(S/I\). All components have dimension two on the cone, and the radical is saturated (intersect the homogeneous minimal primes, all different from the irrelevant ideal). The [classical reduced-curve degree bound, as stated in Chardin, §5, p. 14](https://webusers.imj-prg.fr/~marc.chardin/publications/textes/13.ACM.pdf#page=14), attributed there to Gruson–Lazarsfeld–Peskine, gives \(\operatorname{reg}\sqrt I\le \deg(S/\sqrt I)\) in our ideal convention. Multiplicity cannot increase on passing to the reduction, by the associativity formula. The Koszul resolution and \(d\le 2^{d-1}\) for integers \(d\ge1\) now give
\[
 \operatorname{reg}\sqrt I\le \deg(S/\sqrt I)\le\prod_j d_j
 \le 2^{\sum_j(d_j-1)}=2^{R-1}.
\]
This upper bound is a direct consequence of the old curve theorem; the lower construction below is the new part.

## 2. A quadratic complete intersection forcing a large equation in its radical

Fix \(r=R-2\ge2\), \(N=2^{r-1}\), and use \(S=K[x,y,z_0,\dots,z_r]\). Define
\[
 I=(xz_1-yz_0,\ z_i^2-z_0z_{i+1}\ (1\le i<r),\ xz_r-z_0^2).               \tag{1}
\]
On \(x=1\), if \(z_0\ne0\) the first and successive middle equations give \(z_i=z_0y^{2^{i-1}}\) for \(1\le i\le r\), and the last gives \(z_0=y^N\). If \(z_0=0\) all \(z_i=0\). On \(x=0\), the last and middle equations force \(z_0=\cdots=z_{r-1}=0\), with \(y,z_r\) free. Consequently the geometric support is the union of the monomial curve of weights
\[
       x:0,\quad y:1,\quad z_0:N,\quad z_i:N+2^{i-1}\ \ (1\le i\le r)
\]
and the two lines just described. The monomial curve's prime is the kernel of the map \(s^{2N-b}t^b\) for each listed variable of weight \(b\); its cone has dimension two, since the image contains \(s^{2N},t^{2N}\). That prime and both linear primes are defined over \(K\). The Nullstellensatz over an algebraic closure, followed by contraction, gives their intersection as the radical over \(K\). In particular \(\dim S/I=2\). There are \(r+1\) quadrics in a polynomial ring on \(r+3\) variables, so they have their full height and form a regular sequence. The Koszul resolution gives \(\operatorname{reg}I=r+2\).

Combine standard degree and the displayed weights as a bigrading. In the radical lies
\[
           F=z_{r-1}y^{N/2}-x^{N/2}z_r.                                  \tag{2}
\]
Indeed both terms vanish on the two lines, and their standard degrees and weights agree. Every proper monomial divisor of \(z_{r-1}y^{N/2}\) is alone in its bidegree in the whole polynomial ring. A pure \(y^b\) divisor has weight at most \(N/2<N\), so no \(z_i\) is possible and the degree fixes the sole monomial. If the divisor is \(z_{r-1}y^b\) with \(b<N/2\), its weight is \(3N/2+b<2N\). A matching monomial cannot use two high variables or \(z_r\), and cannot consist of \(x,y\) alone. With one high variable \(z_i\), the remaining \(b\) factors have weight at most \(b\); only \(z_{r-1}\) with all \(b\) factors equal to \(y\) attains the required weight. In the curve's prime there is no polynomial with any such singleton term, as the monomial map sends it to a nonzero monomial unique in its bidegree. Thus no element of the radical has any proper-divisor term, either. The first term of (2) cannot occur in \(S_+\sqrt I\), which proves a minimal generator of degree \(N/2+1=2^{R-4}+1\).

## Priority and scope

[Chardin–D’Cruz, Examples 2.3 and 2.5](https://webusers.imj-prg.fr/~marc.chardin/publications/textes/18.cex.pdf#page=5) already obtain the respective square and cube growth by thickenings of monomial curves; Example 2.3 is itself a complete intersection, whereas Example 2.5 gives cubic growth for the linked ideal. [Chardin–Fall](https://numdam.org/articles/10.1016/j.crma.2005.06.020/) also use chains of monomial curve equations in regularity examples; their lower bounds concern large input regularity, rather than a radical blowup from a linear-regularity sequence of quadrics. The present use of a doubling chain and a singleton bidegree gives exponential growth for the **radical** even though the input is a quadratic complete intersection. The upper comparison is only for curves; the unrestricted fixed-regularity result in the main manuscript is a separate phenomenon.