# The smallest quartic Gorenstein middle entry, in all codimensions to within two

For a field of characteristic zero, write \(\mu(r)\) for the least possible \(h\) in a standard graded Artinian Gorenstein Hilbert vector \((1,r,h,r,1)\). This is a companion to the [exact full-Perazzo triangular-codimension theorem and rigidity](ilardi-full-perazzo-quartic-minimality-and-rigidity.md), and not an exact classification at every intermediate codimension.

For \(r\ge2\), write uniquely
\[
 r=m+\binom{m+2}{3}+t,\qquad 0\le t\le \binom{m+2}{2},\qquad C=\binom{m+1}{2}.
\]
At \(t=0,1\) the minimum is exactly \(2C+t\). If \(t\ge2\), put \(b=\min\{j\ge1:\binom{j+1}{2}\ge t-1\}\) and \(U=\min(t,2b)\). Then
\[
                            2C+U-2\le\mu(r)\le 2C+U.                          \tag{1}
\]
In particular the upper bound is exact when \(t=\binom{b+1}{2}+1\) is in this block (so \(1\le b\le m\)). More precisely, for \(\delta=\mu(r)-2C<U\) one necessarily has
\[
                         t\le \lceil\delta/2\rceil+
                                  \binom{\lfloor\delta/2\rfloor+1}{2}.          \tag{2}
\]

This determines the second-order oscillation explicitly. With \(s=t/\binom{m+2}{2}\in[0,1]\), uniformly on each block,
\[
 \mu(r)=m(m+1)+2\sqrt{2t}+O(1),\qquad
 \mu(r)-6^{2/3}r^{2/3}=m\bigl(-1+2\sqrt{s}-2s\bigr)+O(1).                     \tag{3}
\]
The accumulation set of \((\mu(r)-6^{2/3}r^{2/3})/r^{1/3}\) is therefore
\[
                            [-6^{1/3},\,-6^{1/3}/2].
\]
The leading coefficient \(6^{2/3}\) is already [Migliore–Nagel–Zanello](https://doi.org/10.1090/S0002-9939-08-09456-2). [The 2020 report](https://ems.press/content/serial-article-files/46866#page=52) and [Bezerra–Gondim–Ilardi–Zappalà (2024)](https://link.springer.com/article/10.1007/s13398-023-01523-6) supply prior full-Perazzo witnesses, special exact cases and lower bounds. The unrestricted full-Perazzo claim in [Capasso's preprint](https://arxiv.org/pdf/2502.13276v3#page=21) concerns full-Perazzo codimensions, not these intervening bounds; see the linked triangular theorem for its separate proof-status discussion. Targeted searches did not locate an earlier uniform two-integer error or this oscillatory second term.


**Repository priority.** [R401 on main](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/571eec0e8145a80d891a1ed5501ad810d8a87c27/results/algebra-and-coding/r401-gorenstein-hilbert-projections/PROOF.md) already gives the exact quartic minimum at every codimension via a colex minimization. The within-two inequalities below are an independent, weaker estimate, and the second-order form is an explicit extraction of the numerical behavior, not a new solution or ranked contribution. The numerical result should be read alongside the separate rigidity theorem at the full-Perazzo codimensions.

## 1. Partial-Perazzo upper witnesses

Append \(t\) independent divided quartics to the full-Perazzo form on \(r_m=m+\binom{m+2}{3}\) variables to get \(h=2C+t\). For \(t\ge2\), alternatively take a base of \(u_1,\ldots,u_m,z\), with coefficient cubics consisting of the full cubic monomial basis on the \(u\)'s and \(t-1\) distinct additional cubics involving \(z\). If \(b\le m\), choose the extra cubics among the \(\binom{b+1}{2}\) products \(z u_i u_j\), \(1\le i\le j\le b\). Their derivatives add at most \(b\) quadrics \(z u_i\) to the old pure-base quadratic space. If \(b=m+1\), choose from all \(z\)-bearing cubics; there are \(\binom{m+2}{2}\) of them, and all their additional quadratic divisors lie in the \(m+1\)-dimensional space \(z\) times a base linear form. The full coefficient system is independent and has zero common directional derivative kernel: the pure \(u\)-cubics detect every \(u\)-direction, and at least one of the marked cubics detects \(z\). Thus the corresponding quartic \(\sum X_\alpha q_\alpha(u,z)\) is concise and has \(N+t-1\) coefficient variables and \(m+1\) base variables, with \(N=\binom{m+2}{3}\).

Its middle dimension is twice the rank of the quadratic derivative span of the coefficient cubics. Indeed, derivatives in one coefficient variable and one base variable give that pure-base span. The two-base-derivative image is mixed, with its matrix the transpose of the first map under the degree-two pairings, since the four-tensor has precisely one coefficient slot. Two coefficient derivatives give zero. This proves \(h\le 2(C+b)\) and the upper bound in (1). All witnesses are defined over the ground field.

## 2. Lower bound through the intervening blocks

Use the notation and inequalities from §§1–2 of the triangular theorem: for generic \(e\), \(k=\mathrm{rank}(e:A_1\to A_2)\), \(\ell=\mathrm{rank}(e^2:A_1\to A_3)\), and \(r-k\le M(c)\) where \(M\) is the degree-two Macaulay growth and
\(c=\dim ((\ker e)\cdot A_1)\le\min(k-\ell,h-k)\). The coefficient cubic system also gives \(r-k\le\binom{\lfloor\ell/2\rfloor+2}{3}\). We use \(M(c+1)\ge M(c)+1\). Put \(k_*=C+m,\ c_*=\binom m2=C-m\); then \(k_*+M(c_*)=r_m\).

Let \(h=2C+\delta\). If \(\ell\le2m-1\), the cubic-system bound gives \(k\ge k_*+t\). The function \(k+M(h-k)\) is nonincreasing on its feasible integer range. Thus \(r\le k_*+t+M(c_*+\delta-t)\), which forces \(\delta\ge t\) by strict monotonicity of \(M\); if the Macaulay argument is negative the rank range was already impossible.

If \(\ell\ge2m\), we have \(r\le k+M(\min(k-2m,h-k))\). On increasing \(k\) up to the crossing of the two arguments the expression grows, and after the crossing it does not increase. The maximum is therefore at the rightmost of the central adjacent indices, \(k=k_*+\lceil\delta/2\rceil\), and gives
\[
                     t\le \lceil\delta/2\rceil+
                          M(c_*+\lfloor\delta/2\rfloor)-M(c_*).                 \tag{4}
\]
These comparisons apply if the feasible integer range is nonempty; an endpoint with negative Macaulay argument would already be ruled out. Together the two cases exclude \(\delta<0\), and at \(t=1\) exclude \(\delta=0\). The original exact theorem covers \(t=0\).

For (1) assume \(\delta<U\). The low-Hessian alternative \(\delta\ge t\) is impossible. In (4) put \(a=\lfloor\delta/2\rfloor\le b-1\le m\). The degree-two Macaulay expansion gives
\[
                    M\bigl(\binom m2+a\bigr)-M\bigl(\binom m2\bigr)
                               =\binom{a+1}{2}
                    \quad(0\le a\le m),
\]
including \(a=m\), when the argument is the next complete binomial block. (For \(m=1\) the equality also holds directly for \(a=0,1\).) This proves (2). If \(\delta\le2b-3\), its right side is at most \((b-1)+\binom{b-1}{2}=\binom b2\), while \(t-1>\binom b2\) by minimality of \(b\). Thus \(\delta\ge2b-2\ge U-2\), as desired. At \(t=\binom{b+1}{2}+1\), already \(\delta\le2b-1\) gives right side \(\le b+\binom b2=t-1\); so the upper witness is sharp (here \(U=2b\)).

## 3. Second-order form

By its definition \(b=\sqrt{2t}+O(1)\), and taking the minimum with \(t\) changes \(2\sqrt{2t}+O(1)\) only by a bounded amount uniformly (the comparison \(t\ge 2\sqrt{2t}\) holds for \(t\ge8\)). Thus (1) gives the first identity in (3). Since \(t=s(m^2+3m+2)/2\),
\[
 2\sqrt{2t}=2m\sqrt{s}+O(1),\qquad (6r)^{2/3}=m^2+2(1+s)m+O(1)
\]
uniformly for \(0\le s\le1\). This gives the second identity. The allowed \(s\)'s become dense in \([0,1]\) as \(m\to\infty\), \(m/r^{1/3}\to6^{1/3}\), and \(-1+2\sqrt s-2s\) has range \([-1,-1/2]\), with its maximum at \(s=1/4\). This proves the claimed accumulation set.
