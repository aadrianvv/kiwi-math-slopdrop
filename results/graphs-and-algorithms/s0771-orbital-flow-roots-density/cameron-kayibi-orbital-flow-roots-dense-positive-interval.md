# Cameron–Kayibi: positive orbital-flow roots are dense up to one

**Theorem.** Real roots of the univariate orbital flow polynomials of simple, 2-connected planar graphs are dense in \([0,1]\). The symmetry group may be taken to be the permutations of parallel terminal-to-terminal chains of triangles. This answers Problem 72(2) in [Cameron’s old open problems](https://cameroncounts.github.io/web/QM/oldprob.html), with the original definition: the polynomial counts orbits of nowhere-zero flows over finite abelian groups of order coprime to the order of the automorphism group used. The result does not address the separate universal upper bound in Problem 72(1).

**Prior.** [Cameron–Kayibi, *Orbital Chromatic and Flow Roots* (2007), §3, Theorem 3.1 and subsequent paragraph](https://webspace.maths.qmul.ac.uk/p.j.cameron/preprints/orbitalroots.pdf#page=9) used permutations of copies of a parallel-edge graph to show density on the negative axis and obtained reciprocals of integers as limits in \([0,1]\). The symmetric-group cycle-count generating identity below is the same classical ingredient. The new construction couples the copies through two shared terminals; two different flow modes in the resulting Burnside formula allow roots near every positive location below one. This is different from positive orbital **chromatic** root results. Searches for the exact positive orbital-flow question found the reciprocals and the original question but no prior positive density theorem.

## 1. Two-terminal flow modes and the exact polynomial

For integers \(a,m\ge2\), let \(H_a\) be a chain of \(a\) triangles: each has two marked vertices, a left and a right terminal, identify the right terminal of each triangle with the left terminal of the next, and make no other identifications. Orient the two internally disjoint paths of each triangle from its left to its right terminal. Let \(\Gamma_{a,m}\) consist of \(m\) copies of the chain, with their leftmost terminals identified to a shared \(u\) and their rightmost terminals to a shared \(v\). Again there are no other identifications. It is simple and planar, and is 2-connected. In fact deleting \(u\) or \(v\) leaves each chain connected to the other common terminal; deleting an internal vertex either leaves that chain connected or splits it into portions attached to \(u\) and \(v\), which are still connected by an untouched chain. Let \(S_m\) permute the copies, respecting the chosen orientations.

For a finite abelian flow group \(A\) of order \(q\), allow transfer \(b\in A\) from a chain’s left terminal to its right terminal while requiring conservation at all its internal vertices. Every triangle of that chain has transfer \(b\). Its two paths carry two nonzero values adding to \(b\), allowing \(q-1\) choices for \(b=0\) and \(q-2\) otherwise. Thus the number of chain flows at specified transfer is
\[
 F(q)=(q-1)^a\quad (b=0),\qquad R(q)=(q-2)^a\quad (b\ne0).
\]
Fixed flows for a copy permutation with \(c\) cycles use the same flow within each cycle. Conservation at \(u,v\) says their transfers, weighted by the cycle lengths, sum to zero. If \(\gcd(q,m!)=1\), multiplication by any cycle length is invertible on \(A\) and preserves the zero/nonzero distinction. Character orthogonality on \(A\) thus gives the number of fixed flows as
\[
 q^{-1}\left(U(q)^c+(q-1)V(q)^c\right),
 \quad U=F+(x-1)R,\quad V=F-R.
\]
Indeed the transfer weight has Fourier sum \(F+(q-1)R\) at the trivial character and \(F-R\) at each nontrivial character. For \(Z_m(z)=z(z+1)\cdots(z+m-1)/m!\), the average of \(z^{\#\mathrm{cycles}(\pi)}\) over \(S_m\) is \(Z_m(z)\) (insert the last point in a cycle or in a singleton). Burnside’s lemma then yields the orbital flow polynomial
\[
 \Phi_{a,m}(x)=\frac{Z_m(U(x))+(x-1)Z_m(V(x))}{x}.
 \tag{1}
\]
The numerator vanishes at zero since \(U(0)=V(0)\), and the infinitely many admissible group orders identify this polynomial.

## 2. Positive density by hitting consecutive polynomial signs

Fix \(s\in(0,1)\). Let \(a\) tend to infinity through even integers. For \(0<x<1\) write
\[
 B_a(x)=-V(x)=(2-x)^a-(1-x)^a,\qquad
 A_a(x)=-U(x)=(1-x)(2-x)^a-(1-x)^a.
\]
The map \(B_a\) is strictly decreasing, from \(2^a-1\) to \(1\), and \(B_a(s)\to\infty\). Set \(m=\lfloor B_a(s)\rfloor+2\), and let \(x_-<x_+\) satisfy
\[
 B_a(x_-)=m-\tfrac12,\qquad B_a(x_+)=m-\tfrac32 .
\]
They exist for all large \(a\). Both converge to \(s\): for any fixed sufficiently small \(\epsilon>0\), the ratios \(B_a(s-\epsilon)/B_a(s)\) and \(B_a(s+\epsilon)/B_a(s)\) tend respectively to infinity and zero, whereas the two target levels differ from \(B_a(s)\) by \(O(1)\). At either test point \(A_a(x)/m\to 1-s\).

If \(z\in[\delta m,(1-\delta)m]\) and \(k=\lfloor z\rfloor\), then
\[
 |Z_m(-z)|\le \frac{(k+1)!(m-1-k)!}{m!}
             =\binom m{k+1}^{-1}.
\]
This follows by bounding the absolute factors below and above \(k\) by successive positive integers. The bound is exponentially small for any fixed \(\delta>0\). Thus \(Z_m(U(x_\pm))\) is exponentially small in \(m\).

At the other mode, \(Z_m(-(m-\tfrac12))\) has sign \((-1)^m\) and magnitude \(\binom{2m}{m}/4^m\asymp m^{-1/2}\). At \(m-\tfrac32\) the last factor has changed sign, so \(Z_m(-(m-\tfrac32))\) has sign \((-1)^{m-1}\) and magnitude \(\binom{2m-2}{m-1}/(2m\,4^{m-1})\asymp m^{-3/2}\). Since \(1-x_\pm\to1-s>0\), the second terms of (1) dominate and give opposite signs at \(x_-,x_+\). Hence a root lies between them and converges to \(s\). Every interior point is therefore a limit of such roots, giving the asserted density in the closed interval.