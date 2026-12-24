# Exact two-dependent hard-core optimum within stationary renewal processes

Research proof draft, 17 December 2026. Independently checked. This is a separate scope from the counterexample to the value \(1/3\), and is not an upper bound for general stationary two-dependent hard-core processes.

**Theorem.** Among stationary renewal processes on \(\mathbb Z\) which are hard-core and two-dependent, the largest occupation density is
\[
 p_*=(1-2q_*+3q_*^2)/2=0.3552934258\ldots ,
\]
where \(q_*\) is the unique root in \((4543/10000,4544/10000)\) of \(9q^4-4q^3-4q^2+4q-1=0\). The extremal stationary renewal law is unique.

Let \(p>0\) be the occupation density and \(q\) the return probability at time two from a renewal. By hard-core and pairwise independence at distances at least three, its renewal probabilities must be \(u_0=1,u_1=0,u_2=q,u_n=p\) for \(n\ge3\). The first-return generating function is thus \(F=1-(1-z)/D\), with \(D(z)=1-z+qz^2+(p-q)z^3\). Conversely, nonnegative coefficients of this \(F\) giving a probability law of finite mean \(1/p\) induce strong setwise two-dependence by the component argument in `holroyd-liggett-two-dependent-hard-core-counterexample.md`.

**Upper bound.** Values \(p\le 1/4\) are irrelevant. If \(q\le p\), then \(D(z)>0\) for \(0\le z\le1\) (use \(D(1)=p\)), and for \(z\ge1\) one has \(D(z)\ge 1-z+pz^2>0\). Since \(F\) is a non-polynomial rational series with nonnegative coefficients, Pringsheim's theorem supplies a positive-real pole; its numerator cannot cancel a root of \(D\) because their difference forces \(z=1\). Thus \(q>p\). Direct coefficient extraction gives
\[
 f_5=p(1-2q),\qquad f_6=-p^2-2pq+p+q^3,\qquad
 f_7=p(1-2q+3q^2-2p).
\]
The root \(q_*\) exists and is unique in the stated rational interval by opposite endpoint signs and positive derivative there, and \(p_*>0.35528\). At \((p_*,q_*)\) both \(f_6\) and \(f_7\) vanish by the displayed quartic. If \(p\ge p_*\), then \(f_5\ge0\) gives \(q\le1/2\), while \(f_7\ge0\) forces \(q\ge q_*\), since \(q>p>1/3\) and \(1-2q+3q^2\) is strictly increasing there. Now \(f_6\) decreases strictly in \(p\) on this rectangle and is convex in \(q\). At \(p=p_*\) it vanishes at \(q_*\) and equals \(1/8-p_*^2<0\) at \(1/2\). Thus \(f_6\ge0\) is possible here only at \((p_*,q_*)\).

**Attainment.** Set \(p=p_*,q=q_*\). The coefficients \(f_2=q,f_3=p,f_4=p-q^2,f_5=p(1-2q)\) are positive. As \(f_6=f_7=0\), the order-three recurrence yields \(f_8=(q-p)f_5>0\) and exactly
\[
 f_{8+j}=f_8[z^j]D(z)^{-1}\qquad(j\ge0).
\]
Indeed the initial \(j=0,1,2\) values after dividing by \(f_8\) are \(1,1,1-q\), and the subsequent recurrence is the reciprocal-denominator recurrence. We verify its coefficients are positive.

Write \(r\) for the real root of \(x^3-x^2+qx+p-q=0\) in \((0.484,0.485)\) and \(c=(q-p)/r\). All decimals in interval estimates here are exact rationals. The cubic is negative at \(0.484\) and positive at \(0.485\) uniformly for \(q\in[0.4543,0.4544]\) with \(p=(1-2q+3q^2)/2\): at each fixed \(x\) it decreases on this \(q\)-interval because its \(q\)-derivative is \(x+3q-2<0\), and endpoint substitution gives the signs. The bounds on \(p,q,r\) give \(0.204<c<0.205\). The factorization and partial fractions are
\[
 D(z)=(1-rz)(1-(1-r)z+c z^2),\qquad
 \frac1D=\frac{A}{1-rz}+\frac{B+Cz}{1-(1-r)z+c z^2},
\]
where \(A=r^2/(2r^2-r+c), B=1-A\), and \(C=cA/r\). The two other reciprocal poles are \(x\pm i y\), \(x=(1-r)/2\), \(y=\sqrt{c-x^2}>0.37\), of modulus \(\sqrt c\). Straight rational bounds give \(1.22<A<1.26\), \(-0.26<B<-0.22\), \(0<C<0.534\), and \(0<xB+C<0.478\). Consequently the second fraction's \(j\)-th coefficient has absolute value at most
\[
 c^{j/2}\sqrt{B^2+((xB+C)/y)^2}<1.32\,c^{j/2}.
\]
This formula follows from its constant coefficient \(B\), first coefficient \(2xB+C\), and the two complex recurrence roots. Since \(\sqrt c/r<0.936\), for \(j\ge2\) the last upper bound is less than \(1.32(0.936)^2 r^j<1.22r^j<A r^j\). The reciprocal-D coefficients of orders zero and one are both one, so all are positive. All poles lie outside the closed unit disk, and \(F(1)=1,F'(1)=1/p_*\). The stationary countdown construction therefore attains the claimed density. Its unique gap law, and the uniquely determined stationary version with its finite mean, prove renewal extremal uniqueness.

**Boundary.** A general stationary two-dependent hard-core process need not be a renewal process. For example, take indicators of local maxima of independent uniforms. Its probabilities of an occupied gap-two chain of lengths one, two, three are \(1/3,\ 2/15,\ 17/315\), respectively by alternating permutations of sizes three, five, seven. The length-three probability is not \((2/15)^2/(1/3)=4/75\). Thus the renewal upper argument does not automatically control the original unrestricted maximum.
