# Sharp fourth polar pairing moments in every dimension

**Theorem.** For every origin-symmetric convex body \(K\subset\mathbb R^d\) with interior, \(d\ge2\), and its polar \(K^\circ=\{y:x\cdot y\le1\ \forall x\in K\}\),
\[
 \boxed{\displaystyle
 \int_K\int_{K^\circ}(x\cdot y)^4\,dy\,dx
 \ \le\ \frac{3d}{(d+2)(d+4)^2}|B_2^d|^2 .}
\]
Equality holds exactly for centered ellipsoids. More generally, let \(\varphi\) be even, proper, lower semicontinuous, and convex, with \(F=e^{-\varphi}\) and \(G=e^{-\varphi^*}\) both having positive finite integral. Then
\[
 \int_{\mathbb R^d}\int_{\mathbb R^d}(x\cdot y)^4 F(x)G(y)\,dy\,dx
 \ \le\ 3d(d+2)(2\pi)^d,
\]
with equality exactly for \(\varphi(x)=x^TAx/2+c\), \(A\) positive definite.

**Scope and priority.** The [2010 AIM Mahler/duality problem list, Problem 17, p. 3](https://aimath.org/WWN/mahlerduality/mahlerduality.pdf#page=3) attributes to Paouris the extension of Kuperberg's two pairing-moment questions to general powers. The theorem answers the fourth-power case of the *unnormalized* question in all dimensions. The normalized probability-moment conjecture is false for every fixed positive power in sufficiently large dimensions, as a direct consequence of [Klartag 2018, Proposition 1.5](https://arxiv.org/abs/1710.08084). Indeed, Klartag’s examples have $|Z|\le 1$ and $\mathbb E Z^2\ge c>0$ uniformly in dimension for independent uniform $X,Y$ on $K,K^\circ$ and $Z=X\cdot Y$. Thus $\mathbb E|Z|^p\ge c$ for $0<p\le 2$, and $\mathbb E|Z|^p\ge c^{p/2}$ by Jensen for $p\ge 2$. For the ball the second moment tends to zero, hence so does every fixed positive moment by boundedness. [Faifman, Theorems D–E and §8](https://arxiv.org/pdf/2012.12159#page=4) proved the higher even moment inequalities under unconditionality; here there is no coordinate-reflection hypothesis. The all-dimensional sharp unnormalized second moment is the distinct [Böröczky–Patsalos–Saroglou theorem](https://arxiv.org/html/2602.20325v3). We use their directional argument with Lehec's Yao–Yao partitions and a different fourth-moment weight, and establish a new sharp rank-one leverage inequality for the integration step. For discrete measures, this is an exact fourth-power total sensitivity bound in the sense of [Woodruff–Yasuda, NeurIPS 2023](https://proceedings.neurips.cc/paper_files/paper/2023/hash/746d2254f6892f3badadb07cc9c0f0da-Abstract-Conference.html); the standard Lewis inequality there has upper bound \(d^2\). No exact prior for the unrestricted polar fourth moment or the sharp leverage inequality was located in targeted searches. No higher moment or all-radius Funk statement is made.

## 1. Sharp fourth-power leverage

For a finite positive measure \(\mu\) on \(\mathbb R^d\) with finite fourth moment and not supported on any proper linear subspace, set
\[
 L_4(\mu)=\int \sup_{v\ne0}\frac{|v\cdot y|^4}{\int |v\cdot z|^4\,d\mu(z)}\,d\mu(y).
\]
Then
\[
             L_4(\mu)\le \frac{d(d+2)}3.                         \tag{1}
\]
It is invariant under invertible linear pushforward by substituting the transposed map in \(v\). Choose a fourth-order Lewis position by minimizing \(\int |Ay|^4\,d\mu(y)\) over \(\det A=1\). By polar decomposition it suffices to use positive definite \(A\). The minimum over unit \(u\) of \(\int|u\cdot y|^4\,d\mu(y)\) is positive, so an objective sublevel bounds the largest eigenvalue of \(A\); determinant one bounds its smallest eigenvalue away from zero. A minimizing \(A\) thus exists. Variations by left multiplication with \(\exp(tH)\), for symmetric trace-free \(H\), give \(\int |y|^2 yy^T\,d\mu(y)\) scalar in this position. Normalizing the angular pushforward of \(|y|^4d\mu(y)\) gives a probability \(\tau\) on the unit sphere satisfying
\[
                       \int yy^T\,d\tau(y)=I/d.
\]
Writing \(M(v)=\int(v\cdot y)^4\,d\tau(y)\), the leverage integral is now \(\int\max_{|v|=1}(v\cdot y)^4/M(v)\,d\tau(y)\). The atom at zero, if any, contributes zero. All denominators on the unit sphere are positive.

For a unit vector \(v\) write \(U_v=vv^T-I/d\) and \(a=1/d\), \(b=1-1/d\). Use the Frobenius inner product on the space of symmetric trace-free \(d\times d\) matrices. Let \(T=\int U_y\otimes U_y\,d\tau(y)\) be the positive semidefinite covariance operator on this space, and \(T^\dagger\) its inverse on its range, extended by zero on its kernel. We have \(U_y\in\operatorname{ran}T\) for \(\tau\)-a.e. \(y\): for every vector in a finite basis of \(\ker T\), its inner product with \(U_y\) has square integral zero. Fix such a \(y\), put \(q=\langle U_y,T^\dagger U_y\rangle\), and for any unit \(v\) put \(t=\langle U_v,TU_v\rangle\). Isotropy gives
\[
 M(v)=a^2+t,\qquad
 (v\cdot y)^2=a+\langle U_v,U_y\rangle\le \min\{1,a+\sqrt{tq}\}.
\]
The last inequality uses both the rank-one nature of \(vv^T,yy^T\) and Cauchy–Schwarz for \(T,T^\dagger\). Also \(\|U_y\|_{\mathrm F}^2=b\) and \(M(y)\le\int(y\cdot z)^2\,d\tau(z)=1/d\), so another such Cauchy–Schwarz gives
\[
                      q\ge\frac{b^2}{M(y)-a^2}\ge d-1 .
\]
The first denominator is positive since \(U_y\) is nonzero and belongs to the range.

As a function of \(t\ge0\), the bound \(\min(1,a+\sqrt{tq})^2/(a^2+t)\) attains its unique maximum at \(t=b^2/q\). Before that cutoff, the derivative of the positive square root as a function of \(r=\sqrt t\) has the sign of \(a\sqrt q-r\); since \(b/\sqrt q\le a\sqrt q\), it is strictly increasing up to the cutoff. Afterward the denominator increases and the numerator is one. Thus the point leverage is at most
\[
                   \frac{1}{a^2+b^2/q}.
\]
This is strictly increasing and strictly concave in \(q>0\). Since \(\int q\,d\tau=\operatorname{tr}(T^\dagger T)=\operatorname{rank}T\le(d-1)(d+2)/2\), Jensen bounds the total by
\[
 \frac{1}{d^{-2}+((d-1)/d)^2/((d-1)(d+2)/2)}=\frac{d(d+2)}{3},
\]
as claimed.

If equality holds in (1), \(T\) has full rank on the trace-free space and \(q=(d-1)(d+2)/2\) almost surely by strict concavity. The pointwise maximum is attained by compactness, and equality requires \(t=b^2/q\) and \((v\cdot y)^2=1\), so \(v=\pm y\). In particular \(M(y)=3/[d(d+2)]\) almost surely. Let \(\mathcal T=\int y^{\otimes4}\,d\tau(y)\) and let \(\mathcal T_{\rm sph}\) be the analogous tensor for uniform spherical probability. Put \(c_d=3/[d(d+2)]\), the spherical fourth moment in any unit direction (by rotational invariance and the trace identity \(|y|^4=1\)). Then \(\langle\mathcal T,\mathcal T_{\rm sph}\rangle=\|\mathcal T_{\rm sph}\|^2=c_d\), while \(\|\mathcal T\|^2=\int M(y)d\tau(y)=c_d\). Thus \(\mathcal T=\mathcal T_{\rm sph}\), and \(M(v)=c_d|v|^4\) for every \(v\). Conversely a rotational fourth-moment tensor yields equality by choosing \(v=y\).

## 2. The directional bound for a Fenchel pair

Both \(F,G\) are positive on a neighborhood of zero and have all positive moments finite. Indeed an even convex potential with a positive integral of its exponential has a full-dimensional convex finiteness domain containing a neighborhood of zero; the potential is finite and bounded on a smaller ball. A sublevel containing that ball is bounded, as an unbounded convex set containing a ball has infinite volume. Convexity on rays beyond the bounded sublevel supplies a common linear growth lower bound. The same argument applies to the even convex conjugate.

Write \(M_F(u)=\int|x\cdot u|^4F(x)\,dx\) and define \(M_G(v)\) likewise; put \(m=\int x_1^4e^{-|x|^2/2}\,dx=3(2\pi)^{d/2}\). For any unit \(u\) there exists \(v\) with \(u\cdot v=1\) such that
\[
                      M_F(u)M_G(v)\le m^2.                       \tag{2}
\]
Here is the directional proof, using [Theorem C and §§3–4 of Böröczky–Patsalos–Saroglou](https://arxiv.org/html/2602.20325v3). Apply the even-measure Yao–Yao equipartition to \(|x\cdot u|^4F(x)\,dx\), based on \(u^\perp\) and centered at zero. Its axis, normalized to have dot product one with \(u\), is \(v\). Its cones have the form \(C+\mathbb R_+(\pm v)\), with \(C\subset u^\perp\) simplicial. The determinant-one shear \(S\) fixing \(u^\perp\) and taking \(v\) to \(u\) preserves the primal directional weight. Use \(\widetilde F(x)=F(S^{-1}x)\), \(\widetilde G(y)=G(S^Ty)\); the latter has moment \(M_G(v)\) in direction \(u\). The sheared cones \(B=C+\mathbb R_+(\pm u)\) and their positive dual cones \(B^+=\{y:y\cdot x\ge0\ \forall x\in B\}\) each form a partition up to null boundaries. For the latter property one can also induct on the definition of a Yao–Yao partition: put its initial axis normal to its base by a linear shear, dualize the two direct products with half-rays, use induction in the base, and undo the contragredient shear.

For each \(B\), an invertible block map \(Q\) preserving \(u^\perp\) and taking \(u\) to \(\pm e_1\) (in coordinates with \(u=e_1\)) sends \(B\) to the positive orthant, while \(Q^{-T}\) sends \(B^+\) to the same orthant. We can take \(|\det Q|=1\) by scaling its transverse part, without changing the cones or the first coordinate in absolute value. Both transforms preserve the Fenchel product inequality \(F_1(x)G_1(y)\le e^{-x\cdot y}\) for the resulting densities. On the positive orthant put \(x_i=e^{s_i}\). The fourth moment integral is then the integral of the log-coordinate density \(f(s)=e^{4s_1+\sum s_i} F_1(e^s)\), and similarly for \(g\). With
\[
 h(s)=\exp\!\left(4s_1+\sum_i s_i-\tfrac12\sum_i e^{2s_i}\right),
\]
the Fenchel bound gives \(h((s+t)/2)\ge\sqrt{f(s)g(t)}\). Prékopa–Leindler bounds the product of the two cone moments by \((\int h)^2=(m/2^d)^2\). Every primal cone has moment \(M_F(u)/2^d\), so summing its dual bound over all \(2^d\) dual cones proves (2). In particular by homogeneity
\[
                 M_F(y)\le m^2\sup_{v\ne0}\frac{|v\cdot y|^4}{M_G(v)}
                 \quad(y\in\mathbb R^d).
\]
Integrating in \(G(y)\,dy\) and using (1) proves the functional bound, since \(m^2d(d+2)/3=3d(d+2)(2\pi)^d\).

## 3. Equality and the convex-body statement

Suppose there is functional equality. The leverage integral for \(G(y)\,dy\) is maximal; by paired determinant-one changes of primal and dual coordinates we may put \(G\) in the Lewis position of §1. Its fourth directional moment \(M_G(v)\) is now a fixed positive constant times \(|v|^4\). The directional inequality integrated in \(G\) must be equality for all unit directions: its deficit is continuous and homogeneous, and \(G\) is positive on a ball. For any of these directions \(u\) and any selected partition axis \(v\) with \(u\cdot v=1\), (2) and the pointwise equality give \(|v|\le1\). Thus \(v=u\); no initial shear is needed. Every paired-cone Prékopa–Leindler inequality in the proof of (2) is then equality, because their finitely many nonnegative deficits sum to zero.

The [Prékopa–Leindler–Dubuc equality theorem, in the form of BPS Theorem 2.1](https://arxiv.org/html/2602.20325v3) implies \(f(s)=a_0h(s-w)\) a.e. on the log chart, with \(a_0>0,w\in\mathbb R^d\). Undoing the weight, exponentials, and block map \(Q\) shows \(F(x)=c_B\exp(-x^TA_B x/2)\) a.e. on each cone interior, where \(c_B>0\), \(A_B\) is positive definite, and \(u\) is one of its eigenvectors since \(Q\) preserves the splitting at \(u\). Already for one partition this makes the convex finiteness domain of \(\varphi\) dense, hence all of \(\mathbb R^d\): around any point choose the vertices of a full-dimensional simplex containing it strictly, perturb them into the dense domain, and use convexity. Thus \(\varphi\) is continuous and each cone formula holds pointwise in its interior.

Fix one partition and one of its cone interiors. For every unit direction \(u\), an interior cone of the \(u\)-partition intersects that fixed open set in a nonempty open set, since their boundaries form a finite union of hyperplanes. There the two quadratic polynomials agree, so the fixed cone's \(A_B\) has \(u\) as eigenvector. It follows that \(A_B\) is scalar. This applies to every cone of the fixed partition. Continuity at zero makes their amplitudes \(c_B\) equal, and continuity across any nonzero shared boundary point makes the scalar quadratic coefficients equal. The finite closed spherical cone cover has connected intersection graph because \(S^{d-1}\) is connected. Hence \(F\) is one radial Gaussian in this position, and undoing the linear changes gives the stated positive definite quadratic potential. Every such potential attains equality by paired linear changes and Gaussian integration.

Finally take \(\varphi(x)=\|x\|_K^2/2\), with conjugate \(\|y\|_{K^\circ}^2/2\) by radial optimization. For any homogeneous polynomial \(P\) of degree four, polar integration gives
\[
 \int_{\mathbb R^d}P(x)e^{-\|x\|_K^2/2}\,dx
  =\left((d+4)\int_0^\infty r^{d+3}e^{-r^2/2}\,dr\right)\int_K P(x)\,dx .
\]
The factor is independent of \(K\), and applying it twice gives the stated body bound by comparing with the ball. The normalized fourth pairing moment of the ball is \((d/(d+4))^2\cdot3/[d(d+2)]\) by radial and angular integration. The functional equality case says exactly that \(\|\cdot\|_K^2\) is a positive quadratic form.
