# The exact exponential rate of the partial-isomorphism deficit

This companion treats the same evaluation groups as *Endomorphisms can outnumber partial isomorphisms exponentially*, not a separate answer to the old equality question. For each odd prime \(p\), let \(B=\mathbb F_p^b\), \(W=\mathbb F_p^2\), \(U=\operatorname{Hom}(B,W)\), and \(G=G_{p,b}=U\oplus B\oplus W\) with group law from the alternating bracket
\[
[(A,x),(A',x')]=Ax'-A'x
\]
using half the bracket as the central correction. As explained in the main proof, subgroups and subgroup homomorphisms are linear in these coordinates, and the center and commutator subgroup both equal \(W\).

**Theorem.** As \(b\to\infty\), uniformly over odd primes \(p\),
\[
\log_p|\operatorname{End}(G_{p,b})|=6b^2+O(b),\qquad
\log_p|\operatorname{PIso}(G_{p,b})|=\tfrac92 b^2+O(b).
\]
Consequently \(\log_p(|\operatorname{PIso}|/|\operatorname{End}|)=-\tfrac32b^2+O(b)\); the quadratic exponent in the reverse-gap construction is exact.

## 1. The missing lower estimate on partial isomorphisms

In \(G^2\) fix the full central graph \(C=\{(w,w):w\in W\}\); after quotienting by \(C\), the bracket is the evaluation form on \(\operatorname{Hom}(B',W)\oplus B'\), \(B'=B\oplus B\), by replacing \((A_1,A_2)\) with the combined map \((-A_1,A_2)\). For each \(t\)-space \(T\le B'\), let \(S\) be the graph of a linear \(F:T\to\operatorname{Hom}(B',W)\) for which \(F(x)y\) is symmetric on \(T\times T\). Such graphs are isotropic and have zero kernel upon projecting to \(T\). There are precisely \(p^{4bt-2\binom t2}\) possible \(F\) for each \(T\).

Choose \(F\) uniformly among that linear space. For each nonzero \(x\in T\), \(F(x)\) is uniform on \(\operatorname{Hom}(B',W)\). To see surjectivity of this evaluation map, make \(x\) the first element of a basis of \(T\): the first row of a symmetric \(W\)-valued bilinear form on \(T\) can be prescribed arbitrarily, and the values of \(F(x)\) on a complement to \(T\) are unconstrained. Hence \(A_i(x)\) is uniform on \(\operatorname{Hom}(B,W)\) for either side. For \(S\to U\oplus B\) on side \(i\) to have a nonzero kernel, some nonzero \(x\) in the kernel of \(T\to B\) on that side must have \(A_i(x)=0\). Each of the two kernels has at most \(p^b\) elements, so a union bound gives failure probability at most \(2p^{-b}\). For every \(b\ge1\), the surviving fraction is at least \(1/3\).

For each surviving \(S\), take the linear subspace \(H=S\oplus C\) of \(G^2\) using its noncentral coordinates to lift \(S\). It is a subgroup because its commutators lie in \(C\). Both projections are injective: for a zero projection, first the noncentral projection forces the \(S\)-component to be zero, then injectivity on the central graph forces the \(C\)-component to be zero too. Thus \(H\) is the graph of a partial isomorphism. Distinct \(S\) give distinct \(H\). The elementary lower bound \(\begin{bmatrix}2b\\t\end{bmatrix}_p\ge p^{t(2b-t)}\) now gives
\[
|\operatorname{PIso}(G)|\ge (1-2p^{-b})\,p^{6bt-2t^2+t}.
\]
Taking \(t=\lfloor3b/2\rfloor\) gives the desired lower estimate, uniformly in \(p\). The upper estimate is the one in the main proof.

## 2. The missing upper estimate on endomorphisms

An endomorphism induces a linear \(L:W\to W\) on the commutator subgroup and a linear map \(M:V\to V\) on \(V=U\oplus B=G/W\). For fixed \(M,L\), at most \(p^{6b}\) choices remain for the central component of the map on \(V\). Write \(\beta\) for the evaluation bracket on \(V\); the condition is
\[
\beta(Mv,Mw)=L\beta(v,w)\qquad(v,w\in V).
\tag{1}
\]

If \(L=0\), the image of \(M\) is isotropic. Use the same isotropic count as in the main proof but now in \(U\oplus B\), letting \(t\le b\) be the dimension of its \(B\)-projection and \(u\le2(b-t)\) its kernel dimension there. Weight that count by at most \(p^{3b(u+t)}\) maps into each possible image. Using \(\begin{bmatrix}m\\i\end{bmatrix}_p\le2p^{i(m-i)}\), the exponent after ignoring the two constant factors \(2\) is
\[
6bt-2t^2+(5b-3t)u-u^2+t .
\]
It is increasing in \(u\) on the allowed interval, since the derivative at \(2(b-t)\) is \(b+t>0\). At that endpoint it is \(6b^2-2bt+t\le6b^2\). This bounds the \(L=0\) contribution, including central lifts, by \(4(b+1)(2b+1)p^{6b^2+6b}\).

If \(L\ne0\), fix a linear functional \(\lambda\) on \(W\) with \(\lambda L\ne0\). The scalar alternating forms \(\lambda\beta\) and \(\lambda L\beta\) both have rank \(2b\): for each nonzero functional \(\mu\), the radical of \(\mu\beta\) consists exactly of \((A,0)\) with \(\mu A=0\). Compose \(M\) with projection to the symplectic quotient for \(\lambda\beta\). Equation (1) says the pullback form is \(\lambda L\beta\). Its rank forces this projected map to be onto the \(2b\)-dimensional target quotient, so its kernel is exactly the radical for \(\lambda L\beta\). It therefore factors as a symplectic isometry between two fixed quotients. There are \(|\operatorname{Sp}(2b,p)|\le p^{2b^2+b}\) choices, by counting symplectic bases, and at most \(p^{3b^2}\) lifts \(V\to V\) from that quotient map. For each \(L\ne0\) there are therefore at most \(p^{5b^2+7b}\) endomorphisms counting central components. There are at most \(p^4\) choices of \(L\).

The lower bound \(p^{6b^2+6b}\) is from the main proof by mapping the full abelianization into the fixed abelian subgroup \(U\oplus W\). The two upper bounds together give the asserted asymptotic; all discarded polynomial factors and linear exponents are uniform in \(p\ge3\).
