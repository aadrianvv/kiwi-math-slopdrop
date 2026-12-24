# An exponential-in-excess face bound for central cube sections

Research manuscript. The proof passed an independent adversarial audit; literature priority remains provisional. This is a quantitative partial result towards Kalai's 1989 total-face conjecture, not a proof of that conjecture, nor of its exact codimension-two case.

**Theorem.** Let \(P\) be a \(d\)-dimensional centrally symmetric convex polytope with \(2(d+k)\) facets, where \(k\ge0\), and count all nonempty faces including \(P\). Then, for an absolute \(C\),
\[
                         s(P)\ \ge\ 3^d e^{-Ck}.                 \tag{1}
\]
The same bound holds with \(k=m-d\) for any \(d\)-dimensional central section of the \(m\)-cube, independently of simplicity or degeneracies. The argument gives the explicit bound
\[
                  s(P)\ \ge\ \frac{3^d}{(222264)^k}.        \tag{2}
\]
No attempt is made to optimize these constants. By polarity, the facet-pair hypothesis can instead be imposed on vertex pairs.

In particular, \(k=o(d)\) guarantees \(s(P)\ge 3^{d-o(d)}\), and for each \(\epsilon>0\) a sufficiently small fixed positive linear excess \(k\le c_\epsilon d\) guarantees \(s(P)\ge(3-\epsilon)^d\) (taking \(0<\epsilon<3\) for this notation). For example (2) gives \(s(P)\ge3^d/222264^{d/50}>(2.34)^d\) when the number of excess facet pairs is at most \(d/50\). There is also a simple exact bound above \(3^d\) for incoherent section normals in §5.

## 1. Face patterns and normalization

A full-dimensional origin-symmetric \(d\)-polytope with \(m\) facet pairs has description \(|\ell_i(x)|\le1\), \(1\le i\le m\). The \(\ell_i\) span the dual space by boundedness, so \(x\mapsto(\ell_i(x))_i\) identifies it with a central section of \([-1,1]^m\). Conversely start from a section \(P=\ker A\cap[-1,1]^m\), where \(A\) is a real \(k\times m\) matrix of rank \(k\). The case \(k=0\) is the cube itself. Multiply \(A\) on the left by an invertible matrix so that \(AA^{\mathsf T}=I_k\). Write \(a_i\) for its columns.

A vector \(\sigma\in\{-1,0,1\}^m\) encodes the relative interior of a cube face: coordinates marked \(\pm1\) are fixed at that sign, and those marked 0 are free in \((-1,1)\). Call a pattern feasible if this relative interior meets \(\ker A\). Each feasible pattern gives the nonempty face of \(P\) obtained by imposing its signed active equalities, because those equalities are supported by cube facet inequalities restricted to \(P\). Two distinct feasible patterns cannot give the same face: an equality fixed by one pattern but not the other would contradict existence of the latter's relative-interior witness, and differing fixed signs cannot both occur. In particular
\[
           s(P)\ \ge\ 3^m\Pr\{\text{uniform ternary }\sigma
                                      \text{ is feasible}\}.   \tag{3}
\]
This injection requires neither a generic slice nor a generic pattern. If a subset \(I\) of free coordinates has rank \(k\), its full zonotope is \(Z_I=\sum_{i\in I}[-a_i,a_i]\). Whenever \(-\sum_{i:\sigma_i\ne0}\sigma_i a_i\) is in \(\operatorname{int}Z_I\), feasibility follows by choosing coefficients in \((-1,1)\) on \(I\) and setting the other free coordinates to zero. Here the image of the open coefficient cube is the interior of its rank-\(k\) image (for example move an interior target slightly radially outward in the closed image, and shrink the resulting coefficients).

## 2. A random reserve has enough quadratic and volumetric mass

Independently reserve each coordinate with probability \(q=1/9\) to get \(I\). Let \(M_I=\sum_{i\in I}a_i a_i^{\mathsf T}\), so \(0\le M_I\le I_k\). Cauchy–Binet gives
\[
       \mathbb E\det M_I
        =q^k\sum_{\substack{B\subset[m]\\|B|=k}}\det(A_B)^2=q^k .
\]
Since \(0\le\det M_I\le1\), it follows that
\[
        \Pr\{\det M_I\ge q^k/2\}\ \ge\ q^k/2.                    \tag{4}
\]
Fix a reserve satisfying this event. Set \(K_I=Z_I\cap \sqrt{k}B_2^k\), a full-dimensional centrally symmetric convex body.

Take \(U_i\) independent uniform on \([-1,1]\) for \(i\in I\). The vector \(V=\sum_{i\in I}a_iU_i\) has covariance \(M_I/3\), hence \(\Pr\{\|V\|_2\le\sqrt{k}\}\ge2/3\). The density of \(M_I^{-1/2}V\) is at most \(2^{-k/2}\): the row-orthonormal matrix \(M_I^{-1/2}A_I\) identifies its pushforward with an orthogonal marginal, and the sharp marginal-density bound [Livshyts–Paouris–Pivovarov, Theorem 1.1](https://arxiv.org/abs/1507.07949) gives \(2^{k/2}\) for the unit cube of side length 1; dilation by 2 gives the stated factor. If \(|I|=k\), the map is square orthogonal and the density bound \(2^{-k}\le2^{-k/2}\) is immediate. Equivalently one can use the cube-case bound of Ball or the absolute-constant bound of [Rudelson–Vershynin, Theorem 1.1](https://arxiv.org/abs/1402.4492). Thus \(V\), supported in \(Z_I\), has density at most \(2^{-k/2}/\sqrt{\det M_I}\), and
\[
             \operatorname{vol}_k(K_I)
                  \ \ge\ (2/3)\,2^{k/2}\sqrt{\det M_I}.          \tag{5}
\]

Cover the ball \(\sqrt{2k}B_2^k\) by translates of \((3/4)K_I\) using a maximal \((3/4)K_I\)-separated choice of centers in that ball (differences lie outside the interior of the indicated body, and ties may be assigned). The interiors of the \((3/8)K_I\) translates at these centers are disjoint, and the translates lie in the ball of radius \((\sqrt2+3/8)\sqrt k\). Bound the latter volume by \((\sqrt{2\pi e}(\sqrt2+3/8))^k\), for example by integrating a Gaussian lower bound on the ball. Comparing with (5), the number \(N\) needed satisfies
\[
       N\le\frac{3}{2}\,\frac{\big[(8/3)(\sqrt2+3/8)
                        \sqrt{\pi e}\big]^k}{\sqrt{\det M_I}}
         \ \le\ 3\cdot42^k.                                      \tag{6}
\]
The last step uses \(\sqrt{\det M_I}\ge3^{-k}/\sqrt2\) and
\(8(\sqrt2+3/8)\sqrt{\pi e}<42\). Assign each point of the covered ball to a first covering translate to get a measurable partition \(C_1,\dots,C_N\).

## 3. Coupling residual signs without conditioning away uniform ternary

Given \(I\), set \(\sigma_i=0\) for \(i\in I\). Independently in the remaining coordinates choose fair signs \(X_i\), and set \(Y_i=X_i\) with probability \(1/4\) and \(Y_i=-X_i\) otherwise. Then set \(\sigma_i=(X_i-Y_i)/2\). Conditional on nonreservation its law is \(0,\pm1\) with probabilities \(1/4,3/8,3/8\); the unconditional law in **every** coordinate is uniform ternary, since \(q+(1-q)/4=1/3\) and \((1-q)3/8=1/3\). The law is coordinatewise independent before we estimate the success event. We condition on \(I\) only to make the geometric reserve and partition deterministic.

Write \(S(X)=\sum_{i\notin I}a_iX_i\) and similarly \(S(Y)\). For uniform \(X\) the variance trace is at most \(k\), so \(\sum_j p_j\ge1/2\) for \(p_j=\Pr\{S(X)\in C_j\}\). The pair \(X,-Y\) is \(1/2\)-correlated in the usual independent-bit sign-noise model. On the uniform Boolean cube, the reverse Bonami–Beckner inequality for two sets \(B,D\) and correlation \(1/2\) gives
\[
            \Pr\{X\in B,\ -Y\in D\}\ge
                 \Pr\{X\in B\}^{2}\Pr\{X\in D\}^{2}.             \tag{7}
\]
Indeed use \(p=q=1/2\) in the two-function form with correlation at most \(\sqrt{(1-p)(1-q)}\); see [Mossel–O'Donnell–Regev–Steif–Sudakov, §3.1–3.2, equation (4) or Theorem 3.4 with equal-mass sets](https://arxiv.org/abs/math/0410560). The empty residual cube causes no difficulty, with its one point and the same inequality directly.

Apply (7) to \(B=\{x:S(x)\in C_j\}\), \(D=-B\), both of mass \(p_j\). The events that \(S(X),S(Y)\) land in the same individual cell are disjoint. Since \(D=-B\) makes the second condition exactly \(S(Y)\in C_j\), their total conditional probability is at least
\[
                  \sum_j p_j^4\ge\frac{(1/2)^4}{N^3}.           \tag{8}
\]
On that event \((S(X)-S(Y))/2\in (3/4)K_I\subset\operatorname{int} Z_I\). It is precisely the signed sum from the fixed nonzero \(\sigma_i\); by symmetry its negative also belongs to this interior. All coordinates in \(I\) are free, so §1 proves feasibility.

## 4. Count and comparison to prior scope

Combining (4), (6), and (8) yields
\[
   \Pr\{\sigma\text{ feasible}\}
             \ge (q^k/2)\frac{1}{16(3\cdot42^k)^3}
             =\frac{(9\cdot42^3)^{-k}}{864}.
\]
The injection (3) multiplies this by \(3^{d+k}\), so \(s(P)\ge 3^d/(864\cdot222264^k)\), since \(3\cdot42^3=222264\). Now apply this bound to the Cartesian power \(P^t\): it has dimension \(td\), excess \(tk\), and exactly \(s(P)^t\) nonempty faces since every nonempty face of a product is the product of nonempty faces. For sections, take the Cartesian power in the product cube. Taking the \(t\)-th root and letting \(t\to\infty\) removes the scalar prefactor and proves (2). These estimates are uniform in \(d,k,A\); no random polytope, random orientation of the section, lower bound on individual column size, general position, or restriction on support multiplicities is used.

[Kalai's later discussion](https://gilkalai.wordpress.com/2021/01/10/open-problem-session-of-huji-combsem-problem-5-gil-kalai-the-3%E1%B5%88-problem/) restates the exact \(3^d\) bound with no facet restriction from his [1989 problem paper](https://doi.org/10.1007/BF01788696). The universal full base is already known for simplicial and hence simple centrally symmetric polytopes by [Stanley's theorem](https://klein.mit.edu/~rstan/pubs/pubfiles/74.pdf), and for unconditional and proper locally anti-blocking polytopes by [Sanyal–Winter](https://arxiv.org/abs/2308.02909); the theorem here is meant for arbitrary, potentially nonsimple/nonunconditional degeneracies with small facet excess. [Kitamura, Lemma 4.1](https://github.com/KitaKen1/kalai-three-pow-five) proves the exact central hyperplane case for cubes, and [Wu–Peng, 2026](https://hexagonmath.org/2611.01416v1) extend it to single central cuts of all Hanner polytopes. Their closing discussion explicitly notes the exact all-codimension cube reduction and a limitation of the linear \(\mathbb F_3\) surjection argument. The present coupling neither assumes nor extends such a surjection. Expected face counts of [random cube sections](https://doi.org/10.1007/PL00009493), exact vertex-count inequalities in special classes, and maximal flag counts concern different questions. Targeted searches did not locate the deterministic \(3^d\exp(-O(k))\) statement for all near-cube central sections; final priority remains provisional.

## 5. A separate exact sufficient condition in the same representation

For reference, the same face injection gives a simple full Kalai inequality under uniformly small leverage. If \(\max_i\|a_i\|_2\le\tau\le(12\sqrt k)^{-1}\) and \(k\ge1\), then
\[
                           s(P)\ge (7/9)\,3^{d+k}>3^d.           \tag{9}
\]
Here \(\|a_i\|_2^2\) is the \(i\)-th diagonal entry of orthogonal projection onto \((\ker A)^\perp\), so the condition is independent of the chosen row-orthonormal representation. To see the bound, take the independent uniform ternary \(\sigma\) directly, put \(I=\{i:\sigma_i=0\}\) and \(S=\sum_{\sigma_i\ne0}\sigma_i a_i\). Then
\[
 \mathbb E\|M_I-I_k/3\|_F^2
       =(2/9)\sum_i\|a_i\|_2^4\le(2/9)\tau^2k,\qquad
 \mathbb E\|S\|_2^2=(2/3)k .
\]
With probability at least \(1-8\tau^2k\) one has \(M_I\ge I_k/6\), and then all unit \(v\) satisfy \(h_{Z_I}(v)=\sum_{i\in I}|v\cdot a_i|\ge\sum_{i\in I}(v\cdot a_i)^2/\tau\ge1/(6\tau)\). With probability at least \(1-24\tau^2k\) one has \(|S|<1/(6\tau)\). No independence of these events is needed: the joint probability is at least \(1-32\tau^2k\ge7/9\). Hence \(-S\in\operatorname{int}Z_I\) on that event and (3) gives (9). This is only an additional hypothesis, compatible with nongeneric sections; it is not an exact solution for unrestricted positive codimension.

The [face-profile companion](kalai-near-cube-face-profile.md) proves the corresponding exponential growth independently at every face dimension when \(k=o(d)\).
