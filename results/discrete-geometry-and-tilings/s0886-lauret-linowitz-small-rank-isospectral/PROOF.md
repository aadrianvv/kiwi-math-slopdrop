# Nonisomorphic almost-conjugate subgroups of compact \(G_2\)

Research draft, 18 December 2026. Independently checked internally; not externally peer reviewed.

The \(G_2\) case of [Lauret–Linowitz, Question 7.5, NYJM 30 (2024), p. 714](https://nyjm.albany.edu/j/2024/30-31v.pdf#page=33) has a positive answer. There are nonisomorphic finite subgroups \(H_1,H_2\) of order 32 of compact \(G_2\) with the same intersection counts with every \(G_2\)-conjugacy class. Consequently \(G_2\) with any bi-invariant metric covers two compact Laplace-isospectral manifolds that are not homeomorphic. This also removes the \(G_2\) exception in the isospectral existence conclusion of their Theorem 1.16, not just in the group formulation.

The question also appears in [Lauret's December 2022 post](https://mathoverflow.net/questions/437030/almost-conjugate-subgroups-of-compact-simple-lie-groups). A [December 2026 Lean result on Left to Solve](https://lefttosolve.com/p/mo-437030), with statement review pending there, concerns the distinct preliminary assertion about two displayed subgroups of \(\mathrm{SO}(6)\); its formal target does not treat \(G_2\). Published structure results of [Cohen's 1980 octonion-automorphism classification, §1](https://ir.cwi.nl/pub/7409/7409D.pdf#page=6) describe the maximal torus and Weyl actions used below. We did not locate an earlier almost-conjugacy comparison for the pair constructed here.

## 1. A block with explicit \(G_2\)-conjugacy classes

Write an octonion as \((x,y)\in\mathbb H\oplus\mathbb H\), with multiplication \((x,y)(x',y')=(xx'-\overline{y'}y,\ y'x+y\overline{x'})\). For unit quaternions \(p,q\) the map
\[
 (x,y)\longmapsto (p x p^{-1},q y p^{-1})
\]
is an automorphism, as follows by substitution in this multiplication law. The maps form an image of \(\operatorname{Sp}(1)\times\operatorname{Sp}(1)\) with kernel \(\{(1,1),(-1,-1)\}\): acting identically on the first component forces \(p=\pm1\), and then on the second forces \(q=p\). Denote the image of \((p,q)\) by \([p,q]\).

If \(p,q\) are unit quaternions of angles \(\alpha,\beta\) (real parts \(\cos\alpha,\cos\beta\)), their images can be conjugated with the two unit-quaternion factors to \([e^{i\alpha},e^{i\beta}]\). The seven-dimensional real action on imaginary octonions has one fixed axis and three planar rotation angles
\[
                    2\alpha,\quad \alpha+\beta,\quad \alpha-\beta                 \tag{1}
\]
up to signs. The first comes from quaternion conjugation on \(\operatorname{Im}\mathbb H\). On the other four real coordinates, split \(\mathbb H=\mathbb C\oplus\mathbb Cj\) for the fixed unit \(i\); left multiplication by \(q\) and right multiplication by \(p^{-1}\) then yield rotations of angles \(\beta-\alpha\) and \(\beta+\alpha\).

For clarity, here equality of the unordered folded angles in (1) suffices for conjugacy **in \(G_2\)**, not only in \(\mathrm{SO}(7)\). A maximal torus of \(G_2\), on this representation, has signed angles \((\theta_1,\theta_2,\theta_3)\) with \(\theta_1+\theta_2+\theta_3=0\bmod 2\pi\); its Weyl group permutes the angles and can negate all simultaneously. These are the torus and Weyl action of Cohen, §1, equivalently the maximal torus of the \(\mathrm{SU}(3)\) stabilizer of an imaginary unit, together with global conjugation of its complex angles. This torus includes the block elements above: take \((2\alpha,-\alpha-\beta,-\alpha+\beta)\). If two signed triples with sum zero have the same unordered folded angles, first match the underlying permutation. By applying global negation if necessary, there is at most one sign discrepancy. If it is at angle \(\theta\), the zero-sum constraint forces \(2\theta=0\bmod 2\pi\), so the discrepancy does not change that angle. This proves the claim, including angles 0 and \(\pi\).

## 2. Two groups of order 32

Put \(a=e^{\pi i/4}\) and use \(j\) with \(jij^{-1}=-i\). Define
\[
 \begin{split}
 u=[a,a],\qquad v=[a^2,1],\qquad r=[j,j],\qquad
 &H_1=\langle u,v,r\rangle,\\
 &H_2=(Q_8\times Q_8)/\{(1,1),(-1,-1)\},
 \end{split}
\]
where \(H_2\) uses the image above and \(Q_8=\{\pm1,\pm i,\pm j,\pm ij\}\). The subgroup \(A=\langle u,v\rangle\cong C_4\times C_4\): \(u^4=v^4=1\) in the image, and if \([a^{k+2\ell},a^k]=1\) with \(0\le k,\ell<4\), the second coordinate forces \(k=0\) and the first then \(\ell=0\). The element \(r\notin A\) has order two in the image, and conjugates \(u,v\) to their inverses, so \(H_1=A\rtimes\langle r\rangle\) has order 32. Its center is \(A[2]\) of order four, because conjugation by \(r\) inverts \(A\) and no element in the other coset can commute with all of \(A\). Also \(H_2\) has order 32, but its center has order two. In fact a class of \((p,q)\) central in \(H_2\) must have \(p,q\in\{1,-1\}\): otherwise commutation with an independent factor yields \((-1,1)\) or \((1,-1)\), not in the kernel. Thus the groups are not isomorphic.

For \(u^k v^\ell\), formula (1) in units of \(\pi/2\), folded modulo 4, gives \((k+2\ell,k+\ell,\ell)\). Taking \(s=k+\ell,t=\ell\) ranges over all of \((\mathbb Z/4)^2\), with triple \((s+t,s,t)\). Of the four cases with both \(s,t\) even, one is the identity and three give \((0,\pi,\pi)\). In each of the three remaining parity profiles there are two odd entries in the triple, and its even entry is 0 twice and 2 twice; these give six of each of \((0,\pi/2,\pi/2)\) and \((\pi/2,\pi/2,\pi)\). All sixteen elements in \(rA\) have both quaternion entries pure imaginary, hence give \((0,\pi,\pi)\).

For \(H_2\), each coordinate is a scalar sign (two possibilities) or a pure imaginary unit (six possibilities). Both scalar yields two image elements, the identity and one of angle list \((0,\pi,\pi)\). Both imaginary yields eighteen image elements of angle list \((0,\pi,\pi)\) by (1). The two possible placements of one scalar and one imaginary produce six image elements apiece, with lists \((0,\pi/2,\pi/2)\) for a scalar first and \((\pi/2,\pi/2,\pi)\) for a scalar second. Dividing the counts by two is exact because simultaneous negation is a free identification preserving each of these categories. Thus both groups have class table
\[
 \begin{array}{c|r}
 (0,0,0)&1\\
 (0,\pi,\pi)&19\\
 (0,\pi/2,\pi/2)&6\\
 (\pi/2,\pi/2,\pi)&6.
 \end{array}
\]

## 3. Spectral consequence

Right translations by either subgroup act freely on \(G_2\) and preserve a bi-invariant metric. Lifted quotient eigenfunctions are the invariants of the corresponding right-translation action in each finite-dimensional Laplace eigenspace on \(G_2\). These invariant dimensions are character averages, equal by the class table. The compact group \(G_2\) is simply connected, so the two quotients have fundamental groups \(H_1,H_2\), already distinguished by center order. They are not homeomorphic. This note settles \(G_2\) only; a separate order-16 construction treats \(\operatorname{Sp}(3)\).
