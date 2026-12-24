# Finite fields in the fixed-type pure/level ratio

Research companion, 19 December 2026.

Over every fixed finite field \(K\), the fixed-codimension, fixed-type ratio of pure \(O\)-sequences to level Hilbert functions tends to \(1\) if \(r=2\), and \(0\) if \(r\ge3\), as socle degree \(e\to\infty\). In \(r\ge3\) the denominator is at least \(\exp(\Omega_{K,r,t}(e/\log e))\). This removes the infinite-field restriction for the ratio in [BMMNZ, Question 9.6(e), printed p.68](https://arxiv.org/pdf/1003.3825#page=75), but not for the stronger exponential-rate and logarithmic-count assertions in [the infinite-field companion](boij-migliore-miro-roig-nagel-zanello-fixed-type-pure-level-ratio.md). Binary equality is still their Proposition 4.5. We again do not assert the ratio summing over types.

Let \(s=r-1\). Take a common positive degree \(b=O_K(\log e)\) for which \(K[u]\) has at least \(e+1\) distinct monic irreducibles of degree \(b\). Such \(b\) exists: in the field of size \(|K|^b\), the number of elements outside proper subfields is at least \(|K|^b-\sum_{j\le b/2}|K|^j\), and each irreducible uses \(b\) conjugates. For each affine coordinate \(j\) fix a list \(f_{j,0},f_{j,1},\ldots\) of these irreducibles. For a finite monomial downset \(Q\) in \(s\) variables, all exponents of total degree at most \(m\), replace each Cartesian point of index \(\alpha\in Q\) by the finite étale \(K\)-algebra
\[
 R_\alpha=K[u_1,\ldots,u_s]/(f_{1,\alpha_1}(u_1),\ldots,f_{s,\alpha_s}(u_s)).
\]
Different indices give disjoint grids by coprimality in a differing coordinate. Write \(R=\prod_{\alpha\in Q}R_\alpha\), and evaluate polynomials through degree \(i\) into \(R\).

The filtered Newton basis now consists of
\[
  N_{\beta,\gamma}=\prod_{j=1}^s
       u_j^{\gamma_j}\prod_{p<\beta_j}f_{j,p}(u_j),
       \qquad 0\le\gamma_j<b .
\]
The leading monomials have distinct exponent vectors \(b\beta+\gamma\), with all error terms of lower degree. The evaluation is zero on \(R_\alpha\) unless \(\beta\le\alpha\). On the block \(\beta=\alpha\), the product of earlier factors is a unit and the monomials indexed by \(\gamma\) give the full residual basis of \(R_\alpha\). Thus the nonzero basis images are block triangular with invertible diagonal, and images with \(\beta\notin Q\) vanish. The exact evaluation rank is
\[
        E_i=\#\{(\beta,\gamma):\beta\in Q,\ 0\le\gamma_j<b,\
                                 b|\beta|+|\gamma|\le i\}.
\]
It saturates at \(M=bm+s(b-1)\).

Write \(\Lambda=\operatorname{Tr}_{R/K}\), a nondegenerate trace pairing functional since \(R\) is finite étale. Use \(F_0\) in the degree-\(e\) divided-power dual given by evaluating homogeneous forms at \(x_0=1\) in \(R\), then applying \(\Lambda\). If \(e-i\ge M\), its order-\(i\) contraction space has rank \(E_i\): the product pairing of evaluated forms is tested against the whole \(R\) from degree \(e-i\), and \((u,v)\mapsto\Lambda(uv)\) is nondegenerate. For a maximal \(\beta\in Q\) of degree \(a\), \(N_{\beta,0}\) evaluates to a unit \(g_\beta\) on \(R_\beta\) and to zero elsewhere. Use an extra inverse-system generator \(F_\beta\) of degree \(e\) given by the \(R_\beta\) trace weighted by \(g_\beta\). Its order-\(i\) derivatives already lie in those of \(F_0\) when \(i\ge ba+s(b-1)\): represent the restricting polynomial on \(R_\beta\) by its residual representative of degree at most \(s(b-1)\), multiply by \(N_{\beta,0}\), and homogenize to degree \(i\). This evaluated product realizes precisely the weighted functional and vanishes on the other grids. Taking \(t-1\) distinct such blocks and at least one unused block gives \(t\) independent degree-\(e\) generators, by evaluation onto \(R\) and disjoint block supports. The dimension in degree one is \(r\) when \(Q\) contains all affine variables, since \(F_0\) already has this rank.

Take \(m=\lfloor e/(2b)\rfloor-s\) and \(a=\lfloor m/2\rfloor\), so \(e\ge2M\). Use the binary downsets from §2 of the infinite-field companion, adding singleton variables for the other coordinates, but keep the fixed reduced value \(a+2-t\) not just at degree \(a+1\) but through degree \(a+s\). The selected \(t-1\) degree-\(a\) maxima still exist. Choose independent \(0/1\) declines in the subsequent degrees up to \(m\) (using only as many choices as keep the count positive). The preceding values are fixed. At each varying degree \(j>a+s\), the level Hilbert vector in degree \(i=bj\) equals \(E_{bj}\) by the contraction argument. Let \(q_j\) be the number of downset monomials of degree \(j\). The counts \(E_{bj}\) recover each successive \(q_j\): contributions of all \(|\beta|<j\) are already known, and each \(|\beta|=j\) contributes exactly its Newton basis element with \(\gamma=0\). There are \(2^{\Omega(m)}=\exp(\Omega(e/\log e))\) distinct recovered patterns for fixed \(r,t\). This lower bound dwarfs the polynomial upper bound on the number of pure vectors, completing the proof.
