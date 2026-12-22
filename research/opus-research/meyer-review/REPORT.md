# Referee report on `../meyer/PROOF.md`

*AI-generated research draft. It has not been peer reviewed.*

**Claim refereed.** For $M_n=\sup_{K=-K}\min_{u\cdot v\ne0}|P_{v,u^\perp}K|/|K\cap u^\perp|$ there are absolute $c,C>0$ with $c\sqrt n\le M_n\le C\sqrt n$ for all $n\ge2$.

## Verdict: CORRECT, for the statement as formulated in PROOF.md

I assumed there was an error, rederived every step by hand, and found none. No mathematical fix is needed. Two points remain open, and neither concerns the logic of the proof:

1. **The wording of Meyer's Problem 2 was not checked against the source**, which could not be reached (§5). "Solved" should stay qualified by this, as PROOF.md already does.
2. Priority rests on searches, which cannot prove that no earlier result exists (§6).

## 1. Section 3 (variance bound)

- **Identity (3).** Rederived by hand for arbitrary smooth $Y$ and $\Phi$: $\operatorname{div}U-\delta\langle\nabla\Phi,U\rangle=\operatorname{tr}((DY)^2)+\delta\langle\nabla^2\Phi Y,Y\rangle-L^2$. Test T1 confirms it symbolically for generic $Y,\Phi$, $n=2,3$.
- **Boundary terms.** $\rho_\delta U$, $\rho_\delta\langle x,v\rangle Y$ and their first derivatives are at most (power of $m$)$\cdot e^{-\delta m}$, with $m\ge c/\operatorname{dist}(x,\partial K)$. They are therefore $o(\operatorname{dist})$ at the boundary, so the extension by zero really is $C^1$ and the divergence theorem applies. No regularity of $\partial K$ is used.
- **Cauchy–Schwarz.** $\int\rho\langle v,Y\rangle=-\int\rho\langle x,v\rangle L$, and $\int\rho L^2$ equals the integral of the bracket. The signs are right.
- **Trace bound.** $\beta'/\beta=6s/(1-s^2)$ and $(1-s^2)^{-2}\le\beta$. $P=A(I+A^TA)^{-1}A^T$ satisfies $0\le P\le I$, and $P\circ P$ is a principal submatrix of $P\otimes P\le I$. $\operatorname{tr}((DY)^2)$ may be negative; only the upper bound is used.
- **Limit.** For fixed $K$, $0\le\langle v,Y\rangle\le1$. The bracket is at most $(36+10\delta)\langle v,Y\rangle$ pointwise, so dominated convergence gives $q^2\le36q\,E\langle X,v\rangle^2$. Dividing is allowed because $q>0$.
- **Lower bound for $q$.** The density of $|\langle X,w_j\rangle|$ is nonincreasing on $[0,1]$, so $P(j\in J)\le\tau$. The projection estimate $|Qv|^2\le4\sum_J\langle w_j,v\rangle^2$ and the total $\frac34-4\tau B^2\ge\frac12$ are correct. So is $c_2=1/(72a)$, which depends only on $\mathcal C$.

**Attempts to break (4) numerically.** `test_section3.py` uses its own quadrature and takes the exact minimum over $v$ by a generalized eigenvalue problem. The families were:
- rectangles of aspect up to 1000, nearly parallel strips (angle down to $10^{-3}$) and near-duplicate strips;
- 24-gons;
- cubes, cut cubes, slabs, cross-polytopes and thin cross-polytopes in dimensions 3 and 4;
- 399 random bodies, and a direct Nelder–Mead minimization over the normals.

The smallest value of $36\operatorname{Var}\langle X,v\rangle/q$ was **26.25**, where at least 1 is required. It is approached by very thin bodies and equals the one-dimensional limit $36\cdot\frac13/\frac{16}{35}$. The inequality held with a large margin in every case.

## 2. Section 4

- **Concavity.** $h(t)$ is affine in $t$, so Brunn–Minkowski gives concavity of $\ln V(h(t))$.
- **One-sided slope.** The covering of $K_{h(t)}\setminus K$ by the slabs with $j\in D$ is right. The compactness argument also covers strips that are redundant or only touch $K$, where $A_j=0$.
- **Gaussian lower bound.** The density bound $(2/\pi)^{n/2}$, the standard deviation $|w_j|/2\le1$, and Šidák's inequality (valid for degenerate covariance) give $c_1^n$, using $P(|Z|>1+T)\le e^{-T^2/2}=1/\mathcal C$ and $(1-1/\mathcal C)^{\mathcal C-2}\ge e^{-1}$.
- **Contradiction.** $2T\varepsilon|D|\le n$ gives $n\ln c_1\le n\ln c_1-n$. Correct.

`test_other_sections.py` (S4a) tested $\psi(T)\le\psi(0)+2T\sum_Dp_j$, concavity and the slope on 300 random bodies ($n=2,3,4$) and on touching, just-cutting and redundant strips. There was no violation beyond rounding.

## 3. Section 2 (probability and constants)

- **(P1), (P2)** Standard Gaussian singular value bounds. The exponents are $\frac n2$ and $\frac n{32}$, the latter against $e^{n/64}$ subsets.
- **(P3)** The Laplace bound $(e^2\eta^2/4)^n$, the net $(12B/\eta)^n$ and the $(e\mathcal C/2)^{2n}$ index sets multiply to $(\frac34e^{-1})^n$. The net error is $\sqrt2nB\theta\le\eta n/2$.
- **(P4)** The polar formula and the split at $\rho$ give $2(c_1e^{-4})^n$. Markov then gives $2e^{-2n}$. The formula was checked by Monte Carlo for $n=2$, $N=8$ (S2a).
- **Order of constants.** There is no circularity: $c_1,\rho$ are numerical; $\mathcal C$ depends on $\rho$; $B,\eta,\kappa,T,\varepsilon,\tau,a,c_2$ depend on $\mathcal C$; $n_0$ comes last. None depends on $n$. The value of $\mathcal C$ is about $e^{1.9\cdot10^6}$, which is legitimate but means no direct simulation can test the actual parameters.

## 4. Sections 1 and 5

- **(1) and (2)** Correct. Checked against directly measured oblique projections, $n=2,3,4$ (S1a).
- **Fact A** Correct: $2(\frac13+2/(\ln2)^3)=12.68<14$.
- **Upper bound** The proof of Zhang's inequality, the integral $n^n/\binom{2n}n$, Blaschke–Santaló and the final estimate are correct for every $n\ge2$. The alternative remark through Hosle's theorem is also correct: $L=R^{-1/(n-1)}K$ gives $R^{n/(n-1)}\le c\sqrt n$.
- **Assembly** $|G|>2n$ meets the hypothesis of (P3). Small $n$ is covered by $M_n\ge1$, since $K\cap u^\perp\subseteq P_{v,u^\perp}K$.

## 5. The question itself

The AIM problem list, the workshop report `sectionsconvexrep.pdf`, the workshop page and the AIM problem-list index all returned 404 on 22 December 2026. The Internet Archive connection was reset by the network. I tried it once and did not try to get around it.

There is weak indirect evidence. Machine-written summaries of the search index entry for the AIM workshop report say that a group discussed a question of M. Meyer: with $\mathcal K^n$ the origin-symmetric convex bodies in $\mathbb R^n$, find an asymptotic bound for a maximum over $K$ of a minimum over $u,v\in S^{n-1}$ of an expression involving the projection of $K$ onto $u^\perp$ along $v$. This agrees with the max–min structure, the symmetry class and the asymptotic aim of the statement proved. **The summaries did not show the denominator $|K\cap u^\perp|$**, and some said explicitly that it was missing from the excerpt. The denominator therefore rests only on the earlier note in this repository. A person should open the PDF before the result is announced as an answer to Meyer's question.

## 6. Priority

No earlier determination of $M_n$ was found, and no short derivation from known results.

- **K. Ball, *Shadows of convex bodies*** (arXiv:math/9201204), Theorem 5 (I read its section in full). It gives a symmetric $K$ with all shadows at least $\delta\sqrt n|K|^{(n-1)/n}$. It says nothing about the sections of $K$, and **its statement alone does not imply the lower bound.** Example: let $|L|=\sqrt n$ in $\mathbb R^{n-1}$ with $L$ satisfying Ball's conclusion, and $K=[-\frac1{2\sqrt n},\frac1{2\sqrt n}]\times L$. Then $|K|=1$ and all shadows of $K$ are at least $c\sqrt n$, because $h_{\Pi K}(v)=|v_1||L|+n^{-1/2}h_{\Pi L}(v')$ with $v=(v_1,v')$. But for $u=v=e_1$ the projection and the section are both $L$, so $R(K)=1$. A bound on the covariance in every direction is really needed, and that is what Section 3 supplies. Ball's body also comes from Minkowski's existence theorem, not from equal strips.
- **J. Hosle, arXiv:2607.10881** (introduction and preliminaries read). Theorem 1 gives the upper bound. The sharpness statement there uses Ball's two-body example, so it does not give the one-body lower bound.
- **Koldobsky–Zvavitch, arXiv:2608.02098, and Klartag–Livshyts (random rounding).** Order $\sqrt n$ for sections with respect to arbitrary measures. A different problem; projections are not involved.
- **Zvavitch, arXiv:2608.29505.** Simultaneous section and projection comparison of two bodies. Introduction read; it does not treat this ratio.
- **Klartag–Kozma, arXiv:math/0612517.** Bounds $L_K$ for random convex hulls. A bound on $L_K$ controls only the determinant of the covariance, not its smallest eigenvalue. Searched by keyword, not read in full.
- **Giannopoulos–Koldobsky–Valettas (arXiv:1601.05600), Koldobsky–Saroglou–Zvavitch (arXiv:1611.08921), and the survey arXiv:2302.04347.** Keyword search only; nothing on this ratio.
- Inequality (4) was not found in the literature on polytope barriers in one targeted search. It resembles a Cramér–Rao bound, so I would not call it new without asking a specialist.

## 7. Optional editorial remarks

1. The docstring of `../meyer/check.py` calls identity (3) "identity (5)".
2. Step 3 could say that $\operatorname{tr}((DY)^2)$ need not be nonnegative and that only the upper bound matters.
3. The sentence on Ball could mention the example $I\times L$ above. It shows concretely why the theorem does not follow from his.
4. The size of $\mathcal C$, about $e^{1.9\cdot10^6}$, could be stated.

## 8. Not checked

- The printed wording of Problem 2 (§5).
- The proofs of the cited theorems: Klartag–Lehec, Blaschke–Santaló, Brunn–Minkowski, Šidák, Gaussian singular values. Only their statements and hypotheses were compared with their use.
- No computation used the actual constants, and none is a rigorous interval computation. The verdict rests on the hand derivation.
- `../meyer/check.py` was read but not rerun.

## 9. Tests

From this folder, with a Python that has numpy, scipy, sympy and mpmath:

| command | expected output | time |
|---|---|---|
| `python test_section3.py` | `expected_output_section3.txt` | a few minutes |
| `python -W ignore test_other_sections.py` | `expected_output_other_sections.txt` | under a minute |

`test_section3.py` was written by an earlier referee who was stopped; I read it and ran it to completion. `test_other_sections.py` is new. Last digits may vary.
